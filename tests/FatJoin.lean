import HigherToposTheory

/-!
Root-import regressions for HTT Definition 4.2.1.1 (hub issue #2009). Run with
`lake env lean -DwarningAsError=true tests/FatJoin.lean` after building the Book.

* `Δ⁰ ⋄ Δ⁰`: its two vertices, the cylinder edge between them, and the comparison, which sends
  that edge to the nondegenerate edge of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`.
* `Δ¹ ⋄ Δ¹`: the comparison sends the edge `(ι, ι, ι)` of the cylinder to the edge `{0, 3}` of
  `Δ¹ ⋆ Δ¹ ≅ Δ³`, so its source comes from `X` and its target from `Y`.
* The three-piece universal property and functoriality.
* The comparison at a point is the shared one, and is a categorical equivalence.
* Invariance under categorical equivalences, at the inner horn inclusion `Λ²₁ ⊆ Δ²`.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinTests

noncomputable section

/-- The map to the terminal simplicial set. -/
abbrev toPoint (A : SSet.{u}) : A ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from A

/-- The cylinder edge of `Δ⁰ ⋄ Δ⁰`. -/
abbrev cylinderEdge : (Δ[1] : SSet.{u}) ⟶ fatJoin Δ[0] Δ[0] :=
  lift (lift (toPoint _) (toPoint _)) (𝟙 _) ≫ fatJoinCylinder Δ[0] Δ[0]

-- The source of the cylinder edge is the vertex from `X = Δ⁰`.
example : stdSimplex.{u}.δ (1 : Fin 2) ≫ cylinderEdge = fatJoinInl Δ[0] Δ[0] := by
  have h : stdSimplex.{u}.δ (1 : Fin 2) ≫ lift (lift (toPoint _) (toPoint _)) (𝟙 _) =
      lift (𝟙 _) (toPoint _) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [stdSimplex.δ_one_eq_const]
  rw [reassoc_of% h, ι₀_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
    Category.id_comp]

-- The target of the cylinder edge is the vertex from `Y = Δ⁰`.
example : stdSimplex.{u}.δ (0 : Fin 2) ≫ cylinderEdge = fatJoinInr Δ[0] Δ[0] := by
  have h : stdSimplex.{u}.δ (0 : Fin 2) ≫ lift (lift (toPoint _) (toPoint _)) (𝟙 _) =
      lift (toPoint _) (𝟙 _) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [stdSimplex.δ_zero_eq_const]
  rw [reassoc_of% h, ι₁_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
    Category.id_comp]

-- The comparison is the identity on the two vertices.
example : fatJoinInl Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] =
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  simp

example : fatJoinInr Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] =
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  simp

-- The comparison sends the cylinder edge to the nondegenerate edge of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`.
example : cylinderEdge.{u} ≫ fatJoinComparison Δ[0] Δ[0] ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = 𝟙 Δ[1] := by
  have hswap : lift (lift (toPoint _) (toPoint _)) (𝟙 (Δ[1] : SSet.{u})) ≫
      lift (snd _ _) (fst _ _ ≫ snd (Δ[0] : SSet.{u}) Δ[0]) = lift (𝟙 Δ[1]) (toPoint _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : cylinderEdge.{u} ≫ fatJoinComparison Δ[0] Δ[0] =
      lift (lift (toPoint _) (toPoint _)) (𝟙 _) ≫ fatJoinCylinderComparison Δ[0] Δ[0] := by
    rw [cylinderEdge, Category.assoc, fatJoinCylinder_comparison]
  have h₂ := congrArg (lift (lift (toPoint _) (toPoint _)) (𝟙 (Δ[1] : SSet.{u})) ≫ ·)
    (pointCylinderSwap_cylinderToPrefixJoin (Δ[0] : SSet.{u}))
  rw [← Category.assoc, hswap, LeanFormalizations.Quasicategories.cylinderToPrefixJoin_stdSimplex]
    at h₂
  have h₃ := congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (toPoint _) ≫ ·)
    LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin_zero_comp_std.{u}
  rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc] at h₃
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom)
      (h₁.trans h₂.symm)).trans h₃)

/-- The nondegenerate edge of `Δ¹`. -/
abbrev edge01 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)

/-- Vertex `i` of an edge of `Δ³`, read off after restricting the edge to that vertex. -/
theorem stdSimplex_three_vertex (s : (Δ[3] : SSet.{u}) _⦋1⦌) (i : Fin 2) :
    s i = ((Δ[3] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s) 0 := rfl

-- A case with `X` not a point. On `Δ¹ ⋄ Δ¹`, the comparison sends the cylinder edge
-- `(ι, ι, ι)` to the edge `{0, 3}` of `Δ¹ ⋆ Δ¹ ≅ Δ³`. Its source is vertex `0` of the copy of
-- `X`, where `t = 0`, and its target is vertex `1` of the copy of `Y`, where `t = 1`.
example : (simplicialJoinStdIso.{u} 1 1).hom.app (op ⦋1⦌)
      ((fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[1]).app (op ⦋1⦌)
        ((edge01, edge01), edge01)) =
    stdSimplex.edge 3 0 3 (by decide) := by
  apply stdSimplex.ext
  intro i
  rw [stdSimplex_three_vertex, ← NatTrans.naturality_apply]
  fin_cases i
  · rw [fatJoinCylinderComparison_vertex_of_eq_zero _ _ _ _ rfl]
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinStdIso_inl.{u} 1 1) (op ⦋0⦌))
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op edge01)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact (congrArg (fun s ↦ s 0) h).trans rfl
  · rw [fatJoinCylinderComparison_vertex_of_eq_one _ _ _ _ rfl]
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinStdIso_inr.{u} 1 1) (op ⦋0⦌))
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op edge01)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact (congrArg (fun s ↦ s 0) h).trans rfl

-- The cylinder comparison lies over `Δ¹`.
example (X Y : SSet.{u}) :
    fatJoinCylinderComparison X Y ≫
        simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from X ×ₘ stdSimplex.isTerminalObj₀.from Y) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      snd _ _ :=
  fatJoinCylinderComparison_comp_projection X Y

-- The three-piece universal property: a map out of `X ⋄ Y` is its three restrictions.
example {X Y Z : SSet.{u}} (φ : fatJoin X Y ⟶ Z) :
    fatJoin.desc (fatJoinInl X Y ≫ φ) (fatJoinCylinder X Y ≫ φ) (fatJoinInr X Y ≫ φ)
      (by rw [ι₀_fatJoinCylinder_assoc]) (by rw [ι₁_fatJoinCylinder_assoc]) = φ := by
  apply fatJoin.hom_ext <;> simp

-- Functoriality.
example (X Y : SSet.{u}) : fatJoinBifunctor.obj (X, Y) = fatJoin X Y := rfl

example {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f g ≫ fatJoinComparison X' Y' =
      fatJoinComparison X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) :=
  fatJoinComparison_naturality f g

-- At a point, the comparison is the shared one and is a categorical equivalence.
example (T : SSet.{u}) :
    (fatJoinPointIso T).hom ≫ LeanFormalizations.Quasicategories.pointFatJoinComparison T =
      fatJoinComparison Δ[0] T :=
  fatJoinPointIso_hom_comp_pointFatJoinComparison T

example : categoricalEquivalences (fatJoinComparison (Δ[0] : SSet.{u}) Δ[1]) :=
  categoricalEquivalences_fatJoinComparison_point _

-- The point case has no hypotheses, so it also holds in the sense of Definition 1.1.5.14.
example (T : SSet.{u}) : SimplicialMap.IsCategoricalEquivalence (fatJoinComparison Δ[0] T) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_fatJoinComparison_point T)

-- Invariance: the inner horn inclusion `Λ²₁ ⊆ Δ²` is a categorical equivalence, so it induces
-- one on fat joins with `Δ¹`, on either side.
example : categoricalEquivalences
    (fatJoin.map (SSet.horn.{u} 2 1).ι (𝟙 (Δ[1] : SSet.{u}))) :=
  categoricalEquivalences_fatJoin_map
    (innerAnodyneExtensions.categoricalEquivalence
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)))
    (categoricalEquivalences.id_mem _)

example : SimplicialMap.IsCategoricalEquivalence
    (fatJoin.map (𝟙 (Δ[1] : SSet.{u})) (SSet.horn.{u} 2 1).ι) :=
  isCategoricalEquivalence_fatJoin_map (categoricalEquivalences.id_mem _)
    (innerAnodyneExtensions.categoricalEquivalence
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)))

end

end FatJoinTests
