import HigherToposTheory

/-!
Root-import regressions for HTT Definition 4.2.1.1 (hub issue #2009). Run with
`lake env lean -DwarningAsError=true tests/FatJoin.lean` after building the Book.

* `Δ⁰ ⋄ Δ⁰`: its two vertices, the cylinder edge between them, and the comparison, which sends
  that edge to the nondegenerate edge of `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`.
* The three-piece universal property and functoriality.
* The comparison at a point is the shared one, and is a categorical equivalence.
* Invariance under categorical equivalences, at the inner horn inclusion `Λ²₁ ⊆ Δ²`.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory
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
