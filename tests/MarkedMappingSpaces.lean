import HigherToposTheory

/-! HTT §3.1.3 (mapping spaces), Remark 3.1.3.1 and the first assertion of Remark 3.1.3.4 through
the public import. Run with `lake env lean -DwarningAsError=true tests/MarkedMappingSpaces.lean`
after building the Book.

Over `S = Δ⁰` with `X = K♭`, every simplex of `Map♭(K♭, Q♮) = Qᴷ` is compatible with the
projections, so `Map♭_{Δ⁰}(K♭, Q♮)` is the functor ∞-category `Fun(K, Q)` and `Map♯_{Δ⁰}(K♭, Q♮)`
is its equivalence core. For `K = Δ⁰` and `Q = Δ¹`, the edge of `Map♭_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)` whose
transpose is the projection `Δ¹ × Δ⁰ ⟶ Δ¹` is not in `Map♯_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)`: its value is the
nondegenerate edge of `Δ¹`, which is not Cartesian over the point. For the marked anodyne map
`(Λ²₁)♭ ⊆ (Δ²)♭` over `Δ⁰`, Remark 3.1.3.4 gives the trivial Kan fibration
`Fun(Δ², Q) ⟶ Fun(Λ²₁, Q)`. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedMappingSpacesTests

noncomputable section

/-! ### The definitions -/

example (X Y : MarkedSSet.{u}) : MarkedSSet.flatMap X Y = ((ihom X).obj Y).obj :=
  flatMap_eq X Y

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ MarkedSSet.flatMap X Y) ≃ (flat.obj K ⊗ X ⟶ Y) :=
  flatMapEquiv K X Y

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) ≃ (sharp.obj K ⊗ X ⟶ Y) :=
  sharpMapEquiv K X Y

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃
      {φ : flat.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  flatMapOverEquiv K X Y

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  sharpMapOverEquiv K X Y

-- `Map♭_S(X, Y)` classifies the maps `K♭ × X ⟶ Y` compatible with the projections to `S`.
example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : K ⟶ (flatMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv K X Y g).1 = flatMapEquiv K X.left Y.left (g ≫ (flatMapOver X Y).ι) :=
  flatMapOverEquiv_apply_coe K X Y g

-- `Map♯_S(X, Y) = Map♯(X, Y) ∩ Map♭_S(X, Y)`.
example {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    sharpMapOver X Y = (MarkedSSet.sharpMap X.left Y.left).preimage (flatMapOver X Y).ι :=
  sharpMapOver_eq_preimage X Y

-- Maps `K♯ ⟶ Z` are maps into the marked core.
example (K : SSet.{u}) (Z : MarkedSSet.{u}) :
    (sharp.obj K ⟶ Z) ≃ (K ⟶ (markedCore Z : SSet.{u})) :=
  sharpHomEquivMarkedCore K Z

/-! ### Over the point: functor ∞-categories -/

/-- `K♭` over `Δ⁰`. -/
abbrev flatOverPoint (K : SSet.{u}) : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (flat.obj K) (stdSimplex.isTerminalObj₀.from K)

/-- `Q♮` for the Cartesian fibration `Q ⟶ Δ⁰` of an ∞-category `Q`, over `Δ⁰`. -/
abbrev naturalOverPoint (Q : SSet.{u}) [Q.Quasicategory] : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (natural _ (isCartesianFibration_toPoint Q)) (stdSimplex.isTerminalObj₀.from Q)

-- Over the point, `Map♭_{Δ⁰}(K♭, Q♮)` is all of `Map♭(K♭, Q♮)`, which is all of `Qᴷ`.
example (K Q : SSet.{u}) [Q.Quasicategory] :
    flatMapOver (flatOverPoint K) (naturalOverPoint Q) = ⊤ :=
  flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀ _ _

example (K Q : SSet.{u}) [Q.Quasicategory] :
    ihomSubcomplex (flat.obj K) (natural _ (isCartesianFibration_toPoint Q)) = ⊤ :=
  ihomSubcomplex_flat_eq_top K _

-- Remark 3.1.3.1 over the point: `Fun(K, Q)` is an ∞-category and its marked part is its core.
example (K Q : SSet.{u}) [Q.Quasicategory] :
    (flatMapOver (flatOverPoint K) (naturalOverPoint Q) : SSet.{u}).Quasicategory :=
  quasicategory_flatMapOver_natural _ _

example (K Q : SSet.{u}) [Q.Quasicategory] :
    sharpMapOver (flatOverPoint K) (naturalOverPoint Q) =
      equivalenceCore (flatMapOver (flatOverPoint K) (naturalOverPoint Q) : SSet.{u}) :=
  sharpMapOver_natural_eq_equivalenceCore _ _

example (K Q : SSet.{u}) [Q.Quasicategory] :
    (sharpMapOver (flatOverPoint K) (naturalOverPoint Q) : SSet.{u}).KanComplex :=
  (isGreatest_kanSubcomplex_sharpMapOver_natural _ _).1

-- The general statements of Remark 3.1.3.1.
example {S Y : SSet.{u}} (X : MarkedSSetOver S) {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    (flatMapOver X (MarkedSSetOver.mk (natural p hp) p) : SSet.{u}).Quasicategory :=
  quasicategory_flatMapOver_natural X hp

example {S Y : SSet.{u}} (X : MarkedSSetOver S) {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    IsGreatest {A | SSet.KanComplex (SSet.Subcomplex.toSSet A)}
      (sharpMapOver X (MarkedSSetOver.mk (natural p hp) p)) :=
  isGreatest_kanSubcomplex_sharpMapOver_natural X hp

/-! ### An unmarked edge -/

-- The nondegenerate edge of `Δ¹` is not Cartesian for `Δ¹ ⟶ Δ⁰`: it is not an equivalence. This
-- repeats the private `not_isCartesianEdge_toPoint` of
-- `HigherToposTheory.Chapter3.MarkedCartesianFibrations`.
private theorem not_isCartesianEdge_id_toPoint :
    ¬ IsCartesianEdge (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let f := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : SSet.yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at h
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 h
  have hs : I.inv.edge 0 = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) I.inv.src_eq
  have ht : I.inv.edge 1 = 0 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) I.inv.tgt_eq
  have le : I.inv.edge 0 ≤ I.inv.edge 1 :=
    stdSimplex.monotone_apply I.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

/-- The transpose `(Δ¹)♭ × (Δ⁰)♭ ⟶ (Δ¹)♮` of the edge `η`: the projection to `Δ¹`. -/
def ηTranspose : {φ : flat.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left ⟶
    (naturalOverPoint (Δ[1] : SSet.{u})).left //
      φ ≫ (naturalOverPoint Δ[1]).hom = snd _ _ ≫ (flatOverPoint Δ[0]).hom} :=
  ⟨fst _ _ ≫ (flatHomEquiv _ _).symm (𝟙 _), hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- The edge `η` of `Map♭_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)`, the nondegenerate edge of `Fun(Δ⁰, Δ¹) = Δ¹`. -/
def η : (Δ[1] : SSet.{u}) ⟶ (flatMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1]) : SSet.{u}) :=
  (flatMapOverEquiv Δ[1] _ _).symm ηTranspose

/-- Negative: `η` does not lie in `Map♯_{Δ⁰}((Δ⁰)♭, (Δ¹)♮)`. A factorization through it would give
a marked map `(Δ¹)♯ × (Δ⁰)♭ ⟶ (Δ¹)♮` restricting to the projection, which would make the
nondegenerate edge of `Δ¹` Cartesian over the point. -/
private theorem not_sharp : ¬ ∃ g : (Δ[1] : SSet.{u}) ⟶
    (sharpMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1]) : SSet.{u}),
      g ≫ (sharpMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1])).ι = η := by
  rintro ⟨g, hg⟩
  have h := flatMapOverEquiv_comp_sharpMapOver_ι Δ[1] _ _ g
  rw [hg, η, Equiv.apply_symm_apply] at h
  let ψ := (sharpMapOverEquiv Δ[1] _ _ g).1
  -- The edge `Δ¹ ⟶ Δ¹ × Δ⁰` with first coordinate the identity, marked in `(Δ¹)♯ × (Δ⁰)♭`.
  let e : (Δ[1] : SSet.{u}) ⟶ (sharp.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left).obj :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hc : e ≫ ψ.hom ∈ (naturalOverPoint (Δ[1] : SSet.{u})).left.marked :=
    ψ.map_mem ⟨trivial, mem_flat_stdSimplex_zero_marked _⟩
  have he : e ≫ ψ.hom = 𝟙 _ := by
    have h' := congrArg (fun φ : flat.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left ⟶
        (naturalOverPoint (Δ[1] : SSet.{u})).left ↦
      (show (Δ[1] : SSet.{u}) ⟶ (flat.obj Δ[1] ⊗ (flatOverPoint (Δ[0] : SSet.{u})).left).obj
        from e) ≫ φ.hom) h
    simp only [ηTranspose, comp_hom, whiskerRight_hom, flatToSharp_app_hom, id_whiskerRight,
      fst_hom] at h'
    erw [Category.id_comp, flatHomEquiv_symm_apply_hom, Category.comp_id] at h'
    exact h'.symm.trans (lift_fst _ _)
  rw [he] at hc
  exact not_isCartesianEdge_id_toPoint hc

-- Positive: Remark 3.1.3.1 identifies the marked part with the equivalence core.
example : sharpMapOver (flatOverPoint (Δ[0] : SSet.{u})) (naturalOverPoint Δ[1]) =
    equivalenceCore (flatMapOver (flatOverPoint Δ[0]) (naturalOverPoint Δ[1]) : SSet.{u}) :=
  sharpMapOver_natural_eq_equivalenceCore _ _

-- With `not_sharp`, the edge `η` is not in the equivalence core of `Fun(Δ⁰, Δ¹)`: it is not an
-- equivalence.
example : SSet.yonedaEquiv (η.{u}) ∉
    (equivalenceCore (flatMapOver (flatOverPoint (Δ[0] : SSet.{u})) (naturalOverPoint Δ[1]) :
      SSet.{u})).obj (Opposite.op ⦋1⦌) := by
  intro h
  rw [← sharpMapOver_natural_eq_equivalenceCore] at h
  refine not_sharp ⟨Subcomplex.lift η ?_, Subcomplex.lift_ι _ _⟩
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv η, Subcomplex.range_eq_ofSimplex,
    Subcomplex.ofSimplex_le_iff]
  exact h

/-! ### Remark 3.1.3.4 -/

/-- The inclusion `(Λ²₁)♭ ⊆ (Δ²)♭` over `Δ⁰`. -/
def hornOverPoint :
    flatOverPoint (Λ[2, 1] : SSet.{u}) ⟶ flatOverPoint (Δ[2] : SSet.{u}) :=
  Over.homMk (flat.map Λ[2, 1].ι) (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

-- `Fun(Δ², Q) ⟶ Fun(Λ²₁, Q)` is a trivial Kan fibration for every ∞-category `Q`.
example (Q : SSet.{u}) [Q.Quasicategory] :
    trivialKanFibrations (flatMapOverPrecomp hornOverPoint (naturalOverPoint Q)) :=
  trivialKanFibrations_flatMapOverPrecomp_natural hornOverPoint
    (markedAnodyne_flat_map_horn_ι (by decide) (by decide)) _

-- The general statement.
example {S Z : SSet.{u}} {X X' : MarkedSSetOver S} (f : X ⟶ X') (hf : markedAnodyne f.left)
    {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    trivialKanFibrations (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  trivialKanFibrations_flatMapOverPrecomp_natural f hf hp

-- The precomposition map is precomposition with `K♭ × f` on transposes.
example {S : SSet.{u}} {X X' : MarkedSSetOver S} (f : X ⟶ X') (Y : MarkedSSetOver S)
    {K : SSet.{u}} (g : K ⟶ (flatMapOver X' Y : SSet.{u})) :
    (flatMapOverEquiv K X Y (g ≫ flatMapOverPrecomp f Y)).1 =
      flat.obj K ◁ f.left ≫ (flatMapOverEquiv K X' Y g).1 :=
  flatMapOverEquiv_comp_precomp f Y g

-- It passes the shared categorical-equivalence test.
example (Q : SSet.{u}) [Q.Quasicategory] :
    SSet.categoricalEquivalences (flatMapOverPrecomp hornOverPoint (naturalOverPoint Q)) :=
  categoricalEquivalences_flatMapOverPrecomp hornOverPoint
    (markedAnodyne_flat_map_horn_ι (by decide) (by decide)) _

end

end MarkedMappingSpacesTests
