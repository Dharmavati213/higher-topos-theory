import HigherToposTheory

/-!
Root-import regressions for `HigherToposTheory.Chapter4.CategoricalEquivalenceConverse`, the
remaining direction of HTT Proposition 2.2.5.8 from the premise `IsofibrationKernel` (hub #1864).
Run with `lake env lean -DwarningAsError=true tests/CategoricalEquivalenceConverse.lean` after
building the Book.

* **The premise.** It is stated with the shared predicates. A lemma in the form of ochachacha's
  probe on hub #1864, with essential surjectivity written through `hoFunctor`, discharges it by
  one application. So does the plain form of Joyal's criterion, which concludes only a weak
  categorical equivalence, through `IsofibrationKernel.of_categoricalEquivalences`; conversely,
  the premise implies the plain form.
* **Full faithfulness through right mapping spaces.** The map from the nerve of the codiscrete
  category on `Bool` to `Δ⁰` is fully faithful but not an isomorphism, and its maps of right
  mapping spaces have homotopy inverses, also on the shared right mapping spaces. Negative
  control: `Δ¹ ⟶ Δ⁰` is essentially surjective but not a categorical equivalence, so some map of
  right mapping spaces has no homotopy inverse.
* **The converse.** Under the premise, the identity, an isomorphism, and both maps between `Δ⁰`
  and the nerve of the codiscrete category on `Bool` are weak categorical equivalences. The map
  from `Δ⁰` is checked not to be a trivial fibration.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace CategoricalEquivalenceConverseTests
noncomputable section

/-! ### The premise -/

-- The premise, unfolded, with essential surjectivity written through `hoFunctor`.
example : IsofibrationKernel.{u} ↔ ∀ ⦃X Y : SSet.{u}⦄ [Y.Quasicategory] (p : X ⟶ Y),
    quasicategoryIsofibrations p → (hoFunctor.map p).toFunctor.EssSurj →
    (∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)) →
    (monomorphisms SSet.{u}).rlp p :=
  Iff.rfl

-- A shared lemma of the probe's shape discharges the premise by one application.
example (h : ∀ {X Y : SSet.{u}} [Y.Quasicategory] {p : X ⟶ Y}, quasicategoryIsofibrations p →
      (hoFunctor.map p).toFunctor.EssSurj →
      (∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)) →
      (monomorphisms SSet.{u}).rlp p) :
    IsofibrationKernel.{u} :=
  fun _ _ _ _ hp hes hff ↦ h hp hes hff

-- The plain form of Joyal's criterion, concluding a weak categorical equivalence, discharges the
-- premise.
example (h : ∀ ⦃X Y : SSet.{u}⦄ [Y.Quasicategory] (p : X ⟶ Y), quasicategoryIsofibrations p →
      (hoFunctor.map p).toFunctor.EssSurj →
      (∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)) →
      categoricalEquivalences p) :
    IsofibrationKernel.{u} :=
  IsofibrationKernel.of_categoricalEquivalences h

-- Conversely, the premise implies the plain form.
example (hK : IsofibrationKernel.{u}) {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y)
    (hp : quasicategoryIsofibrations p) (hes : (hoFunctor.map p).toFunctor.EssSurj)
    (hff : ∀ x y : X _⦋0⦌, HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)) :
    categoricalEquivalences p :=
  categoricalEquivalence_of_rlp_monomorphisms (hK p hp hes hff)

/-! ### Full faithfulness through right mapping spaces -/

/-- The nerve of the codiscrete category on `Bool`. -/
abbrev B : SSet.{u} := nerve (Codiscrete (ULift.{u} Bool))

/-- Its projection to `Δ⁰`. -/
abbrev q : B.{u} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from B

/-- The vertex `false` of `B`. -/
abbrev v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up false)))

theorem isCategoricalEquivalence_q : SimplicialMap.IsCategoricalEquivalence q.{u} :=
  (isCategoricalEquivalence_nerve_of_unique ⟨ULift.up true⟩).1

theorem isCategoricalEquivalence_v : SimplicialMap.IsCategoricalEquivalence v.{u} :=
  (isCategoricalEquivalence_nerve_of_unique _).2

-- `q` is fully faithful, so its maps of right mapping spaces have homotopy inverses.
example (x y : B.{u} _⦋0⦌) : HasSimplicialHomotopyInverse (rightMappingSpaceMap q x y) :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap q).1
    ((SimplicialMap.isGeometricEquivalence_iff q).1 isCategoricalEquivalence_q).1 x y

-- The same on the shared right mapping spaces.
example (x y : B.{u} _⦋0⦌) : HasSimplicialHomotopyInverse
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y) :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    q).1 ((SimplicialMap.isGeometricEquivalence_iff q).1 isCategoricalEquivalence_q).1 x y

/-- `q` is not an isomorphism: `B` has two vertices. -/
theorem not_isIso_q : ¬ IsIso q.{u} := fun hq ↦ by
  have hinj := (mono_iff_injective (q.{u}.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app q.{u}).1 (IsIso.mono_of_iso q.{u}) (op ⦋0⦌))
  have h := hinj (a₁ := nerveEquiv.symm (Codiscrete.mk (ULift.up true)))
    (a₂ := nerveEquiv.symm (Codiscrete.mk (ULift.up false)))
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  simpa using congrArg (fun c ↦ c.as.down) (nerveEquiv.symm.injective h)

-- Negative control: `Δ¹ ⟶ Δ⁰` is essentially surjective but not a categorical equivalence, so
-- some map of right mapping spaces has no homotopy inverse.
example : ¬ ∀ x y : (Δ[1] : SSet.{u}) _⦋0⦌, HasSimplicialHomotopyInverse
    (rightMappingSpaceMap (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) x y) := fun h ↦ by
  refine SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint.{u}
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨?_, ?_⟩)
  · exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      _).2 h
  · refine Functor.essSurj_of_surj fun d ↦ ?_
    induction d using SSet.HomotopyCategory.rec with
    | mk y =>
      have hy : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = y :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact ⟨SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0),
        congrArg SSet.HomotopyCategory.mk hy⟩

/-! ### The converse, under the premise -/

-- `v` is not a trivial fibration. It is a monomorphism, so a trivial fibration would lift
-- against itself and be an isomorphism, and then `q`, the only map back, would be one too.
example : ¬ (monomorphisms SSet.{u}).rlp v.{u} := fun hv ↦ by
  have hvq : v.{u} ≫ q = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono v.{u} := mono_of_mono_fac hvq
  have := hv v.{u} (monomorphisms.infer_property _)
  have sq : CommSq (𝟙 _) v.{u} v (𝟙 _) := ⟨by simp⟩
  have hl : q.{u} = sq.lift := stdSimplex.isTerminalObj₀.hom_ext _ _
  exact not_isIso_q ⟨⟨v, by rw [hl, sq.fac_right], hvq⟩⟩

section Converse

variable (hK : IsofibrationKernel.{u})
include hK

example (X : SSet.{u}) : categoricalEquivalences (𝟙 X) :=
  hK.categoricalEquivalences_of_isCategoricalEquivalence _
    (SimplicialMap.IsCategoricalEquivalence.id X)

example : categoricalEquivalences (stdSimplex.isoNerve.{u} 1).hom :=
  hK.categoricalEquivalences_of_isCategoricalEquivalence _
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

example : categoricalEquivalences q.{u} :=
  hK.categoricalEquivalences_of_isCategoricalEquivalence _ isCategoricalEquivalence_q

example : categoricalEquivalences v.{u} :=
  hK.categoricalEquivalences_of_isCategoricalEquivalence _ isCategoricalEquivalence_v

example {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialMap.IsCategoricalEquivalence f ↔ categoricalEquivalences f :=
  hK.isCategoricalEquivalence_iff_categoricalEquivalences f

end Converse

end

end CategoricalEquivalenceConverseTests
