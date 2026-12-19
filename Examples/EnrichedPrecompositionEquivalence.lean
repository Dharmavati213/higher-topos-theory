import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.SimplicialNerve

/-! Relabel the vertices of a genuine ordinal shape by wrapping each index in `ULift`.
Precomposing the actual relabeling with its inverse recovers the identity enriched functor. -/

open CategoryTheory EnrichedCategory HigherToposTheory SimplicialThickening
open LeanFormalizations.Quasicategories.EnrichedEquivalence (FullyFaithful)
open scoped Simplicial

namespace EnrichedPrecompositionEquivalenceExamples

private abbrev A := SimplicialThickening (Fin 3)
private abbrev B := SimplicialThickening (ULift.{0} (Fin 3))

private def liftIndex : Fin 3 →o ULift.{0} (Fin 3) := ⟨ULift.up, fun _ _ h ↦ h⟩
private def lowerIndex : ULift.{0} (Fin 3) →o Fin 3 := ⟨ULift.down, fun _ _ h ↦ h⟩

private abbrev liftEnriched : CategoryTheory.EnrichedFunctor SSet.{0} A B := functor liftIndex
private abbrev lowerEnriched : CategoryTheory.EnrichedFunctor SSet.{0} B A := functor lowerIndex

private def relabelObjects : A ≃ B where
  toFun x := ⟨⟨x.as⟩⟩
  invFun y := ⟨y.as.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem lift_lower :
    liftEnriched.comp SSet.{0} lowerEnriched = CategoryTheory.EnrichedFunctor.id SSet.{0} A := by
  rw [← functor_comp]
  exact functor_id _

private theorem lower_lift :
    lowerEnriched.comp SSet.{0} liftEnriched = CategoryTheory.EnrichedFunctor.id SSet.{0} B := by
  rw [← functor_comp]
  exact functor_id _

private theorem map_of_eq_id {D : Type} [EnrichedCategory SSet.{0} D]
    {T : CategoryTheory.EnrichedFunctor SSet.{0} D D} (h : T = CategoryTheory.EnrichedFunctor.id SSet.{0} D)
    {x y : D} (hx : T.obj x = x) (hy : T.obj y = y) :
    T.map x y ≫ eqToHom (by rw [hx, hy]) = 𝟙 (x ⟶[SSet.{0}] y) := by
  subst T
  exact Category.comp_id _

private theorem liftFullyFaithful : FullyFaithful liftEnriched := by
  intro x y
  refine ⟨⟨lowerEnriched.map (liftEnriched.obj x) (liftEnriched.obj y), ?_, ?_⟩⟩
  · have h := map_of_eq_id lift_lower (x := x) (y := y) rfl rfl
    change (liftEnriched.map x y ≫ lowerEnriched.map (liftEnriched.obj x) (liftEnriched.obj y)) ≫
      𝟙 _ = 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h
  · have h := map_of_eq_id lower_lift (x := liftEnriched.obj x) (y := liftEnriched.obj y) rfl rfl
    change (lowerEnriched.map (liftEnriched.obj x) (liftEnriched.obj y) ≫ liftEnriched.map x y) ≫
      𝟙 _ = 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h

example :
    (HigherToposTheory.EnrichedFunctor.precompEquiv
      (C := A) liftEnriched relabelObjects (fun _ ↦ rfl) liftFullyFaithful).symm
      (CategoryTheory.EnrichedFunctor.id SSet.{0} A) = lowerEnriched := by
  apply (HigherToposTheory.EnrichedFunctor.precompEquiv
    liftEnriched relabelObjects (fun _ ↦ rfl) liftFullyFaithful).injective
  rw [Equiv.apply_symm_apply]
  exact lift_lower.symm.trans (HigherToposTheory.EnrichedFunctor.precompEquiv_apply
    liftEnriched relabelObjects (fun _ ↦ rfl) liftFullyFaithful lowerEnriched).symm

end EnrichedPrecompositionEquivalenceExamples
