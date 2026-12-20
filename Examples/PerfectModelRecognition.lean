module

import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory

private def emptyToPoint : PEmpty ⟶ PUnit := ↾PEmpty.elim

private def fold : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit

private def domains : Bool → Type
  | false => PEmpty
  | true => Bool

private def generatingMap : (i : Bool) → domains i ⟶ PUnit
  | false => emptyToPoint
  | true => fold

private abbrev generators : MorphismProperty (Type) := ofHoms generatingMap

private theorem generators_rlp_isIso : generators.rlp ≤ isomorphisms (Type) := by
  intro X Y f h
  let : HasLiftingProperty emptyToPoint f := h _ (ofHoms.mk false)
  let : HasLiftingProperty fold f := h _ (ofHoms.mk true)
  apply (isIso_iff_bijective f).2
  constructor
  · intro x x' he
    let q : Bool ⟶ X := ↾fun b ↦ if b then x' else x
    let s : CommSq q fold f (↾fun _ ↦ f x) := ⟨by
      ext b
      cases b <;> simp [q, fold, he]⟩
    have h₁ : s.lift PUnit.unit = x := ConcreteCategory.congr_hom s.fac_left false
    have h₂ : s.lift PUnit.unit = x' := ConcreteCategory.congr_hom s.fac_left true
    exact h₁.symm.trans h₂
  · intro y
    let s : CommSq (↾PEmpty.elim) emptyToPoint f (↾fun _ ↦ y) := ⟨by
      ext e
      exact e.elim⟩
    exact ⟨s.lift PUnit.unit, ConcreteCategory.congr_hom s.fac_right PUnit.unit⟩

/-- In the recognized model structure on types, the empty-to-point map is a
cofibration and the fold is a fibration. The empty-to-point map fails to be
a weak equivalence. -/
example : ∃ M : ModelCategory (Type), letI := M
    IsLeftProper (Type) ∧ Cofibration emptyToPoint ∧ Fibration fold ∧ ¬ WeakEquivalence emptyToPoint := by
  have hpush : generators ≤ preservesWeakEquivalencesAfterPushout (isomorphisms (Type)) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t hw
    exact t.isIso_inl_of_isIso hw
  obtain ⟨M, hp, hc, hw, hf, -⟩ := exists_leftProper_combinatorialModelCategory_of_perfect
    (isomorphisms (Type)) generators (isPerfectMorphismClass_isomorphisms (Type)) hpush generators_rlp_isIso
  let := M
  refine ⟨M, hp, (cofibration_iff _).2 ?_, (fibration_iff _).2 ?_, ?_⟩
  · rw [hc]
    exact le_weakSaturation generators _ (ofHoms.mk false)
  · rw [hf]
    intro _ _ f hf'
    have : IsIso f := hf'.2
    infer_instance
  · intro h
    have h' := (weakEquivalence_iff _).1 h
    rw [hw] at h'
    obtain ⟨x, _⟩ := ((isIso_iff_bijective _).1 h').2 PUnit.unit
    exact x.elim
