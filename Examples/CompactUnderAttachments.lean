module

import HigherToposTheory.Chapter1.CompactUnderAttachments
import Mathlib.CategoryTheory.Presentable.Type

/-! Adjoin one point to ℕ by attaching a two-point set along the inclusion
of one point at zero. The target under ℕ is finitely presentable even though
its underlying type is infinite. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

private def receiver : Under (Nat : Type) := Under.mk (𝟙 _)
private def newRoot : (Nat : Type) ⟶ Nat ⊕ Unit := ↾Sum.inl
private def attached : Under (Nat : Type) := Under.mk newRoot
private def attachingMap : receiver ⟶ attached := Under.homMk newRoot (Category.id_comp _)
private def generator : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false
private def attachAtZero : (Unit : Type) ⟶ Nat := ↾fun _ ↦ 0
private def cellLeg : (Bool : Type) ⟶ Nat ⊕ Unit := ↾fun b ↦
  if b then Sum.inr () else Sum.inl 0

private theorem actualPushout :
    IsPushout generator attachAtZero cellLeg attachingMap.right := by
  have comm : generator ≫ cellLeg = attachAtZero ≫ newRoot := rfl
  change IsPushout generator attachAtZero cellLeg newRoot
  refine IsPushout.of_isColimit' ⟨comm⟩
    (PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inr (fun _ ↦ s.inl true)) ?_ ?_ ?_)
  · intro s
    ext b
    cases b
    · exact (ConcreteCategory.congr_hom s.condition ()).symm
    · rfl
  · intro s
    rfl
  · intro s m hm₁ hm₂
    ext v
    cases v with
    | inl n => exact ConcreteCategory.congr_hom hm₂ n
    | inr u =>
      cases u
      exact ConcreteCategory.congr_hom hm₁ true

example : IsCardinalPresentable attached Cardinal.aleph0.{0} ∧
    ¬ IsCardinalPresentable attached.right Cardinal.aleph0.{0} := by
  let : IsCardinalPresentable (Unit : Type) Cardinal.aleph0.{0} :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance |>.isCardinalPresentable
  let : IsCardinalPresentable (Bool : Type) Cardinal.aleph0.{0} :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance |>.isCardinalPresentable
  let : IsCardinalPresentable receiver Cardinal.aleph0.{0} := by
    let h : IsInitial receiver := Under.mkIdInitial (X := Nat)
    apply IsCardinalPresentable.mk
    intro J _ _ F c _
    constructor
    · intro g
      let : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
      obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
      exact ⟨j, h.to _, h.hom_ext _ _⟩
    · intro j f g _
      exact ⟨j, 𝟙 _, h.hom_ext _ _⟩
  refine ⟨isCardinalPresentable_of_under_attachment (κ := Cardinal.aleph0.{0})
    (p := attachingMap) actualPushout, fun h ↦ ?_⟩
  let : Finite (Nat ⊕ Unit) :=
    (hasCardinalLT_aleph0_iff _).1 ((Types.isCardinalPresentable_iff _).1 h)
  let : Finite Nat :=
    Finite.of_injective (Sum.inl : Nat → Nat ⊕ Unit) Sum.inl_injective
  exact not_finite Nat
