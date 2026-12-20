module

import HigherToposTheory.Chapter1.FilteredCobaseChange
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Presentable.Type

/-! In the two-stage diagram `Fin 1 ⟶ Fin 2`, glue one point of `Bool` to
the original point. A map picking out both the new diagram point and the
free point of `Bool` factors through a stage pushout only at the later stage. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory.FilteredCobaseChange

attribute [local instance] Cardinal.fact_isRegular_aleph0

private abbrev stages : Fin 2 ⥤ Type where
  obj j := Fin (j.val + 1)
  map f := ↾Fin.castLE (Nat.succ_le_succ (leOfHom f))
  map_id j := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

private def lastStage : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun j ↦ homOfLE (by omega)) (fun _ _ ↦ Subsingleton.elim _ _)

private abbrev stageCocone : Cocone stages := coconeOfDiagramTerminal lastStage stages

private def glue : stages.obj 0 ⟶ Bool := ↾fun _ ↦ false
private def leftLeg : stageCocone.pt ⟶ Fin 2 ⊕ Unit := ↾Sum.inl
private def rightLeg : (Bool : Type) ⟶ Fin 2 ⊕ Unit :=
  ↾fun b ↦ if b then Sum.inr () else Sum.inl 0

private theorem pushoutSquare :
    IsPushout (stageCocone.ι.app 0) glue leftLeg rightLeg := by
  have comm : stageCocone.ι.app 0 ≫ leftLeg = glue ≫ rightLeg := by
    ext x
    change (Sum.inl ((stageCocone.ι.app 0) x) : Fin 2 ⊕ Unit) = Sum.inl 0
    congr 1
    apply Fin.ext
    exact Fin.val_eq_zero x
  refine IsPushout.of_isColimit' ⟨comm⟩
    (PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inl (fun _ ↦ s.inr true)) ?_ ?_ ?_)
  · intro s
    rfl
  · intro s
    ext b
    cases b
    · exact ConcreteCategory.congr_hom s.condition (0 : Fin 1)
    · rfl
  · intro s m hm₁ hm₂
    ext v
    cases v with
    | inl x => exact ConcreteCategory.congr_hom hm₁ x
    | inr u =>
      cases u
      exact ConcreteCategory.congr_hom hm₂ true

private def newPoints : (Bool : Type) ⟶ Fin 2 ⊕ Unit :=
  ↾fun b ↦ if b then Sum.inr () else Sum.inl 1

private def detectLaterPoint : (Fin 2 ⊕ Unit : Type) ⟶ Bool :=
  ↾Sum.elim (fun x ↦ decide (x = 1)) (fun _ ↦ false)

private def alwaysFalse : (Fin 2 ⊕ Unit : Type) ⟶ Bool := ↾fun _ ↦ false

example :
    ∃ (j : Under (0 : Fin 2)) (g : (Bool : Type) ⟶ pushout (stages.map j.hom) glue),
      j.right = 1 ∧ g ≫ (cocone glue pushoutSquare).ι.app j = newPoints := by
  let : IsCardinalFiltered (Fin 2) Cardinal.aleph0 :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  let : IsCardinalPresentable (Bool : Type) Cardinal.aleph0 :=
    ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable
  obtain ⟨j, g, hg⟩ := exists_factorization glue pushoutSquare Cardinal.aleph0
    (colimitOfDiagramTerminal lastStage stages) newPoints
  refine ⟨j, g, ?_, hg⟩
  by_contra hj
  have hzero : j.right = 0 := by omega
  let leg : pushout (stages.map j.hom) glue ⟶ Fin 2 ⊕ Unit := (cocone glue pushoutSquare).ι.app j
  have heq : leg ≫ detectLaterPoint = leg ≫ alwaysFalse := by
    refine pushout.hom_ext (f := stages.map j.hom) (g := glue) ?_ ?_
    · have hleft : pushout.inl (stages.map j.hom) glue ≫ leg =
          stageCocone.ι.app j.right ≫ leftLeg := inl_cocone glue pushoutSquare j
      rw [← Category.assoc, ← Category.assoc, hleft]
      ext x
      have hx : x.val = 0 := by
        have hb := x.isLt
        change x.val < j.right.val + 1 at hb
        have hv : j.right.val = 0 := congrArg Fin.val hzero
        omega
      let x' : Fin 2 := (stageCocone.ι.app j.right) x
      change decide (x' = 1) = false
      exact decide_eq_false (fun h ↦ by
        have hv := congrArg Fin.val h
        change x.val = 1 at hv
        omega)
    · have hright : pushout.inr (stages.map j.hom) glue ≫ leg = rightLeg :=
        inr_cocone glue pushoutSquare j
      rw [← Category.assoc, ← Category.assoc, hright]
      ext b
      cases b <;> rfl
  have h := congrArg (g ≫ ·) heq
  have hg' : g ≫ leg = newPoints := hg
  rw [← Category.assoc, ← Category.assoc, hg'] at h
  have hfalse := ConcreteCategory.congr_hom h false
  change true = false at hfalse
  cases hfalse
