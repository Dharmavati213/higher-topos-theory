module

import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping

open CategoryTheory Opposite SimplexCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private def edge : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private def skipMiddle : Fin 2 ⥤ Fin 3 :=
  (SimplexCategory.toCat.map (SimplexCategory.δ (1 : Fin 3))).toFunctor

private abbrev space := ordinaryNerveRightMappingSpace (0 : Fin 2) 1

private abbrev comparison := ordinaryNerveRightMappingIso (0 : Fin 2) 1

private abbrev edgeSimplex (n : ℕ) : space _⦋n⦌ :=
  comparison.inv.app (op ⦋n⦌) (ULift.up edge)

private lemma edgeSimplex_comparison (n : ℕ) :
    comparison.hom.app (op ⦋n⦌) (edgeSimplex n) = ULift.up edge := by
  have h := congr_app comparison.inv_hom_id (op ⦋n⦌)
  exact congrArg (fun f : ULift.{0} ((0 : Fin 2) ⟶ 1) ⟶ ULift.{0} ((0 : Fin 2) ⟶ 1) ↦
    f (ULift.up edge)) h

example :
    SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv (C := nerve (Fin 2))
      (nerveEquiv.symm 0) (nerveEquiv.symm 1) 0 (SSet.yonedaEquiv.symm (edgeSimplex 0))).val) =
      ComposableArrows.mk₁ edge := by
  unfold edgeSimplex comparison
  rw [ordinaryNerveRightMappingIso_inv_app_zero]
  exact ordinaryNerveRightMappingVertexEquiv_symm_edge edge

example :
    comparison.hom.app (op ⦋0⦌)
      (space.map (SimplexCategory.δ (0 : Fin 2)).op (edgeSimplex 1)) = ULift.up edge := by
  rw [ordinaryNerveRightMappingIso_hom_map]
  exact edgeSimplex_comparison 1

example : skipMiddle.obj 0 = 0 ∧ skipMiddle.obj 1 = 2 := ⟨rfl, rfl⟩

example :
    (ordinaryNerveRightMappingIso (skipMiddle.obj 0) (skipMiddle.obj 1)).hom.app (op ⦋1⦌)
      ((ordinaryNerveRightMappingMap skipMiddle 0 1).app (op ⦋1⦌) (edgeSimplex 1)) =
      ULift.up (skipMiddle.map edge) := by
  have h := ConcreteCategory.congr_hom
    (congr_app (ordinaryNerveRightMappingIso_naturality skipMiddle 0 1) (op ⦋1⦌)) (edgeSimplex 1)
  rw [SSet.comp_app, SSet.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [edgeSimplex_comparison, ordinaryNerveHomConstantMap_app] at h
  exact h

private def falseMap : (PUnit.{1} : Type) ⟶ (Bool : Type) := ↾fun _ ↦ false
private def trueMap : (PUnit.{1} : Type) ⟶ (Bool : Type) := ↾fun _ ↦ true

example :
    (ordinaryNerveRightMappingIso PUnit.{1} Bool).inv.app (op ⦋1⦌) (ULift.up falseMap) ≠
      (ordinaryNerveRightMappingIso PUnit.{1} Bool).inv.app (op ⦋1⦌) (ULift.up trueMap) := by
  let e := ordinaryNerveRightMappingIso PUnit.{1} Bool
  let recover := e.hom.app (op ⦋1⦌)
  have recover_inv (f : PUnit.{1} ⟶ Bool) :
      recover (e.inv.app (op ⦋1⦌) (ULift.up f)) = ULift.up f :=
    congrArg (fun k : ULift.{1} (PUnit.{1} ⟶ Bool) ⟶ ULift.{1} (PUnit.{1} ⟶ Bool) ↦
      k (ULift.up f)) (congr_app e.inv_hom_id (op ⦋1⦌))
  intro h
  have h' := congrArg (fun s ↦ recover s) h
  rw [recover_inv, recover_inv] at h'
  exact Bool.false_ne_true (congrArg (fun f : ULift.{1} (PUnit.{1} ⟶ Bool) ↦ f.down PUnit.unit) h')
