module

import HigherToposTheory.Chapter1.CellTreeBaseChange
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic.FinCases

/-!
A two-stage tree under Bool adds a point at its second vertex. Changing root
along Bool → Unit identifies the two old root points and preserves the new point.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HigherToposTheory

private def root : Under (Bool : Type) := Under.mk (𝟙 _)
private def target : Under (Bool : Type) := Under.mk (↾Sum.inl : (Bool : Type) ⟶ Bool ⊕ Unit)
private def vertexMap : root ⟶ target := Under.homMk target.hom (Category.id_comp _)
private def diagram : Fin 2 ⥤ Under (Bool : Type) := ComposableArrows.mk₁ vertexMap

private noncomputable def predecessorInitial (a : Fin 2) (b : Set.Iio a) :
    IsInitial ((CellTree.restrict diagram (Set.Iio a)).obj b) := by
  change IsInitial (diagram.obj b.val)
  have hb : b.val = 0 := by
    have h : b.val < a := b.property
    apply Fin.ext
    change (b.val : Nat) = 0
    have : a.val < 2 := a.isLt
    have : b.val.val < a.val := h
    omega
  rw [hb]
  exact Under.mkIdInitial

private noncomputable def predecessorCocone (a : Fin 2) :
    Cocone (CellTree.restrict diagram (Set.Iio a)) where
  pt := root
  ι := {
    app := fun b ↦ (predecessorInitial a b).to root
    naturality := fun b _ _ ↦ (predecessorInitial a b).hom_ext _ _
  }

private noncomputable def predecessorColimit (a : Fin 2) :
    ColimitCocone (CellTree.restrict diagram (Set.Iio a)) where
  cocone := predecessorCocone a
  isColimit := {
    desc := fun s ↦ Under.mkIdInitial.to s.pt
    fac := fun _ b ↦ (predecessorInitial a b).hom_ext _ _
    uniq := fun _ _ _ ↦ Under.mkIdInitial.hom_ext _ _
  }

private def generatorTarget (a : Fin 2) : Type := Fin.cases PEmpty (fun _ ↦ Unit) a
private def generator (a : Fin 2) : (PEmpty : Type) ⟶ generatorTarget a := ↾PEmpty.elim

private def cellLeg : (a : Fin 2) → generatorTarget a ⟶ (diagram.obj a).right
  | ⟨0, _⟩ => ↾PEmpty.elim
  | ⟨1, _⟩ => ↾Sum.inr
  | ⟨n + 2, h⟩ => False.elim (by omega)

private theorem posPushout :
    IsPushout (generator 1) (↾PEmpty.elim) (cellLeg 1) vertexMap.right := by
  refine IsPushout.of_isColimit' ⟨by ext x; exact x.elim⟩
    (PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inr s.inl) ?_ ?_ ?_)
  · intro s
    rfl
  · intro s
    rfl
  · intro s m hm₁ hm₂
    ext x
    cases x with
    | inl x => exact ConcreteCategory.congr_hom hm₂ x
    | inr x => exact ConcreteCategory.congr_hom hm₁ x

private theorem zeroPushout :
    IsPushout (generator 0) (↾PEmpty.elim) (cellLeg 0) (𝟙 (Bool : Type)) := by
  have hg : generator 0 = 𝟙 (PEmpty : Type) := by ext x; exact x.elim
  rw [hg]
  exact IsPushout.of_id_fst

private noncomputable def original :
    CellTree (ofHoms generator) (Bool : Type) (Fin 2) where
  diagram := diagram
  cellSource _ := PEmpty
  cellTarget := generatorTarget
  cell := generator
  cell_mem a := .mk a
  attach _ := ↾PEmpty.elim
  cellMap := cellLeg
  isPushout a := by
    let e : root ≅ colimit (CellTree.restrict diagram (Set.Iio a)) :=
      (colimit.isoColimitCocone (predecessorColimit a)).symm
    have lift (p : root ⟶ diagram.obj a) :
        (e.hom ≫ CellTree.latchingMap diagram a).right = p.right :=
      congrArg (fun k ↦ Under.Hom.right k) (Under.mkIdInitial.hom_ext _ _)
    fin_cases a
    · refine zeroPushout.of_iso (Iso.refl _) (Iso.refl _) ((Under.forget _).mapIso e)
        (Iso.refl _) (by simp) ?_ (by simp) ?_
      · ext x
        exact x.elim
      · exact (Category.comp_id _).trans (lift (𝟙 root)).symm
    · refine posPushout.of_iso (Iso.refl _) (Iso.refl _) ((Under.forget _).mapIso e)
        (Iso.refl _) (by simp) ?_ (by simp) ?_
      · ext x
        exact x.elim
      · exact (Category.comp_id _).trans (lift vertexMap).symm

private def collapse : (Bool : Type) ⟶ Unit := ↾fun _ ↦ ()
private noncomputable def rebased := original.baseChange collapse

private noncomputable def oldVertexLeg : (Bool ⊕ Unit : Type) ⟶
    (rebased.diagram.obj 1).right := pushout.inl target.hom collapse

private def classifyOld : (Bool ⊕ Unit : Type) ⟶ Bool :=
  ↾Sum.elim (fun _ ↦ false) (fun _ ↦ true)

private def classifyRoot : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false

private theorem classifyComm : target.hom ≫ classifyOld = collapse ≫ classifyRoot := rfl

private noncomputable def isNewPoint : (rebased.diagram.obj 1).right ⟶ (Bool : Type) :=
  pushout.desc classifyOld classifyRoot classifyComm

example :
    oldVertexLeg (Sum.inl false) = oldVertexLeg (Sum.inl true) ∧
      (rebased.cellMap 1) () ≠ (rebased.diagram.obj 1).hom () := by
  have cond := (original.baseChange_root_isPushout collapse 1).w
  constructor
  · exact (ConcreteCategory.congr_hom cond false).trans
      (ConcreteCategory.congr_hom cond true).symm
  · intro h
    have hc := congrArg (fun x ↦ isNewPoint x) h
    have oldLeg : oldVertexLeg ≫ isNewPoint = classifyOld := pushout.inl_desc _ _ _
    have rootLeg : (rebased.diagram.obj 1).hom ≫ isNewPoint = classifyRoot :=
      pushout.inr_desc _ _ _
    have hs := ConcreteCategory.congr_hom oldLeg (Sum.inr () : Bool ⊕ Unit)
    have hr := ConcreteCategory.congr_hom rootLeg ()
    change isNewPoint (oldVertexLeg (Sum.inr ())) = isNewPoint (pushout.inr target.hom collapse ()) at hc
    change isNewPoint (oldVertexLeg (Sum.inr ())) = true at hs
    change isNewPoint (pushout.inr target.hom collapse ()) = false at hr
    rw [hs, hr] at hc
    cases hc

example : weakSaturation.{0} (ofHoms generator)
    (colimit (CellTree.restrict rebased.diagram Set.univ)).hom :=
  rebased.root_mem_weakSaturation
