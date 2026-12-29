module

import HigherToposTheory.Chapter1.CellTreeRootDescent
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Presentable.Type

/-! The first cell is attached at the point missing from the initial root.
It retains that attachment and the free cell point after descent and cobase change. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

noncomputable section

private abbrev roots : Fin 2 ⥤ Type where
  obj i := Fin (i.val + 1)
  map f := ↾Fin.castLE (Nat.succ_le_succ (leOfHom f))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private def terminalRoot : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfLE (by omega)) (fun _ _ ↦ Subsingleton.elim _ _)

local notation "X" => (Fin 2 : Type)

private def includeRoot : X ⟶ Fin 2 ⊕ Unit := ↾Sum.inl
private def newCell : (Bool : Type) ⟶ Fin 2 ⊕ Unit :=
  ↾fun b ↦ if b then Sum.inr () else Sum.inl 1
private def generator : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false
private def atLaterPoint : (Unit : Type) ⟶ X := ↾fun _ ↦ 1

private def vertices : Fin 1 ⥤ Under X := (Functor.const _).obj (Under.mk includeRoot)

private theorem noPredecessors (a : Fin 1) (b : Set.Iio a) : False := by
  have h := b.property
  change b.val.val < a.val at h
  omega

private def latchInitial (a : Fin 1) : IsInitial (colimit (CellTree.restrict vertices (Set.Iio a))) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ colimit.desc _ (Cocone.mk Y { app := fun b ↦ (noPredecessors a b).elim }))
    (fun _ _ ↦ colimit.hom_ext (fun b ↦ (noPredecessors a b).elim))

private def originalRootIso (a : Fin 1) :
    Under.mk (𝟙 X) ≅ colimit (CellTree.restrict vertices (Set.Iio a)) :=
  Under.mkIdInitial.uniqueUpToIso (latchInitial a)

private theorem attachingSquare : IsPushout generator atLaterPoint newCell includeRoot := by
  refine IsPushout.of_isColimit' ⟨rfl⟩
    (PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inr (fun _ ↦ s.inl true)) ?_ ?_ ?_)
  · intro s
    ext b
    cases b
    · exact (ConcreteCategory.congr_hom s.condition ()).symm
    · rfl
  · intro s
    rfl
  · intro s m h₁ h₂
    ext v
    cases v with
    | inl x => exact ConcreteCategory.congr_hom h₂ x
    | inr u =>
      cases u
      exact ConcreteCategory.congr_hom h₁ true

private def original : CellTree (ofHoms (fun _ : Unit ↦ generator)) X (Fin 1) where
  diagram := vertices
  cellSource _ := Unit
  cellTarget _ := Bool
  cell _ := generator
  cell_mem _ := .mk ()
  attach a := atLaterPoint ≫ (originalRootIso a).hom.right
  cellMap _ := newCell
  isPushout a := by
    refine attachingSquare.of_iso (Iso.refl _) (Iso.refl _)
      ((Under.forget X).mapIso (originalRootIso a)) (Iso.refl _) (by simp) (by simp)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    have h := Under.mkIdInitial.hom_ext
      ((originalRootIso a).hom ≫ CellTree.latchingMap vertices a)
      (Under.homMk includeRoot (Category.id_comp _))
    exact (Category.comp_id _).trans (congrArg Under.Hom.right h).symm

private def descended : original.RootDescent Cardinal.aleph0 := by
  letI : IsCardinalFiltered (Fin 2) Cardinal.aleph0 :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  exact original.descendFromPresentation (colimitOfDiagramTerminal terminalRoot roots)
    Cardinal.aleph0 ((hasCardinalLT_aleph0_iff _).2 inferInstance) 0
    (fun _ ↦ ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable)
    (fun _ ↦ by
      change IsCardinalPresentable (Unit : Type) Cardinal.aleph0
      exact ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable)

/-- The attaching point cannot factor through the initial root of the presentation. -/
example (x : roots.obj (0 : Fin 2)) :
    roots.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) x ≠ (1 : Fin 2) := by
  intro h
  have hv : x.val = 1 := congrArg Fin.val h
  have hx : x.val < 1 := x.isLt
  omega

set_option backward.isDefEq.respectTransparency false in
example :
    (∃ x : descended.root, descended.rootMap x = 1) ∧
      ∀ x : descended.root, (descended.cellMap 0) true ≠ (descended.diagram.obj 0).hom x := by
  constructor
  · let K := CellTree.restrict descended.diagram (Set.Iio (0 : Fin 1))
    let l : colimit K ⟶ Under.mk (𝟙 descended.root) :=
      colimit.desc _ (Cocone.mk _ {
        app := fun b ↦ (noPredecessors 0 b).elim
        naturality := fun {b _} _ ↦ (noPredecessors 0 b).elim })
    let p := descended.comparison.whisker
      (show Monotone (Subtype.val : Set.Iio (0 : Fin 1) → Fin 1) from fun _ _ h ↦ h).functor
    have hl : l.right ≫ descended.rootMap =
        p.colimitMap ≫ (originalRootIso 0).inv.right := by
      apply CellTree.RootComparison.colimit_right_hom_ext
      · rw [← Category.assoc, Under.w l]
        change 𝟙 descended.root ≫ descended.rootMap = _
        erw [Category.id_comp, p.root_colimitMap_assoc, Under.w]
        exact (Category.comp_id _).symm
      · intro b
        exact (noPredecessors 0 b).elim
    refine ⟨l.right ((descended.attach 0) ()), ?_⟩
    have hattach : descended.attach 0 ≫ l.right ≫ descended.rootMap = atLaterPoint := by
      erw [hl, ← Category.assoc, descended.attach_eq]
      change (atLaterPoint ≫ (originalRootIso 0).hom.right) ≫ (originalRootIso 0).inv.right = atLaterPoint
      rw [Category.assoc, Under.hom_right_inv_right]
      exact Category.comp_id _
    exact ConcreteCategory.congr_hom hattach ()
  · intro x h
    have he := congrArg (fun y ↦ descended.comparison.app (0 : Fin 1) y) h
    have h₁ := ConcreteCategory.congr_hom (descended.cellMap_eq 0) true
    have h₂ := ConcreteCategory.congr_hom (descended.comparison.root_app 0) x
    change descended.comparison.app 0 ((descended.cellMap 0) true) = Sum.inr () at h₁
    change descended.comparison.app 0 ((descended.diagram.obj 0).hom x) =
      Sum.inl (descended.rootMap x) at h₂
    have hx : (Sum.inr () : Fin 2 ⊕ Unit) = Sum.inl (descended.rootMap x) :=
      h₁.symm.trans (he.trans h₂)
    cases hx
