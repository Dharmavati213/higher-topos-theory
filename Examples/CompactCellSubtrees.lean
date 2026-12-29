module

import HigherToposTheory.Chapter1.CompactCellSubtrees
import Mathlib.CategoryTheory.Presentable.Type

/-!
A one-vertex cell tree adjoins a point to the infinite root ℕ. The actual
colimit over its whole lower subtree is finitely presentable under ℕ, although
its underlying type is not.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

private noncomputable def attached : Under (Nat : Type) :=
  Under.mk (coprod.inr : (Nat : Type) ⟶ (PUnit : Type) ⨿ Nat)

private noncomputable def diagram : Fin 1 ⥤ Under (Nat : Type) :=
  (Functor.const _).obj attached

private theorem noPredecessors (a : Fin 1) (b : Set.Iio a) : False := by
  have h : b.val < a := b.property
  exact lt_irrefl a (by simpa only [Subsingleton.elim b.val a] using h)

private noncomputable def initialLatch (a : Fin 1) :
    IsInitial (colimit (CellTree.restrict diagram (Set.Iio a))) :=
  IsInitial.ofUniqueHom (fun Y ↦ colimit.desc _ {
    pt := Y
    ι.app b := (noPredecessors a b).elim }) (by
      intro Y m
      apply colimit.hom_ext
      intro b
      exact (noPredecessors a b).elim)

private def emptyInitial : IsInitial (Empty : Type) :=
  IsInitial.ofUniqueHom (fun _ ↦ ↾Empty.elim) (by
    intro Y m
    ext x
    exact x.elim)

private noncomputable def tree : CellTree (⊤ : MorphismProperty (Type 0)) (Nat : Type) (Fin 1) where
  diagram := diagram
  cellSource _ := Empty
  cellTarget _ := PUnit
  cell _ := emptyInitial.to _
  cell_mem _ := trivial
  attach _ := emptyInitial.to _
  cellMap _ := coprod.inl
  isPushout a := by
    let e := (Under.mkIdInitial (X := (Nat : Type))).uniqueUpToIso (initialLatch a)
    have h : e.hom.right = (colimit (CellTree.restrict diagram (Set.Iio a))).hom := by
      simpa only [Under.mk_hom, Category.id_comp] using Under.w e.hom
    refine (IsPushout.of_is_coproduct (colimit.isColimit (pair (PUnit : Type) (Nat : Type)))
      emptyInitial).of_iso (Iso.refl _) (Iso.refl _) ((Under.forget (Nat : Type)).mapIso e)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · apply emptyInitial.hom_ext
    · change (coprod.inl : (PUnit : Type) ⟶ (PUnit : Type) ⨿ Nat) ≫ 𝟙 _ = 𝟙 _ ≫ coprod.inl
      simp
    · change (coprod.inr : (Nat : Type) ⟶ (PUnit : Type) ⨿ Nat) ≫ 𝟙 _ =
        e.hom.right ≫ (CellTree.latchingMap diagram a).right
      rw [Category.comp_id, h]
      exact (Under.w (CellTree.latchingMap diagram a)).symm

example :
    IsCardinalPresentable (colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1))))
      Cardinal.aleph0.{0} ∧
    ¬ IsCardinalPresentable (colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1)))).right
      Cardinal.aleph0.{0} := by
  have hT : tree.IsKappaGood Cardinal.aleph0.{0} :=
    ⟨fun _ ↦ by
        change IsCardinalPresentable (Empty : Type) Cardinal.aleph0
        exact (hasCardinalLT_aleph0_iff _).2 inferInstance |>.isCardinalPresentable,
      fun _ ↦ by
        change IsCardinalPresentable (PUnit : Type) Cardinal.aleph0
        exact (hasCardinalLT_aleph0_iff _).2 inferInstance |>.isCardinalPresentable,
      fun _ ↦ (hasCardinalLT_aleph0_iff _).2 inferInstance⟩
  refine ⟨hT.isCardinalPresentable_restrict ((hasCardinalLT_aleph0_iff _).2 inferInstance),
    fun h ↦ ?_⟩
  let targetMap : colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1))) ⟶ attached :=
    colimit.desc _ { pt := attached, ι.app _ := 𝟙 attached }
  let back : attached.right ⟶ (Nat : Type) := coprod.desc (↾fun _ ↦ 0) (𝟙 _)
  have rightInverse : (colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1)))).hom ≫
      targetMap.right ≫ back = 𝟙 _ := by
    rw [← Category.assoc, Under.w]
    exact coprod.inr_desc _ _
  have injective : Function.Injective
      (colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1)))).hom :=
    (show Function.LeftInverse (targetMap.right ≫ back)
        (colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1)))).hom from
      fun n ↦ ConcreteCategory.congr_hom rightInverse n).injective
  let : Finite (colimit (CellTree.restrict tree.diagram (Set.univ : Set (Fin 1)))).right :=
    (hasCardinalLT_aleph0_iff _).1 ((Types.isCardinalPresentable_iff _).1 h)
  let : Finite Nat := Finite.of_injective _ injective
  exact not_finite Nat
