module

public import HigherToposTheory.Chapter1.CellTreeSaturation
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Changing the root of a cell tree

[HTT Remark A.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818)
pushes out the actual diagram under a root. The pushout functor preserves
the predecessor colimits, including the empty one at a minimal vertex.
The attaching squares are obtained by pasting with the change-of-root
squares for the latching maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] {X X' : C}
  [HasColimitsOfSize.{w,w} C] {A : Type w} [PartialOrder A] [WellFoundedLT A]
  {S : MorphismProperty C} (T : CellTree S X A) (f : X ⟶ X') [HasPushoutsAlong f]

/-- The colimit of the original restricted diagram, pushed out along the root
map, is canonically isomorphic to the colimit of the pushed-out diagram. -/
noncomputable def baseChangeColimitIso (B : Set A) :
    (Under.pushout f).obj (colimit (restrict T.diagram B)) ≅
      colimit (restrict (T.diagram ⋙ Under.pushout f) B) :=
  preservesColimitIso (Under.pushout f) (restrict T.diagram B)

@[reassoc (attr := simp)]
theorem ι_baseChangeColimitIso_inv {B : Set A} (a : B) :
    colimit.ι (restrict (T.diagram ⋙ Under.pushout f) B) a ≫
      (T.baseChangeColimitIso f B).inv =
        (Under.pushout f).map (colimit.ι (restrict T.diagram B) a) :=
  ι_preservesColimitIso_inv (Under.pushout f) (restrict T.diagram B) a

@[reassoc]
theorem inclusion_baseChangeColimitIso_inv {B E : Set A} (h : B ⊆ E) :
    inclusion (T.diagram ⋙ Under.pushout f) h ≫ (T.baseChangeColimitIso f E).inv =
      (T.baseChangeColimitIso f B).inv ≫ (Under.pushout f).map (inclusion T.diagram h) := by
  apply colimit.hom_ext
  intro a
  simp only [ι_inclusion_assoc, ι_baseChangeColimitIso_inv, ι_baseChangeColimitIso_inv_assoc,
    ← Functor.map_comp, ι_inclusion]

@[reassoc]
theorem baseChangeColimitIso_inv_latchingMap (a : A) :
    (T.baseChangeColimitIso f (Set.Iio a)).inv ≫
      (Under.pushout f).map (latchingMap T.diagram a) =
        latchingMap (T.diagram ⋙ Under.pushout f) a := by
  apply colimit.hom_ext
  intro b
  simp only [ι_baseChangeColimitIso_inv_assoc, ← Functor.map_comp, ι_latchingMap]
  rfl

omit [HasColimitsOfSize C] in
private theorem isPushout_rootChange {P Q : Under X} (u : P ⟶ Q) :
    IsPushout u.right (pushout.inl P.hom f) (pushout.inl Q.hom f)
      ((Under.pushout f).map u).right := by
  let comparison : pushout P.hom f ⟶ pushout Q.hom f :=
    ((Under.pushout f).map u).right
  change IsPushout u.right (pushout.inl P.hom f) (pushout.inl Q.hom f) comparison
  have h : pushout.inr P.hom f ≫ comparison = pushout.inr Q.hom f :=
    pushout.inr_desc _ _ _
  have h' : u.right ≫ pushout.inl Q.hom f = pushout.inl P.hom f ≫ comparison :=
    (pushout.inl_desc _ _ _).symm
  apply IsPushout.of_left _ h' (IsPushout.of_hasPushout P.hom f)
  rw [Under.w u, h]
  exact IsPushout.of_hasPushout _ _

/-- HTT Remark A.1.5.3. Push out the root and each vertex of a cell tree.
The indexing poset and generating arrows are shared with the original tree. -/
noncomputable def baseChange : CellTree S X' A where
  diagram := T.diagram ⋙ Under.pushout f
  cellSource := T.cellSource
  cellTarget := T.cellTarget
  cell := T.cell
  cell_mem := T.cell_mem
  attach a :=
    T.attach a ≫ pushout.inl (colimit (restrict T.diagram (Set.Iio a))).hom f ≫
      (T.baseChangeColimitIso f (Set.Iio a)).hom.right
  cellMap a := T.cellMap a ≫ pushout.inl (T.diagram.obj a).hom f
  isPushout a := by
    let e := (Under.forget X').mapIso (T.baseChangeColimitIso f (Set.Iio a))
    have sq := (T.isPushout a).paste_vert (isPushout_rootChange f (latchingMap T.diagram a))
    refine sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp only [Iso.refl_hom, Category.id_comp, Category.assoc]
      rfl
    · let leg := T.cellMap a ≫ pushout.inl (T.diagram.obj a).hom f
      exact (Category.comp_id leg).trans (Category.id_comp leg).symm
    · have h : (T.baseChangeColimitIso f (Set.Iio a)).hom ≫
          latchingMap (T.diagram ⋙ Under.pushout f) a =
            (Under.pushout f).map (latchingMap T.diagram a) := by
        rw [← T.baseChangeColimitIso_inv_latchingMap f a, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).trans (congrArg (fun g ↦ Under.Hom.right g) h).symm

/-- At each vertex the rebased root leg is the actual pushout of the old root leg. -/
theorem baseChange_root_isPushout (a : A) :
    IsPushout (T.diagram.obj a).hom f (pushout.inl (T.diagram.obj a).hom f)
      ((T.baseChange f).diagram.obj a).hom :=
  IsPushout.of_hasPushout _ _

end HigherToposTheory.CellTree
