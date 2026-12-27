module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Relative coinduction of a chosen factor

Pulling cofree evaluation back over a strict diagram preserves the literal
indexing equations. In the group case the objects are tuples over the
translates of the target, and the action reindexes those tuples.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.StrictificationCoinducedCover

noncomputable section

universe u v w

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A]
  [HasProducts.{u} A] [HasPullbacks A]

/-- Relative coinduction from the component at `j` to the diagram over `Y`. -/
def relative (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) : I ⥤ A :=
  pullback ((evaluationAdjunctionLeft A j).unit.app Y) ((evaluationRightAdjoint A j).map b)

/-- The projection from the relative coinduction to its base diagram. -/
def toTarget (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) : relative Y j b ⟶ Y :=
  pullback.fst _ _

/-- The projection to the factor indexed by an arrow to `j`. -/
def coordinate (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I} (g : k ⟶ j) :
    (relative Y j b).obj k ⟶ B :=
  (pullback.snd ((evaluationAdjunctionLeft A j).unit.app Y)
    ((evaluationRightAdjoint A j).map b)).app k ≫ Pi.π (fun _ : k ⟶ j ↦ B) g

omit [HasPullbacks A] in
private theorem cofree_map_π (j : I) {B C : A} (b : B ⟶ C) (k : I) (g : k ⟶ j) :
    ((evaluationRightAdjoint A j).map b).app k ≫ Pi.π (fun _ : k ⟶ j ↦ C) g =
      Pi.π (fun _ : k ⟶ j ↦ B) g ≫ b :=
  Pi.lift_comp_π _ _

omit [HasPullbacks A] in
private theorem unit_π (Y : I ⥤ A) (j k : I) (g : k ⟶ j) :
    ((evaluationAdjunctionLeft A j).unit.app Y).app k ≫ Pi.π (fun _ : k ⟶ j ↦ Y.obj j) g =
      Y.map g := by
  rw [evaluationAdjunctionLeft_unit_app_app]
  change Pi.lift (fun h : k ⟶ j ↦ Y.map h) ≫ Pi.π (fun _ : k ⟶ j ↦ Y.obj j) g = _
  exact Pi.lift_comp_π _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem coordinate_over (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I}
    (g : k ⟶ j) : coordinate Y j b g ≫ b = (toTarget Y j b).app k ≫ Y.map g := by
  have h := NatTrans.congr_app (pullback.condition (f := (evaluationAdjunctionLeft A j).unit.app Y)
    (g := (evaluationRightAdjoint A j).map b)) k
  have h' := (congrArg (fun f ↦ f ≫ Pi.π (fun _ : k ⟶ j ↦ Y.obj j) g) h).symm
  simp only [NatTrans.comp_app, Category.assoc, cofree_map_π, unit_π] at h'
  simpa only [coordinate, toTarget, Category.assoc] using h'

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem map_coordinate (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k l : I}
    (f : k ⟶ l) (g : l ⟶ j) :
    (relative Y j b).map f ≫ coordinate Y j b g = coordinate Y j b (f ≫ g) := by
  unfold coordinate
  rw [← Category.assoc, NatTrans.naturality, Category.assoc, evaluationRightAdjoint_obj_map,
    Pi.lift_comp_π]

/-- A chosen factor of the component of `η` defines a literal natural map to
the relative coinduction. -/
def lift {X Y : I ⥤ A} (η : X ⟶ Y) (j : I) {B : A} {b : B ⟶ Y.obj j}
    (a : X.obj j ⟶ B) (fac : a ≫ b = η.app j) : X ⟶ relative Y j b :=
  pullback.lift η ((evaluationAdjunctionLeft A j).homEquiv X B a) (by
    have h := (evaluationAdjunctionLeft A j).homEquiv_naturality_left_square η (𝟙 (Y.obj j)) a b
      (by simpa using fac.symm)
    change η ≫ ((evaluationAdjunctionLeft A j).homEquiv Y _)
      (𝟙 (((evaluation I A).obj j).obj Y)) = _ at h
    rwa [Adjunction.homEquiv_id] at h)

@[reassoc (attr := simp)]
theorem lift_toTarget {X Y : I ⥤ A} (η : X ⟶ Y) (j : I) {B : A} {b : B ⟶ Y.obj j}
    (a : X.obj j ⟶ B) (fac : a ≫ b = η.app j) :
    lift η j a fac ≫ toTarget Y j b = η := pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem lift_coordinate {X Y : I ⥤ A} (η : X ⟶ Y) (j : I) {B : A} {b : B ⟶ Y.obj j}
    (a : X.obj j ⟶ B) (fac : a ≫ b = η.app j) {k : I} (g : k ⟶ j) :
    (lift η j a fac).app k ≫ coordinate Y j b g = X.map g ≫ a := by
  have h : (lift η j a fac).app k ≫
      (pullback.snd ((evaluationAdjunctionLeft A j).unit.app Y)
        ((evaluationRightAdjoint A j).map b)).app k =
      ((evaluationAdjunctionLeft A j).homEquiv X B a).app k :=
    NatTrans.congr_app (pullback.lift_snd _ _ _) k
  rw [coordinate, ← Category.assoc, h, Adjunction.homEquiv_unit]
  rw [NatTrans.comp_app, Category.assoc, cofree_map_π, ← Category.assoc]
  exact congrArg (fun g ↦ g ≫ a) (unit_π X j k g)

variable [ModelCategory A]

set_option backward.isDefEq.respectTransparency false in
/-- Relative coinduction sends a trivial fibration to a strict pointwise
trivial fibration. Each component is a base change of a small product of
copies of the given trivial fibration. -/
theorem toTarget_trivialFibration (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j)
    (hb : trivialFibrations A b) (k : I) : trivialFibrations A ((toTarget Y j b).app k) := by
  apply (trivialFibrations A).of_isPullback
    (((IsPullback.of_hasPullback ((evaluationAdjunctionLeft A j).unit.app Y)
      ((evaluationRightAdjoint A j).map b)).map ((evaluation I A).obj k)).flip)
  rw [evaluation_obj_map, evaluationRightAdjoint_map_app]
  have h : Pi.lift (fun g : k ⟶ j ↦ Pi.π _ g ≫ b) = Limits.Pi.map (fun _ : k ⟶ j ↦ b) :=
    Pi.hom_ext _ _ (by simp)
  change trivialFibrations A (Pi.lift (fun g : k ⟶ j ↦ Pi.π _ g ≫ b))
  exact h.symm ▸ (show trivialFibrations A (Limits.Pi.map (fun _ : k ⟶ j ↦ b)) from
    MorphismProperty.limMap _ (fun _ ↦ hb))

end

end HigherToposTheory.StrictificationCoinducedCover
