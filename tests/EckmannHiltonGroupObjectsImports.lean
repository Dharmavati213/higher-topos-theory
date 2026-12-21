module

import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects

/-! Narrow-import check for `HigherToposTheory.Chapter7.EckmannHiltonGroupObjects`.

The equivalences apply to any category with finite products, through Mathlib's chosen cartesian
monoidal structure and its unique braiding. The module exposes the bodies that downstream
computations unfold: the functor of each equivalence and the products in `CommGrp C`. -/

open CategoryTheory Limits MonoidalCategory HigherToposTheory

universe v u

namespace EckmannHiltonGroupObjectsImportTests

section FiniteProducts

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

variable (D : Type u) [Category.{v} D] [HasFiniteProducts D]

/-- A category with finite products satisfies the hypotheses of both equivalences. -/
noncomputable example : (Grp (Grp D) ≌ CommGrp D) × (Grp (CommGrp D) ≌ CommGrp D) :=
  (grpGrpEquivCommGrp, grpCommGrpEquivCommGrp)

end FiniteProducts

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

example : (grpCommGrpEquivCommGrp (C := C)).functor = Grp.forget (CommGrp C) := rfl

example (G : Grp (Grp C)) : (grpGrpEquivCommGrp.functor.obj G).X = G.X.X := rfl

example (G H : CommGrp C) : (G ⊗ H).X = G.X ⊗ H.X := rfl

example (H : CommGrp C) : (grpCommGrpEquivCommGrp.inverse.obj H).X = H := rfl

end EckmannHiltonGroupObjectsImportTests

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.eckmannHilton_eq_mul,
  ``HigherToposTheory.eckmannHilton_eq_one,
  ``HigherToposTheory.eckmannHilton_isCommMonObj,
  ``HigherToposTheory.eckmannHilton_grp_mul,
  ``HigherToposTheory.eckmannHilton_grp_one,
  ``HigherToposTheory.eckmannHilton_grp_inv,
  ``HigherToposTheory.eckmannHilton_grp_isCommMonObj,
  ``HigherToposTheory.grpGrpToCommGrp,
  ``HigherToposTheory.grpGrpToCommGrp_obj_X,
  ``HigherToposTheory.grpGrpToCommGrp_map_hom,
  ``HigherToposTheory.commGrpToGrpGrp,
  ``HigherToposTheory.commGrpToGrpGrp_obj_X,
  ``HigherToposTheory.commGrpToGrpGrp_map_hom_hom,
  ``HigherToposTheory.grpGrpEquivCommGrp,
  ``HigherToposTheory.grpGrpEquivCommGrp_functor_comp_forget₂Grp,
  ``HigherToposTheory.commGrpMonoidalCategoryStruct,
  ``HigherToposTheory.commGrpMonoidalCategory,
  ``HigherToposTheory.commGrpCartesianMonoidalCategory,
  ``HigherToposTheory.commGrp_tensorObj_X,
  ``HigherToposTheory.commGrp_tensorUnit_X,
  ``HigherToposTheory.commGrp_fst_hom,
  ``HigherToposTheory.commGrp_snd_hom,
  ``HigherToposTheory.commGrp_lift_hom,
  ``HigherToposTheory.commGrpGrpObj,
  ``HigherToposTheory.commGrpGrpObj_isMonHom,
  ``HigherToposTheory.eckmannHilton_commGrp_mul,
  ``HigherToposTheory.eckmannHilton_commGrp_one,
  ``HigherToposTheory.eckmannHilton_commGrp_inv,
  ``HigherToposTheory.commGrpToGrpCommGrp,
  ``HigherToposTheory.commGrpToGrpCommGrp_obj_X,
  ``HigherToposTheory.commGrpToGrpCommGrp_map_hom_hom,
  ``HigherToposTheory.grpCommGrpEquivCommGrp]
