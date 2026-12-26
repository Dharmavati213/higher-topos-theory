module

public import HigherToposTheory.Chapter7.ProOpenInverseImage
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison

import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.OpenRestriction
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.PosetColocalization

/-!
# The collapse unit for pro-open restriction

The collage used to compute inverse images along pro-open inclusions has a collapse onto the
compact opens of the core. Its counit on the underlying posets induces a unit on presheaves
via precomposition on opposite nerves. The mixed edge at an ambient compact open runs from
that open to its literal trace in the core.

This is part of the pro-open inverse image computation (Hub #4676 and #4112), toward HTT 7.3.6.12.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

open MonotoneCollage

universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X]
variable (𝓕 : CompactOpenFilter X)

private theorem targetCollapse_le (x : MonotoneCollage 𝓕.trace) :
    targetHom 𝓕.trace (collapseOrderHom 𝓕.trace x) ≤ x := by
  cases x with
  | source U => exact target_le_source.2 (le_refl (𝓕.trace U))
  | target K => exact target_le_target.2 (le_refl K)

private abbrev targetNerve := nerveMap (targetHom 𝓕.trace).monotone.functor.op
private abbrev collapseNerve := nerveMap (collapseOrderHom 𝓕.trace).monotone.functor.op

private abbrev collapseCylinder :=
  counitCylinder (targetHom 𝓕.trace) (collapseOrderHom 𝓕.trace) (𝓕.targetCollapse_le)

private theorem targetNerve_comp_collapseNerve :
    𝓕.targetNerve ≫ 𝓕.collapseNerve = 𝟙 _ :=
  congrArg nerveMap (CategoryTheory.Functor.ext (G := 𝟭 _) (fun _ ↦ rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem targetNerve_whisker_collapseCylinder :
    (𝓕.targetNerve ▷ (Δ[1] : SSet.{u + 1})) ≫ 𝓕.collapseCylinder =
      fst _ _ ≫ 𝓕.targetNerve := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (𝓕.targetCollapse_le)
    (op (target (z.1.obj k).unop))
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim id id

private theorem collapseCylinder_comp_collapseNerve :
    𝓕.collapseCylinder ≫ 𝓕.collapseNerve = fst _ _ ≫ 𝓕.collapseNerve := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (𝓕.targetCollapse_le) (z.1.obj k)
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim
    (congrArg (collapseOrderHom 𝓕.trace).monotone.functor.op.obj)
    (congrArg (collapseOrderHom 𝓕.trace).monotone.functor.op.obj)

/-- The unit transformation on presheaves of spaces induced by the original collapse cylinder. -/
noncomputable def collapsePrecompositionUnit :
    AdjunctionUnitTransformation
      ((pre (nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u})
      ((pre (nerveMap (collapseOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}) := by
  refine simplicialHomotopyOfCylinder (IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _) ?_ ?_
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl,
      show SSet.ι₀ ≫ 𝓕.collapseCylinder = 𝟙 _ from ι₀_nerveNatTransCylinder _,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl,
      show SSet.ι₁ ≫ 𝓕.collapseCylinder = 𝓕.collapseNerve ≫ 𝓕.targetNerve from
        ι₁_nerveNatTransCylinder _, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- The prescribed transformation is a unit for the collapse adjunction. -/
theorem collapsePrecompositionUnit_isUnit : 𝓕.collapsePrecompositionUnit.IsUnit := by
  let : ((ihom (nerve (MonotoneCollage 𝓕.trace)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine 𝓕.collapsePrecompositionUnit.isUnit_of_strict ?_ ?_ ?_
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, 𝓕.targetNerve_comp_collapseNerve,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · change IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ ≫
        (pre 𝓕.targetNerve).app _ = _
    rw [IrreducibleSpaceShape.preCylinder_pre, 𝓕.targetNerve_whisker_collapseCylinder,
      IrreducibleSpaceShape.preCylinder_fst]
  · change ((pre 𝓕.collapseNerve).app _ ▷ (Δ[1] : SSet.{u + 1})) ≫
        IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ = _
    rw [IrreducibleSpaceShape.pre_preCylinder, 𝓕.collapseCylinder_comp_collapseNerve,
      IrreducibleSpaceShape.preCylinder_fst]

private theorem collapseCylinder_source (U : CompactOpen X) :
    cylinderEdge 𝓕.collapseCylinder (posetOpVertex (source U)) =
      (nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl (𝓕.trace U)))).op)).edge :=
  WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the prescribed unit at an original compact open gives the mixed collage
edge from that open to its trace. -/
theorem collapsePrecompositionUnit_evalSource
    (G : nerve (MonotoneCollage 𝓕.trace)ᵒᵖ ⟶ spaces.{u}) (U : CompactOpen X) :
    ((𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} G)).map
      (evalAtVertex (posetOpVertex (source U)) spaces.{u})).edge =
    (posetRestrictionEdge G (target_le_source.2 (le_refl (𝓕.trace U)))).edge := by
  rw [Edge.map_edge, show (𝓕.collapsePrecompositionUnit.component
      (functionSpaceVertexEquiv _ spaces.{u} G)).edge =
      cylinderEdge 𝓕.collapsePrecompositionUnit.h (functionSpaceVertexEquiv _ spaces.{u} G)
    from SSet.yonedaEquiv.symm.injective (by
      rw [AdjunctionUnitTransformation.component_yoneda, cylinderEdge, Equiv.symm_apply_apply]), ← cylinderEdge_comp]
  change cylinderEdge (IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ ≫
    evalAtVertex (posetOpVertex (source U)) spaces.{u}) _ = _
  rw [cylinderEdge_preCylinder, Equiv.symm_apply_apply, 𝓕.collapseCylinder_source]
  unfold posetRestrictionEdge
  rfl

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
