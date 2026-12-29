module

import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.EquivalentVertexExamples

noncomputable section

private abbrev Interval := coherentIso.{3}
private abbrev Total := Interval ⊗ Interval
private abbrev x : Interval _⦋0⦌ := coherentIso.x₀
private abbrev y : Interval _⦋0⦌ := coherentIso.x₁

private def sourceOnly : ObjectProperty Interval.HomotopyCategory :=
  fun c ↦ c = HomotopyCategory.mk x

private theorem target_notMem : y ∉ (fullSubcategory Interval sourceOnly).obj (op ⦋0⦌) := by
  intro h
  have he : HomotopyCategory.mk y = HomotopyCategory.mk x :=
    (mem_fullSubcategory_obj_zero sourceOnly y).1 h
  have hxy : y = x := HomotopyCategory.objEquiv.symm.injective he
  have hlabel := congrArg (fun v : Interval _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hxy
  cases hlabel

private abbrev projection : Total ⟶ Interval := fst _ _
private abbrev diagram : Interval ⟶ Total := lift (𝟙 _) (𝟙 _)

private theorem projection_lifts : (monomorphisms SSet.{3}).rlp projection :=
  coherentIso.rlp_cylinder_fst Interval

private instance : InnerFibration projection :=
  ⟨fun _ _ k hk ↦ projection_lifts k (innerHornInclusions_le_monomorphisms k hk)⟩

private instance : Total.Quasicategory := quasicategory_of_innerFibration projection

private theorem forward_isIso : IsIso (HomotopyCategory.homMk coherentIso.hom.{3}) :=
  (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩

-- The full subcategory contains only x. The coherent edge goes from x to
-- the distinct excluded vertex y, and the base of the diagonal is the whole interval.
example :
    y ∉ (fullSubcategory Interval sourceOnly).obj (op ⦋0⦌) ∧
      IsRelativeColimitDiagram projection (inducedCommaCone sourceOnly diagram y) ∧
      IsRelativeColimitDiagram projection (inducedCommaCone sourceOnly diagram x) ∧
      simplicialJoinInr (commaLink sourceOnly y) Δ[0] ≫
        inducedCommaCone sourceOnly diagram y ≫ projection = SSet.const y := by
  have hx : sourceOnly (vertexAt x 0) := by
    change HomotopyCategory.mk (Interval.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) =
      HomotopyCategory.mk x
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by decide, op_id, Interval.map_id]
    rfl
  have h := isRelativeColimitDiagram_inducedCommaCone_of_included
    (P := sourceOnly) (p := projection) diagram x hx
  have hiff := isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalenceEdge
    sourceOnly projection diagram coherentIso.hom forward_isIso
  have hy := hiff.1 h
  let : IsIso (HomotopyCategory.homMk coherentIso.hom.{3}) := forward_isIso
  have hback := (isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalentVertices
    sourceOnly projection diagram (asIso (HomotopyCategory.homMk coherentIso.hom.{3}))).2 hy
  refine ⟨target_notMem, hy, hback, ?_⟩
  change simplicialJoinInr _ _ ≫
    (linkEvaluation (fullSubcategory Interval sourceOnly).ι (SSet.yonedaEquiv.symm y) ≫ diagram) ≫
    projection = SSet.const y
  have hbase : diagram ≫ projection = 𝟙 Interval := lift_fst _ _
  rw [Category.assoc, hbase, Category.comp_id, linkEvaluation_inr, SSet.yonedaEquiv_symm_zero]

end

end HigherToposTheory.PointwiseKanExtension.EquivalentVertexExamples
