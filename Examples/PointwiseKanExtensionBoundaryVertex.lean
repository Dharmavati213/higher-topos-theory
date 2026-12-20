module

import all HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryVertex

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension.Examples

open ParametrizedFatUndercategory

noncomputable section

private abbrev B := (Δ[1] : SSet.{1})
private abbrev A := (Δ[0] : SSet.{1})
private abbrev T := (∂Δ[1] : SSet.{1})
private abbrev D := B ⊗ B
private abbrev p : D ⟶ B := fst B B
private abbrev j : T ⟶ B := (SSet.boundary 1).ι

private def selected : ObjectProperty B.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) = 0

private def outside : OutsideSimplex selected := by
  let x : B _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  refine ⟨0, ⟨x, ?_⟩⟩
  change SSet.stdSimplex.obj₀Equiv (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) ≠ 0
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
    op_id, B.map_id]
  change SSet.stdSimplex.obj₀Equiv x ≠ 0
  rw [Equiv.apply_symm_apply]
  decide

private abbrev K := cellLink selected outside
private abbrev J := simplicialJoin K A

private abbrev prefixMap : K ⟶ B :=
  simplicialJoinInl K A ≫ outsideCellEvaluation selected outside

private abbrev family : B ⊗ B ⟶ D := lift (snd B B) (fst B B)
private abbrev boundary : T ⊗ B ⟶ D := j ▷ B ≫ family

private theorem boundary_base : boundary ≫ p = snd T B ≫ 𝟙 B := by
  simp only [Category.assoc, lift_fst, whiskerRight_snd, Category.comp_id]

private abbrev q : K ⟶ (ihom B).obj D :=
  curry (B ◁ prefixMap ≫ family)

private abbrev fatCellMap : fatJoin K A ⟶ (ihom T).obj D :=
  fatJoinComparison K A ≫ outsideCellEvaluation selected outside ≫
    boundaryFamilyBase j p (𝟙 B) boundary boundary_base ≫ (boundaryFamilyComparison j p).fst

private theorem fatCellMap_left :
    fatJoinInl K A ≫ fatCellMap = q ≫ (pre j).app D := by
  have hfst : boundaryFamilyBase j p (𝟙 B) boundary boundary_base ≫
      (boundaryFamilyComparison j p).fst = curry boundary :=
    (boundaryFamilyComparison j p).isPullback.lift_fst _ _ _
  rw [fatJoinInl_comparison_assoc]
  calc
    _ = prefixMap ≫ curry boundary := by
      exact (Category.assoc _ _ _).symm.trans (congrArg (prefixMap ≫ ·) hfst)
    _ = q ≫ (pre j).app D := by
      rw [curry_pre_app, ← curry_natural_left]
      apply congrArg curry
      simp only [whisker_exchange_assoc]

private def bottom : A ⟶ fatUndercategory (q ≫ (pre j).app D) :=
  (fatUndercategoryHomEquiv _ A).symm ⟨fatCellMap, fatCellMap_left⟩

private theorem bottom_map : (fatUndercategoryHomEquiv _ A bottom).val = fatCellMap :=
  congrArg Subtype.val ((fatUndercategoryHomEquiv _ A).apply_symm_apply ⟨fatCellMap, fatCellMap_left⟩)

-- The two coordinates distinguish the boundary parameter and the chosen
-- interval vertex. The base is the projection to the interval.
example :
    let qB := parameterHomEquiv B K D q
    let z := boundaryFirstVertexMap 0 ≫ j
    let c : J ⟶ D := restrictRelativeCone (outsideCellFirstVertexLink selected outside)
      (inducedCommaCone selected (boundaryFamilyFirstVertex 0 boundary)
        (outsideCellFirstVertex selected outside).val)
    ∃ hc : simplicialJoinInl K A ≫ c = constantShapeDiagramAtVertex qB z,
      SSet.yonedaEquiv
          (sectionProbeVertexInFiber q j bottom (firstVertex outside.1) (boundaryFirstVertexMap 0)) =
        (constantShapeVertexThinComparison qB z).app (op ⦋0⦌)
          ((simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩) :=
  boundaryCellFirstFiberVertex selected outside 0 p (𝟙 B) boundary boundary_base q bottom bottom_map

end

end HigherToposTheory.PointwiseKanExtension.Examples
