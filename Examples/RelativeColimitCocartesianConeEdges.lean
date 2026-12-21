module

import HigherToposTheory.Chapter4.RelativeColimitCocartesianConeEdges
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# CoCartesian cone edges over the walking arrow

The cone on the walking arrow is the standard two-simplex. For the identity
fibration its two cone legs project to the two distinct edges from the original
vertices to vertex 2.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace RelativeColimitCocartesianConeEdgesExample

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev Triangle := (Δ[2] : SSet.{u})
private abbrev Cone := simplicialJoin Interval.{u} (Δ[0] : SSet.{u})
private abbrev q : Cone.{u} ⟶ Triangle.{u} := (simplicialJoinStdIso 1 0).hom

private theorem diagram :
    simplicialJoinInl Interval.{u} (Δ[0] : SSet.{u}) ≫ q = stdSimplex.δ (2 : Fin 3) := by
  rw [simplicialJoinStdIso_inl]
  decide

private theorem apex :
    simplicialJoinInr Interval.{u} (Δ[0] : SSet.{u}) ≫ q =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
  rw [simplicialJoinStdIso_inr]
  decide

/-- This cone has a nonconstant base arrow, its specified apex is vertex 2,
and both directions of the relative colimit criterion apply to it. -/
example :
    stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl _ _ ≫ q ≠
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl _ _ ≫ q ∧
    simplicialJoinInr _ _ ≫ q = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ∧
    IsRelativeColimitDiagram (𝟙 Triangle.{u}) q ∧
    ∀ e : Interval.{u} ⟶ Cone.{u}, IsCocartesianEdge (𝟙 Triangle.{u}) (e ≫ q) := by
  let : Triangle.{u}.Quasicategory := quasicategory_stdSimplex 2
  have hp : IsCocartesianFibration (𝟙 Triangle.{u}) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)
  have hedges (e : Interval.{u} ⟶ Triangle.{u}) : IsCocartesianEdge (𝟙 Triangle.{u}) e :=
    (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
        (MorphismProperty.rlp_of_isIso _ _) _)
  have criterion := isRelativeColimitDiagram_iff_forall_isCocartesianEdge_of_isWeaklyContractible
    hp (isWeaklyContractible_stdSimplex ⦋1⦌) q (fun e ↦ hedges _)
  have hcol := criterion.2 (fun e ↦ hedges (e ≫ q))
  refine ⟨?_, apex, hcol, criterion.1 hcol⟩
  rw [diagram]
  decide

end

end RelativeColimitCocartesianConeEdgesExample
