module

import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne
import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts

/-!
The chain consisting of the empty stage and the full interval is a directed
cover. The actual nerve inclusion of this two-stage decomposition satisfies
the printed right-anodyne criterion.
-/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

namespace DiagramDecompositionRightAnodyneExamples

private abbrev Interval : SSet.{1} := Δ[1]
private abbrev I := ULift.{1} (Fin 2)

private def stages : I →o Interval.Subcomplex where
  toFun n := if n.down = 0 then ⊥ else ⊤
  monotone' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    change a ≤ b at hab
    fin_cases a <;> fin_cases b <;> simp_all

private theorem stages_cover : (⨆ i, stages i) = ⊤ := by
  have h : stages (⟨1⟩ : I) = ⊤ := by
    change (if (1 : Fin 2) = 0 then ⊥ else ⊤) = ⊤
    simp
  exact top_unique (h ▸ le_iSup (fun i : I ↦ stages i) (⟨1⟩ : I))

theorem twoStage_nerveInclusion_rightAnodyne :
    IsRightAnodyne (nerveInclusion (subcomplexDiagram stages)) := by
  have h := (simplexLiftConditions_subcomplexDiagram_iff stages).2
    (fun _ σ ↦ isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram stages stages_cover σ)
  exact isRightAnodyne_nerveInclusion _ h.1 h.2

end DiagramDecompositionRightAnodyneExamples
