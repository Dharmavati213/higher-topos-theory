module

import HigherToposTheory

/-! The root import identifies the strict source lift and computes the criterion's comparison
using postcomposition in the actual H-enriched homotopy category. -/

open CategoryTheory MonoidalCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap realizedHomMap_id)
open scoped Simplicial

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory

private abbrev interval : SSet := Δ[1]
private abbrev projection : interval ⟶ interval := 𝟙 interval
private theorem projection_comp : projection ≫ projection = 𝟙 interval := Category.id_comp _
private noncomputable abbrev source : (correspondenceSourceFiber projection) _⦋0⦌ :=
  correspondenceSourceVertex projection projection projection_comp

private theorem source_inclusion :
    (correspondenceSourceInclusion projection).app (Opposite.op ⦋0⦌) source =
      stdSimplex.obj₀Equiv.symm 0 :=
  correspondenceSourceVertex_inclusion projection projection projection_comp

example :
    IsIso ((L).map (realizedHomMap coherentRealization coherentRealizationObjectsIso
        (correspondenceSourceInclusion projection) (x := source) (y := source) rfl source_inclusion) ≫
      eHomWhiskerLeft H
        (ForgetEnrichment.of H (C := SimplicialMap.homotopyEnrichment interval)
          (SimplicialMap.homotopyEnrichmentVertex interval
            ((correspondenceSourceInclusion projection).app (Opposite.op ⦋0⦌) source)))
        (ForgetEnrichment.homOf H (C := SimplicialMap.homotopyEnrichment interval)
          (SimplicialMap.homotopyEnrichmentEdge projection))) := by
  let : InnerFibration projection := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  rw [← cartesianCorrespondencePostcompose_eq projection projection projection_comp source]
  exact (isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose projection projection
    projection_comp).1 (isCartesianEdge_of_isIso projection projection) source

example (point : 𝟙_ H ⟶
    (SimplicialMap.homotopyEnrichmentVertex interval (stdSimplex.obj₀Equiv.symm 0) ⟶[H]
      SimplicialMap.homotopyEnrichmentVertex interval (stdSimplex.obj₀Equiv.symm 1))) :
    SimplicialMap.homotopyEnrichmentEdge projection = point := by
  rw [SimplicialMap.homotopyEnrichmentEdge_eq projection point,
    realizedHomMap_id coherentRealization coherentRealizationObjectsIso rfl,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id point
