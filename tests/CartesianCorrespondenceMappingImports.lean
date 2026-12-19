module

import HigherToposTheory

/-! The root import supplies the enriched criterion at the strict-fiber lift of the
initial endpoint of the interval. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

private abbrev interval : SSet := Δ[1]
private abbrev projection : interval ⟶ interval := 𝟙 interval

example :
    IsIso (cartesianCorrespondencePostcompose projection projection (Category.id_comp _)
      (correspondenceSourceVertex projection projection (Category.id_comp _))) := by
  let : InnerFibration projection := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact (isPCartesianEdge_iff_isIso_cartesianCorrespondencePostcompose projection projection
    (Category.id_comp _)).1 (isCartesianEdge_of_isIso projection projection) _
