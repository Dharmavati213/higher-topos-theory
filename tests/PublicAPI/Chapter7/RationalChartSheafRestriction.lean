module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``openChartMap,
  ``openChartGeneric,
  ``openChartGeneric_specializes,
  ``openChartMap_generic,
  ``openChartRestriction,
  ``overconvergent_chartPullback_iff,
  ``overconvergent_chartRestriction_iff,
  ``chartWideReadback_iff,
  ``isWideNeighborhood_trace,
  ``wideNeighborhoodTrace,
  ``wideNeighborhoodTrace_final,
  ``restrictedWideNeighborhoodReadback,
  ``restrictedWideNeighborhoodReadbackEquiv]

open HigherToposTheory.CalibratedValuativeQuotient.CalibrationData in
example : List Lean.Name := [
  ``rationalWideningTraceReadback,
  ``rationalWideningTraceReadbackEquiv,
  ``rationalChartTraceReadback_iff]
