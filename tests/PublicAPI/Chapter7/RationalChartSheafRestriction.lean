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
  ``chartWideReadback_iff]
