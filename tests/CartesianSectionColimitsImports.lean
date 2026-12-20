module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``cartesianSectionFatUndercategoryIso,
    ``cartesianSectionFatUndercategoryIso_family,
    ``cartesianSectionFatUndercategoryIso_apex,
    ``cartesianSectionUndercategoryComparison_family,
    ``IsCartesianFibration.exists_colimitDiagram_sectionSpace,
    ``IsCartesianFibration.isColimitDiagram_sectionSpace_iff]
