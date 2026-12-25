module

import HigherToposTheory

-- CartesianSectionColimitComparison (HTT 6.3.3.6 for a quasicategory base)
example : List Lean.Name :=
  [``HigherToposTheory.isPRelativeColimitDiagram_of_isCartesianSection,
    ``HigherToposTheory.cartesianSectionMappingComparison,
    ``HigherToposTheory.cartesianSectionMappingComparisonAt,
    ``HigherToposTheory.CartesianSectionComparison.theta_of_theta0,
    ``HigherToposTheory.CartesianSectionComparison.rightCone_hom_ext,
    ``HigherToposTheory.CartesianSectionComparison.gammaIso,
    ``HigherToposTheory.CartesianSectionComparison.resΓ_gammaIso,
    ``HigherToposTheory.CartesianSectionComparison.fIso,
    ``HigherToposTheory.CartesianSectionComparison.resF_fIso,
    ``HigherToposTheory.CartesianSectionComparison.fatRestrict_comparison,
    ``HigherToposTheory.CartesianSectionComparison.fatRestrict_iff]
