module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.4.1.2, (5) ⇒ (3), (5) ⇒ (4), (5) ⇒ (2), and the union cocone
example : List Lean.Name := [
  ``isEssentiallyKappaSmall_of_isKappaCompactObject,
  ``hasKappaSmallPresentation_of_isKappaCompactObject,
  ``isKappaSmall_minimalModel_of_isKappaCompactObject,
  ``CompactEssentiallySmall.hasLiftingProperty_of_filtered_colimit,
  ``CompactEssentiallySmall.rlp_cofibrationGenerators_colimMap,
  ``CompactEssentiallySmall.exists_homotopyRetract_of_isKappaCompactObject,
  ``CompactEssentiallySmall.Stage,
  ``CompactEssentiallySmall.naturalUnionDiagram,
  ``CompactEssentiallySmall.naturalUnionCocone,
  ``CompactEssentiallySmall.exists_stage_upperBound,
  ``CompactEssentiallySmall.isFiltered_stage,
  ``CompactEssentiallySmall.isColimit_naturalUnionCocone,
  ``CompactEssentiallySmall.exists_unionColimitCone]
