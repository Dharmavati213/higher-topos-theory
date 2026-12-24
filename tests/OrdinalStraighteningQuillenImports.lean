module

import HigherToposTheory

open HigherToposTheory.OrdinalStraighteningQuillen

example : List Lean.Name :=
  [ ``exists_ordinalStraighteningQuillenEquivalence
  , ``ordinalDiagramEquivalence
  , ``ordinalDiagramEquivalence_inverse_value
  , ``projectiveOrdinalModelCategory
  , ``projectiveFibrant_iff
  , ``weakEquivalence_iff_mate
  , ``counit_component_firstFiber ]
