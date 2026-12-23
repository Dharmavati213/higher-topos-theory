module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``corepresentableLeftFibration_tfae_of_categoricalEquivalence,
  ``coherentCovariantSpacesLabel_vertex,
  ``leftFibrationClassifierCorepresentingMap,
  ``isIso_leftFibrationClassifierFiberComparison,
  ``leftFibrationClassifierValuePoint_comp_fiberComparison,
  ``isInfinityColimit_iff_isHInitial_simplicialUndercategory,
  ``isCorepresentableLeftFibration_simplicialUndercategoryProjection_iff]
