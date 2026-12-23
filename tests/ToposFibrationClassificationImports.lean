module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsCartesianClassifiedByCatInfinity,
   ``IsCocartesianClassifiedByCatInfinity,
   ``RTopInAmbient,
   ``LTopInAmbient,
   ``isToposFibration_iff_cartesianClassifier_factorsThrough_rTop,
   ``isToposFibration_iff_cocartesianClassifier_factorsThrough_LTop,
   ``isToposFibrationInAmbient_iff_cartesianClassifier_factorsThrough_RTop,
   ``isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop,
   ``isToposFibration_iff_cartesianClassifier_factorsThrough_RTopInAmbient,
   ``isToposFibration_iff_cocartesianClassifier_factorsThrough_LTopInAmbient,
   ``isToposFibrationInAmbient_iff_isToposFibration,
   ``factorsThrough_rTop_iff_factorsThrough_RTopInAmbient,
   ``factorsThrough_LTop_iff_factorsThrough_LTopInAmbient,
   ``RTopInAmbient_eq_rTop,
   ``LTopInAmbient_eq_LTop]
