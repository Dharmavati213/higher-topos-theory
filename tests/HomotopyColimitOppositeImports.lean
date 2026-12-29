module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsHomotopyColimit, ``ProjectiveCofibrantReplacement,
    ``exists_projectiveCofibrantReplacement, ``projectiveCofibrantReplacementEquivOpposite,
    ``ProjectiveCofibrantReplacement.comparison_op,
    ``ProjectiveCofibrantReplacement.comparison_eq_colimMap_desc,
    ``isHomotopyColimit_iff_isHomotopyLimit_op]
