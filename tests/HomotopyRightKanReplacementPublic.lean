module

import HigherToposTheory

open HigherToposTheory.HomotopyRightKanReplacement

example : List Lean.Name :=
  [``exists_injectiveFibrantReplacement_ran_identity, ``no_weak_ran_comparison_endpointCospan,
    ``endpointCospanReplacement_collapses]
