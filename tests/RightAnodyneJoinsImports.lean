module

import HigherToposTheory.Chapter4.RightAnodyneJoins

/-!
Import checks for HTT Lemmas 4.2.3.5 and 4.2.3.6 with an anodyne hypothesis (hub
issue #2052).
See `Examples/RightAnodyneJoins.lean` for witnesses.
-/

example : List Lean.Name := [
  ``HigherToposTheory.fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration,
  ``HigherToposTheory.isRightAnodyne_of_isPushout_join_anodyne,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_point,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_anodyne_vertex,
  ``HigherToposTheory.isWeaklyContractible_of_anodyne_vertex]
