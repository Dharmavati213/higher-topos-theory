module

import HigherToposTheory.Chapter5.RightExactColimits

open HigherToposTheory

example : List Lean.Name := [``IsKappaRightExact.simplicialUndercategoryPostcomp,
  ``IsKappaRightExact.isInfinityColimit_postcomp, ``IsKappaRightExact.isColimitDiagram_postcomp,
  ``isKappaRightExact_of_preservesKappaSmallColimits]
