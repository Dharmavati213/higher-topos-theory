module

import HigherToposTheory.Chapter1.CoherentRealizationOpposite

-- The concrete path and degeneracy witnesses are in Examples/CoherentRealizationOpposite.lean.
example : List Lean.Name :=
  [``HigherToposTheory.NativeCoherentOpposite.stdOpOrdinal,
   ``HigherToposTheory.NativeCoherentOpposite.coherentRealizationOpIso]
