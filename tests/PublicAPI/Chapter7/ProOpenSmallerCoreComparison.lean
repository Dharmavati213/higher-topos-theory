module

import HigherToposTheory

open HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

example : List Lean.Name :=
  [``nestedInclusion, ``nestedFilter, ``core_nestedFilter, ``nestedCoreHomeomorph,
   ``inclusion_comp_nestedCoreHomeomorph, ``traceNbhds, ``isCofinal_traceNbhds]
