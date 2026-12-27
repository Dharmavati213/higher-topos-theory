module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``exists_unbandedGerbeOfSlice, ``exists_trivialGerbeProductSource,
    ``exists_pointedFibreIso_abelianEMObject]
