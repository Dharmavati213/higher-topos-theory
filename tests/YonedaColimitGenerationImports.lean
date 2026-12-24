module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsStableUnderSmallColimits, ``IsStableUnderSmallColimits.mem_apex,
   ``IsStableUnderSmallColimits.mem_of_iso, ``GeneratesUnderSmallColimits,
   ``MapGeneratesUnderSmallColimits, ``exists_printedYonedaDensityCone_factorization,
   ``printedYonedaEmbedding_generatesUnderSmallColimits, ``PresheafAmbient.yoneda_generatesUnderSmallColimits]
