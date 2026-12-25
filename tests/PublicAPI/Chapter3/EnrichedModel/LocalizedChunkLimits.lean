module

import HigherToposTheory

-- HTT Corollary A.3.6.18 assuming Proposition A.3.6.16, with steps (1) and (2) of its proof
example : List Lean.Name :=
  [``HigherToposTheory.exists_isHomotopyLimit_topCone_stable,
    ``HigherToposTheory.isHomotopyColimit_iff_of_weakEquivalence,
    ``HigherToposTheory.isHomotopyColimit_topCocone_iff,
    ``HigherToposTheory.exists_cofibrantReplacement_indexDiagram,
    ``HigherToposTheory.IndexChunk,
    ``HigherToposTheory.LocalizedChunkLimitStatement,
    ``HigherToposTheory.localizedChunkLimits_of_localizedChunkLimitStatement]
