module

import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact

namespace HigherToposTheory.Tests.SequentialDirectLimitParacompactImports

example : List Lean.Name :=
  [ ``HigherToposTheory.IsFσ
  , ``HigherToposTheory.isFσ_iff_isGδ_compl
  , ``HigherToposTheory.mem_paracompactOpenBasis_iff_isOpen_and_isFσ
  , ``HigherToposTheory.exists_unitInterval_pos_of_isOpen_pseudoMetric
  , ``HigherToposTheory.isOpen_mem_paracompactOpenBasis_of_pseudoMetric
  , ``HigherToposTheory.isOpen_mem_paracompactOpenBasis_of_metrizable
  , ``HigherToposTheory.IsSequentialDirectLimit
  , ``HigherToposTheory.IsSequentialDirectLimit.isClosed_iff
  , ``HigherToposTheory.IsSequentialDirectLimit.continuous_iff
  , ``HigherToposTheory.isSequentialDirectLimit_iff_nonempty_isColimit
  , ``HigherToposTheory.IsSequentialDirectLimit.isClosed_of_isClosed_succ
  , ``HigherToposTheory.IsSequentialDirectLimit.prod_locallyCompact
  , ``HigherToposTheory.IsSequentialDirectLimit.prod_stdSimplex
  , ``HigherToposTheory.HasSigmaLocallyFiniteRefinements
  , ``HigherToposTheory.paracompactSpace_of_sigmaLocallyFinite
  , ``HigherToposTheory.normalSpace_of_isSequentialDirectLimit_closed
  , ``HigherToposTheory.t1Space_of_isSequentialDirectLimit
  , ``HigherToposTheory.t2Space_of_isSequentialDirectLimit_closed
  , ``HigherToposTheory.HasSequentialRetractions
  , ``HigherToposTheory.hasSigmaLocallyFiniteRefinements_of_sequential_retract_filtration
  , ``HigherToposTheory.paracompactSpace_of_sequential_retract_filtration
  , ``HigherToposTheory.paracompactSpace_and_t2Space_of_sequential_retract_filtration
  ]

end HigherToposTheory.Tests.SequentialDirectLimitParacompactImports
