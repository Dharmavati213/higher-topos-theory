module

import HigherToposTheory

open HigherToposTheory

-- HTT Lemma 6.1.6.6 discharged in HTT Proposition 6.1.6.7 and Theorem 6.1.6.8
example : List Lean.Name :=
  [``relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible,
    ``isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed_of_locality,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_locality,
    ``exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_locality,
    ``IsInfinityTopos.exists_sharpRelativelyCompactClassifiers_of_locality,
    ``isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_locality]
