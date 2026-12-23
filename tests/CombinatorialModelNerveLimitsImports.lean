module

import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter4.KanQuillenNerveLimits

open HigherToposTheory

example : List Lean.Name := [
  ``HomotopyColimitRecognition,
  ``isColimitDiagram_bifibrantSmallFullCocone_iff,
  ``OriginalModelSmallColimits.projectiveColimitNerveTest_of_recognition,
  ``OriginalModelSmallColimits.injectiveLimitNerveTest_of_recognition,
  ``exists_small_limit_and_colimitDiagrams_of_recognition,
  ``exists_small_colimitDiagram_catInfinity_of_recognition,
  ``exists_small_limitDiagram_catInfinity_of_recognition,
  ``largeCatInfinity_hasSmallLimits_of_recognition,
  ``kanQuillenBifibrantToKan,
  ``kanToKanQuillenBifibrant,
  ``kanQuillenBifibrantSimplicialNerveIso,
  ``kanQuillenBifibrantNerveIso,
  ``exists_small_colimitDiagram_kanQuillen,
  ``exists_small_limitDiagram_kanQuillen]
