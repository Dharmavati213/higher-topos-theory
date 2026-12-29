module

import HigherToposTheory.Chapter5.UndercategoryFilteredColimits

/-!
Import regression test verifying that `HigherToposTheory.Chapter5.UndercategoryFilteredColimits`
exports its public declarations for HTT Lemma 5.4.5.14 with a narrow import.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.isKappaFiltered_simplicialJoin
  , ``HigherToposTheory.simplicialUndercategoryIteratedIso
  , ``HigherToposTheory.simplicialUndercategoryHomEquiv_comp_iteratedIso_hom
  , ``HigherToposTheory.simplicialUndercategoryIteratedIso_vertex
  , ``HigherToposTheory.isColimitDiagram_iff_isColimitDiagram_joinTranspose
  , ``HigherToposTheory.HasKappaFilteredColimits.exists_colimit_simplicialJoin
  , ``HigherToposTheory.HasKappaFilteredColimits.simplicialUndercategory ]
