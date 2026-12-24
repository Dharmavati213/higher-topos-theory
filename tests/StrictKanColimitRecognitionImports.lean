module

import HigherToposTheory.Chapter4.StrictKanColimitRecognition

open HigherToposTheory

example : List Lean.Name := [
  ``contravariantHom_map_eq_pre,
  ``weakEquivalence_contravariantHom_map,
  ``isHomotopyLimit_contravariantHom_precompose_iff,
  ``isHomotopyLimit_contravariantHom_of_isHomotopyColimit,
  ``isHomotopyColimit_of_forall_contravariantHom,
  ``isHomotopyColimit_iff_forall_contravariantHom,
  ``isLimitDiagram_of_isLimitDiagram_comp_fullSubcategory_ι,
  ``isColimitDiagram_of_isColimitDiagram_comp_fullSubcategory_ι,
  ``kanQuillen_bifibrant_of_kanComplex,
  ``bifibrantCoconeNerve_comp_kanQuillenBifibrantNerveIso,
  ``isColimitDiagram_strictKanCoconeNerve_iff_forall_contravariantHom,
  ``isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition]
