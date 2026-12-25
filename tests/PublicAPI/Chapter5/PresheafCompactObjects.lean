module

import HigherToposTheory

-- PresheafCompactObjects (HTT Propositions 5.3.4.17 and 5.3.4.18)
example : List Lean.Name := [
  ``HigherToposTheory.presheafKappaCompactObjects,
  ``HigherToposTheory.hasSmallKappaFilteredColimits_printedPresheaves_of_regular,
  ``HigherToposTheory.isKappaCompactObject_printedYonedaVertex,
  ``HigherToposTheory.printedYonedaToKappaCompact,
  ``HigherToposTheory.printedYonedaToKappaCompact_ι,
  ``HigherToposTheory.printedYonedaToKappaCompact_isFullyFaithful,
  ``HigherToposTheory.isKappaCompactObject_printedPresheaves_iff,
  ``HigherToposTheory.isKappaCompactObject_printedPresheaves_iff_lifted,
  ``HigherToposTheory.isKappaClosed_of_exists_leftAdjoint_printedYonedaToKappaCompact,
  ``HigherToposTheory.exists_leftAdjoint_printedYonedaToKappaCompact_of_isKappaClosed,
  ``HigherToposTheory.isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact]
