module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``hypercoverRealizationArrows,
  ``IsInfinityTopos.hypercoverRealizationArrows_eq,
  ``IsInfinityTopos.hypercomplete_iff_effectiveHypercoverings,
  ``IsInfinityTopos.mem_hypercompletion_iff_isLocal_hypercoverRealizationArrows,
  ``IsInfinityTopos.isLocalizationAt_hypercoverRealizationArrows]
