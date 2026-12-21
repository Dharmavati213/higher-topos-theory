module

import HigherToposTheory.Chapter1.HomotopyRightKanExtension

open HigherToposTheory

example : List Lean.Name := [
  ``IsHomotopyRightKanExtension,
  ``structuredArrow_proj_isCofiberedInSets,
  ``InjectiveFibrantReplacement.atStructuredArrow,
  ``InjectiveFibrantReplacement.ran_comparison_app,
  ``isHomotopyRightKanExtension_iff]
