module

import HigherToposTheory

/-! Public import checks for accessibility of localizations from small generators. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.isLocal_invertedArrows_iff_isIso_unit,
   ``HigherToposTheory.isLocal_invertedArrows_iff_mem_essImage,
   ``HigherToposTheory.isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated]
