module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.5.3.5
example : List Lean.Name := [
  ``exists_colimitDiagram_pi,
  ``exists_colimitDiagram_pi_of_smallIndex,
  ``admitsSmallColimits_pi,
  ``isPresentableQuasicategory_pi_of_small,
  ``isPresentableQuasicategory_pi,
  ``IsIndAccessible.pi_admitsSmallColimits]
