module

import HigherToposTheory

/-! Public import checks for compact objects of accessible quasicategories. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory,
   ``HigherToposTheory.exists_forall_isKappaCompactObject_of_small]
