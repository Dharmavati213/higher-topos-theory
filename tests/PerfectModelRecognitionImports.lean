module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``preservesWeakEquivalencesAfterPushout,
    ``IsPerfectMorphismClass.exists_arrow_solutionSet,
    ``IsPerfectMorphismClass.isStableUnderCobaseChangeAgainst_weakSaturation,
    ``exists_leftProper_combinatorialModelCategory_of_perfect]
