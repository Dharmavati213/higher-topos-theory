module

import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import HigherToposTheory.Chapter7.InjectivelyFibrantMapping

open HigherToposTheory

example : List Lean.Name := [
  ``OrdinaryLeftCone,
  ``OrdinaryLeftCone.apexIsInitial,
  ``coneExtendToLeftCone,
  ``strictKanConeNerve,
  ``strictKanConeNerve_base,
  ``isHomotopyLimit_kanQuillen_iff,
  ``isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit,
  ``kanComplex_obj_of_isInjectivelyFibrant,
  ``weakEquivalence_mappingPrecomp_of_isInjectivelyFibrant]
