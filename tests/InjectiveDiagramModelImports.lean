module

import HigherToposTheory

/-! The injective assembly and the lifting comparisons are available from the Book root. -/

open HigherToposTheory

example : List Lean.Name := [
  ``CellTree.exists_goodCellTree,
  ``CellTree.GoodPresentation.exists_smallSlice_containing,
  ``projectiveDiagramModelCategory_classes,
  ``projectiveDiagramModelCategory_generators,
  ``injectiveTrivialCofibrations_eq,
  ``injectiveCofibrations_rlp_le_objectwiseTrivialFibrations,
  ``injectiveFibrations_le_projectiveFibrations,
  ``injectiveCofibrations_rlp_eq,
  ``injectiveCofibrations_isWeakFactorizationSystem,
  ``injectiveTrivialCofibrations_isWeakFactorizationSystem,
  ``injectiveDiagramModelCategoryOfGenerators,
  ``injectiveDiagramModelCategoryOfGenerators_classes,
  ``injectiveDiagramModelCategoryOfGenerators_generators,
  ``injectiveDiagramModelCategoryOfGenerators_liftingTests]
