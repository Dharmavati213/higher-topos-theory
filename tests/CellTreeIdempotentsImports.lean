module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``HomotopicalAlgebra.RelativeCellComplex.preCellIsColimit,
    ``HomotopicalAlgebra.RelativeCellComplex.postCellIsColimit,
    ``CellTree.IsKappaGood.exists_idempotent_pair_descent,
    ``CellTree.amalgamateLowerUnion_inclusion,
    ``CellTree.IdempotentStage.extends_union,
    ``CellTree.IdempotentStage.exhaustion,
    ``CellTree.IdempotentStage.Exhaustion.prefixComparison,
    ``CellTree.IdempotentStage.Exhaustion.Splitting.splitTotalLeg,
    ``CellTree.IdempotentStage.Exhaustion.Splitting.splitTotalDesc,
    ``CellTree.IdempotentStage.Exhaustion.Splitting.splitComparisonRetract,
    ``SplitIdempotentColimits.isColimit_splitCocone,
    ``CompactPushoutSequence, ``exists_compactPushoutSequence_of_ordinaryPresentable]
