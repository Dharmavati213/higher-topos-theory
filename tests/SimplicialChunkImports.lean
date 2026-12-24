import HigherToposTheory

/-!
Ported from Book PR #1343 (box A).
-/

open HigherToposTheory.SimplicialArrowFactorization

example : List Lean.Name :=
  [``squareIsLimit, ``factorizationAtCardinal, ``chunkFactorizations,
    ``projectiveChunkFactorizations, ``ambient_isChunk, ``enrichedFactorizationResidual,
    ``productClause, ``coproductClause, ``productClause_middle_mem, ``coproductClause_middle_mem]
