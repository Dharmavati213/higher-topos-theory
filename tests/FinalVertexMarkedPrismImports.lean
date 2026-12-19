module

import HigherToposTheory

open CategoryTheory HigherToposTheory
open scoped Simplicial

example : List Lean.Name :=
  [``MarkedSSet.finalVertexMarkedPrismInclusion,
    ``MarkedSSet.markedAnodyne_finalVertexMarkedPrismInclusion]

example (n : ℕ) :
    MarkedSSet.finalEdge n ≫ prismSimplex (Fin.last n) ∈
      (MarkedSSet.finalVertexMarkedPrism.{0} n).marked := by
  rw [MarkedSSet.finalEdge_comp_prismSimplex_last]
  exact Or.inl rfl
