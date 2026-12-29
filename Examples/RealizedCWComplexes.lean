module

import HigherToposTheory.Chapter1.RealizedCWComplexes

/-! The realized triangle has a finite CW decomposition and a cell
corresponding to its nondegenerate top simplex. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory Opposite SSet
open scoped Simplicial

namespace RealizedCWExamples

private abbrev triangle : SSet.{0} := Δ[2]

private def topSimplex : triangle.N :=
  SSet.N.mk (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) (stdSimplex.objEquiv_symm_id_mem_nonDegenerate 2)

example : Finite (realizationCW triangle).Cells :=
  finite_realizationCWCells triangle

example : ∃ s : (realizationCW triangle).Cells, s.j = 2 := by
  let e := realizationCWCellsEquiv triangle
  refine ⟨e.symm topSimplex, (realizationCWCellsEquiv_dim triangle _).symm.trans ?_⟩
  exact congrArg (fun s : triangle.N ↦ s.dim) (e.apply_symm_apply topSimplex)

noncomputable example :
    Arrow.mk (toTop.map (SSet.boundary.{0} 0).ι) ≅ Arrow.mk (TopCat.diskBoundaryInclusion 0) :=
  RealizedSimplex.boundaryArrowIso 0

end RealizedCWExamples
