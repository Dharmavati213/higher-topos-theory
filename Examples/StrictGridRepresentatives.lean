module

import HigherToposTheory.Chapter1.LabeledResolutionApproximation
import HigherToposTheory.Chapter1.SingularKanComplex
import Mathlib.Analysis.Complex.Circle

open CategoryTheory Opposite SSet Simplicial
open HigherToposTheory HigherToposTheory.RealizedGrid
open scoped unitInterval Topology Topology.Homotopy

namespace StrictGridRepresentativesExamples

private noncomputable abbrev circleSpace : TopCat.{0} := TopCat.of Circle
private noncomputable abbrev K : SSet.{0} := TopCat.toSSet.obj circleSpace

private noncomputable def baseVertex : K _⦋0⦌ :=
  (TopCat.toSSetObjEquiv circleSpace (op ⦋0⦌)).symm (ContinuousMap.const _ 1)

-- For a based loop in the realization of the singular Kan complex of the circle,
-- both of the actual endpoint faces of the chosen grid go to the base vertex.
example (q : GenLoop (Fin 1) |K| (realizedVertex baseVertex)) :
    K.KanComplex ∧
      ∃ (n : ℕ) (a : cubicalGrid.{0} n 1 ⟶ K) (r : GenLoop (Fin 1) |K| (realizedVertex baseVertex)),
        (∀ b : Bool, gridFace n 0 0 b ≫ a = SSet.const baseVertex) ∧
        (∀ z : |cubicalGrid.{0} n 1|, toTop.map a z = r (cubicalHomeomorph n 1 z)) ∧
        GenLoop.Homotopic q r := by
  obtain ⟨n, a, r, hb, ha, hr⟩ := exists_simplicialRepresentative_const_boundary baseVertex 1 q
  refine ⟨singularSet_kanComplex circleSpace, n, a, r, ?_, ha, hr⟩
  intro b
  have hface : Subcomplex.range (gridFace.{0} n 0 0 b) ≤ gridBoundary n 1 :=
    le_iSup_of_le 0 (le_iSup_of_le b le_rfl)
  have hfactor := Subcomplex.lift_ι (gridFace.{0} n 0 0 b) hface
  rw [← hfactor, Category.assoc, hb, SSet.comp_const]

-- The zero-dimensional representative has an initial boundary and still
-- represents the same based cube.
example (q : GenLoop (Fin 0) |K| (realizedVertex baseVertex)) :
    ∃ (n : ℕ) (a : cubicalGrid.{0} n 0 ⟶ K) (r : GenLoop (Fin 0) |K| (realizedVertex baseVertex)),
      Nonempty (Limits.IsInitial (gridBoundary n 0 : SSet.{0})) ∧
      (gridBoundary n 0).ι ≫ a = SSet.const baseVertex ∧
      (∀ z : |cubicalGrid.{0} n 0|, toTop.map a z = r (cubicalHomeomorph n 0 z)) ∧
      GenLoop.Homotopic q r := by
  obtain ⟨n, a, r, hb, ha, hr⟩ := exists_simplicialRepresentative_const_boundary baseVertex 0 q
  exact ⟨n, a, r, ⟨Subcomplex.isInitialBot⟩, hb, ha, hr⟩

end StrictGridRepresentativesExamples
