import HigherToposTheory.Chapter3.MarkedOpposite

/-!
Narrow-import regressions for HTT Remark 3.1.1.2. Run with
`lake env lean -DwarningAsError=true tests/MarkedOppositeImports.lean` after building the Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedOppositeImportTests

noncomputable section

/-! The opposite of a marked simplicial set. -/

example (X : MarkedSSet.{u}) : X.op.obj = X.obj.op := rfl

example (X : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ X.obj.op) :
    e ∈ X.op.marked ↔ unopEdge e ∈ X.marked :=
  Iff.rfl

example {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) (f : X ⟶ Y) :
    unopEdge (e ≫ SSet.opFunctor.map f) = unopEdge e ≫ f :=
  unopEdge_comp e f

example {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op.op) :
    unopEdge (unopEdge e) = e ≫ SSet.opFunctorCompOpFunctorIso.hom.app X :=
  unopEdge_unopEdge e

example (X : MarkedSSet.{u}) : X.op.op ≅ X := opOpIso X

example : MarkedSSet.{u} ≌ MarkedSSet.{u} := oppositeEquivalence

example : oppositeEquivalence.{u}.inverse = oppositeFunctor := rfl

/-! Remark 3.1.1.2. -/

example : CartesianConditions vertexZeroToSharp.{u} := cartesianConditions_vertexZeroToSharp

example : ¬ markedAnodyne.{u} (oppositeFunctor.map (lastHornInclusion 0)) :=
  not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero

example : ∃ (A B : MarkedSSet.{u}) (f : A ⟶ B),
    markedAnodyne f ∧ ¬ markedAnodyne (oppositeFunctor.map f) :=
  ⟨_, _, lastHornInclusion 0, markedAnodyne_lastHornInclusion 0,
    not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero⟩

end

end MarkedOppositeImportTests
