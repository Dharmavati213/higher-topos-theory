import HigherToposTheory.Chapter3.MarkedOpposite

/-!
Import checks for HTT Remark 3.1.1.2.
See `Examples/MarkedOpposite.lean` for witnesses.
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

example (X : MarkedSSet.{u}) : X.op.op ≅ X := opOpIso X

example : MarkedSSet.{u} ≌ MarkedSSet.{u} := oppositeEquivalence

example : oppositeEquivalence.{u}.inverse = oppositeFunctor := rfl

end

end MarkedOppositeImportTests

example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.unopEdge_comp,
  ``HigherToposTheory.MarkedSSet.unopEdge_unopEdge]
