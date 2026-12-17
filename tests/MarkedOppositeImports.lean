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

example {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) (f : X ⟶ Y) :
    unopEdge (e ≫ SSet.opFunctor.map f) = unopEdge e ≫ f :=
  unopEdge_comp e f

example {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op.op) :
    unopEdge (unopEdge e) = e ≫ SSet.opFunctorCompOpFunctorIso.hom.app X :=
  unopEdge_unopEdge e

example (X : MarkedSSet.{u}) : X.op.op ≅ X := opOpIso X

example : MarkedSSet.{u} ≌ MarkedSSet.{u} := oppositeEquivalence

example : oppositeEquivalence.{u}.inverse = oppositeFunctor := rfl

end

end MarkedOppositeImportTests
