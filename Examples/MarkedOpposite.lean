import HigherToposTheory.Chapter3.MarkedOpposite

/-! HTT Remark 3.1.1.2.

The opposite of `(Δ¹)♯` marks the reversed edge of `Δ¹`, while the opposite of `(Δ¹)♭` does not.
The marked anodyne generator `{1}♭ ⟶ (Δ¹)♯` has an opposite that is not marked anodyne, and the
witness `(Δ⁰)♭ ⟶ (Δ¹)♯` lifts against every marked anodyne map. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedOppositeTests

noncomputable section

/-! ### The opposite of a marked simplicial set -/

example (X : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ X.obj.op) :
    e ∈ X.op.marked ↔ unopEdge e ∈ X.marked :=
  mem_op_marked_iff X e

example (X : MarkedSSet.{u}) : oppositeFunctor.obj X = X.op := rfl

example {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    (oppositeFunctor.map f).hom = SSet.opFunctor.map f.hom :=
  oppositeFunctor_map_hom f

-- The opposite is an involution, through the identification of the underlying simplicial sets.
example (X : MarkedSSet.{u}) :
    (opOpIso X).hom.hom = SSet.opFunctorCompOpFunctorIso.hom.app X.obj :=
  rfl

example : oppositeFunctor.{u} ⋙ oppositeFunctor ≅ 𝟭 MarkedSSet.{u} := oppositeFunctorCompIso

example : oppositeEquivalence.{u}.functor = oppositeFunctor := rfl

example {A B X Y : MarkedSSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (oppositeFunctor.map i) p ↔ HasLiftingProperty i (oppositeFunctor.map p) :=
  hasLiftingProperty_oppositeFunctor_map_iff i p

-- The reversed edge of `Δ¹`, as an edge of the opposite of `Δ¹`.
private abbrev reversedEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op :=
  (SSet.stdSimplex.opIso ⦋1⦌).inv

private theorem unopEdge_reversedEdge : unopEdge reversedEdge.{u} = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_unopEdge]
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

-- The opposite of `(Δ¹)♯` marks the reversed edge.
example : reversedEdge.{u} ∈ (sharp.obj (Δ[1] : SSet.{u})).op.marked := trivial

-- The opposite of `(Δ¹)♭` does not mark it: its underlying edge is not degenerate.
example : reversedEdge.{u} ∉ (flat.obj (Δ[1] : SSet.{u})).op.marked := by
  rintro ⟨x, hx⟩
  rw [unopEdge_reversedEdge] at hx
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hx
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) hx
  have h₀₁ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 0 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 1 := rfl
  have : (0 : Fin 2) = 1 := h₀.symm.trans (h₀₁.trans h₁)
  exact absurd this (by decide)

/-! ### Remark 3.1.1.2 -/

-- The generator of Definition 3.1.1.1 (2) for `n = 1` is marked anodyne.
example : markedAnodyne.{u} (lastHornInclusion 0) := markedAnodyne_lastHornInclusion 0

-- Its opposite is not.
example : ¬ markedAnodyne.{u} (oppositeFunctor.map (lastHornInclusion 0)) :=
  not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero

example :
    ∃ (A B : MarkedSSet.{u}) (f : A ⟶ B),
      markedAnodyne f ∧ ¬ markedAnodyne (oppositeFunctor.map f) :=
  exists_markedAnodyne_not_markedAnodyne_oppositeFunctor_map

-- The witness is the vertex `0` of `Δ¹`, which lifts against every marked anodyne map.
example : vertexZeroToSharp.{u}.hom = SSet.stdSimplex.δ 1 := rfl

example : markedAnodyne.rlp vertexZeroToSharp.{u} :=
  cartesianConditions_vertexZeroToSharp.rlp_markedAnodyne

-- It does not lift against the opposite generator.
example : ¬ HasLiftingProperty (oppositeFunctor.map (lastHornInclusion 0)) vertexZeroToSharp.{u} :=
  not_hasLiftingProperty_oppositeFunctor_map_lastHornInclusion_zero

end

end MarkedOppositeTests

/-! `MarkedSSet.op` is protected, so a bare `op` inside the namespace is still `Opposite.op`. -/

namespace HigherToposTheory.MarkedSSet

open Opposite

example (X : SSet.{u}) : X.obj (op ⦋1⦌) = X _⦋1⦌ := rfl

end HigherToposTheory.MarkedSSet

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet

namespace MarkedOppositeImportTests

noncomputable section

/-! Remark 3.1.1.2. -/

example : CartesianConditions vertexZeroToSharp.{u} := cartesianConditions_vertexZeroToSharp

example : ∃ (A B : MarkedSSet.{u}) (f : A ⟶ B),
    markedAnodyne f ∧ ¬ markedAnodyne (oppositeFunctor.map f) :=
  ⟨_, _, lastHornInclusion 0, markedAnodyne_lastHornInclusion 0,
    not_markedAnodyne_oppositeFunctor_map_lastHornInclusion_zero⟩

end

end MarkedOppositeImportTests
