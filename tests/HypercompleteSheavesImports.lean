module

import HigherToposTheory.Chapter7.HypercompleteSheaves

/-!
A `module` import of `HigherToposTheory.Chapter7.HypercompleteSheaves` exposes the theorems on
hypercompleteness and is enough to use them.
-/

open HigherToposTheory LocalEquivalences SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsNConnective.isIso_homMk_sheavesOfSpace, ``isEquivalenceEdge_of_forall_isNConnective,
    ``HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top,
    ``HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace,
    ``isFinal_sheafValue_of_local_boundary_fillers, ``isNConnective_top_iff]

variable {X : Type u} [TopologicalSpace X] [∀ U : Opens X, NormalSpace U]
  [∀ U : Opens X, ParacompactSpace U]

-- Every sheaf of spaces is local for the infinitely connective morphisms.
example (hX : ∀ U : Opens X, ∃ n, HasCoveringDimLE U n)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsLocal (infinityConnectiveEdges (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}))
      F := by
  rw [← mem_hypercompletion_vertex_iff, hypercompletion_sheavesOfSpace_eq_top hX]
  trivial

-- The terminal case: an infinitely connective sheaf is equivalent to the final sheaf.
example (hX : ∀ U : Opens X, ∃ n, HasCoveringDimLE U n)
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F t)
    (hf : IsNConnective ⊤ f) :
    Nonempty (HomotopyCategory.mk F ≅ HomotopyCategory.mk t) :=
  have := hf.isIso_homMk_sheavesOfSpace hX
  ⟨CategoryTheory.asIso (homMk f)⟩
