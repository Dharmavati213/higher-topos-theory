import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample

/-!
# Examples and Contrast Witnesses for HTT Counterexample 6.5.4.2

1. **Positive controls**:
   - On ordinary (non-hypercomplete) sheaves of spaces `Shv(-)`, the proper base change square for
     `Q × [0, 1] ⟶ [0, 1]` along `{0} ↪ [0, 1]` is left adjointable
     (`isLeftAdjointableSquare_nonHypercomplete_properBaseChange`).
   - Every finite-dimensional cube `[0, 1]^m` has finite covering dimension and a hypercomplete
     ∞-topos of sheaves (`hasCoveringDimLE_unitCube`, `hypercompletion_sheavesOfSpace_unitCube_eq_top`),
     as do `[0, 1]` and `*`.
   - Closed pushforwards and small limits preserve hypercomplete sheaves
     (`mem_hypercompletion_sheafDirectImage`, `mem_hypercompletion_of_isLimitDiagram`).
2. **Main counterexample (HTT Counterexample 6.5.4.2)**:
   - The countable product `counterexampleSheaf` of closed pushforwards of the stage sheaves on
     `[0, 1]^{n + 1} × {1 / (n + 1)}` is hypercomplete on `Q × [0, 1]`
     (`mem_hypercompletion_counterexampleSheaf`).
   - Its pullback along `Q ↪ Q × [0, 1]` is `∞`-connective
     (`isNConnective_top_sheafInverseImage_counterexampleSheaf`).
   - The proper base change square on hypercomplete sheaves `Shv(-)^` is **not** left adjointable
     (`not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage`).
   - Consequently, space-valued sheaves `Shv(Q)` over the Hilbert cube `Q = [0, 1]^ℕ` do **not**
     form a hypercomplete ∞-topos (`hypercompletion_sheavesOfSpace_hilbertCube_ne_top`).
-/

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.HypercompleteProperBaseChangeExamples

/-! ### 1. Positive controls -/

example : IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
    (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
    (i := uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u})
    (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
    (i' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
    spaces.{u} fun w ↦ congrArg ULift.up (properBaseChange_comm w.down))) :=
  isLeftAdjointableSquare_nonHypercomplete_properBaseChange

example (m : ℕ) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} (UnitCubeU.{u} m)) spaces.{u} : SSet.{u + 1}) =
      ⊤ :=
  hypercompletion_sheavesOfSpace_unitCube_eq_top m

example :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}) =
      ⊤ ∧
    hypercompletion (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1}) =
      ⊤ :=
  ⟨hypercompletion_sheavesOfSpace_interval_eq_top, hypercompletion_sheavesOfSpace_point_eq_top⟩

/-! ### 2. Main counterexample and corollary (HTT 6.5.4.2) -/

example :
    counterexampleSheaf.{u} ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) :=
  mem_hypercompletion_counterexampleSheaf

example
    {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (f : Edge counterexampleSheaf.{u} t) :
    IsNConnective ⊤ (f.map (sheafInverseImage (C := spaces.{u})
      FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) from
        isClosedEmbedding_properBaseChangeFiberIncl.uliftMap.injective))) :=
  isNConnective_top_sheafInverseImage_counterexampleSheaf ht f

example : ¬ IsLeftAdjointableSquare (strictSquareIso hypercompleteProperBaseChange_square.{u}) :=
  not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage

example :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}) ≠
      ⊤ :=
  hypercompletion_sheavesOfSpace_hilbertCube_ne_top

end HigherToposTheory.HypercompleteProperBaseChangeExamples
