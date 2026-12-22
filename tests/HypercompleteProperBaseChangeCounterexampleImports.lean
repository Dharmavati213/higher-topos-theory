module

import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample

/-! The narrow public import exposes the Hilbert-cube proper base change square, the positive
non-hypercomplete proper base change witness, the hypercomplete counterexample sheaf, the failure of
left adjointability on hypercomplete sheaves (HTT Counterexample 6.5.4.2), and non-hypercompleteness
of `Shv(Q)`. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

example : ¬ IsLeftAdjointableSquare (strictSquareIso hypercompleteProperBaseChange_square.{u}) :=
  not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage

example :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1}) ≠
      ⊤ :=
  hypercompletion_sheavesOfSpace_hilbertCube_ne_top

example : List Lean.Name :=
  [``isLeftAdjointableSquare_nonHypercomplete_properBaseChange,
    ``hasCoveringDimLE_unitCube,
    ``hypercompletion_sheavesOfSpace_unitCube_eq_top,
    ``isLeftExact_sheafInverseImage,
    ``isNConnective_sheafInverseImage,
    ``isNConnective_top_sheafInverseImage,
    ``mem_hypercompletion_sheafDirectImage,
    ``mem_hypercompletion_of_isLimitDiagram,
    ``hypercompleteProperBaseChange_square,
    ``counterexampleSheaf,
    ``mem_hypercompletion_counterexampleSheaf,
    ``isNConnective_top_sheafInverseImage_counterexampleSheaf,
    ``not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage,
    ``hypercompletion_sheavesOfSpace_hilbertCube_ne_top]
