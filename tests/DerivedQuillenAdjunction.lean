module

import HigherToposTheory

/-! The Book root exposes the actual restricted collage, comparisons and transitions. -/

open HigherToposTheory

example : List Lean.Name := [
  ``SimplicialModelHomAxiom.ofTensorCotensor,
  ``DerivedQuillenAdjunction.collageInclusion,
  ``DerivedQuillenAdjunction.correspondence_sourceInclusion,
  ``DerivedQuillenAdjunction.correspondence_targetInclusion,
  ``DerivedQuillenAdjunction.leftPoint_precompose,
  ``DerivedQuillenAdjunction.rightPoint_postcompose,
  ``DerivedQuillenAdjunction.leftPoint_trivialKanFibration,
  ``DerivedQuillenAdjunction.rightPoint_trivialKanFibration,
  ``DerivedQuillenAdjunction.adjunction,
  ``DerivedQuillenAdjunction.exists_derivedTransitionCylinders,
  ``DerivedQuillenAdjunction.exists_derivedTransitions,
  ``DerivedQuillenAdjunction.exists_leftReplacementMap,
  ``DerivedQuillenAdjunction.exists_rightReplacementMap]
