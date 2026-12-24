module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Finite-parameter refinement of hypercovers
example : List Lean.Name := [
  ``HypercoverFiniteRefinement.StrictLocalAcyclic.comp,
  ``HypercoverFiniteRefinement.StrictLocalAcyclic.of_isPullback,
  ``HypercoverFiniteRefinement.refinementObject,
  ``HypercoverFiniteRefinement.liftOfMap_spec,
  ``HypercoverFiniteRefinement.strictLocalAcyclic_refinementProj,
  ``HypercoverFiniteRefinement.IsSplitHypercover,
  ``HypercoverFiniteRefinement.HasSplitResolutions,
  ``HypercoverFiniteRefinement.refinement_local,
  ``HypercoverFiniteRefinement.exists_split_refinement]
