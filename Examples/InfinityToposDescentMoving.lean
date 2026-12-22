module

import HigherToposTheory.Chapter6.InfinityToposDescent
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.OriginalArrowPushoutMoving

/-!
HTT Proposition 6.1.3.10 in the ∞-topos `spaces`. The supplied pushout square in `Fun(Δ¹, spaces)`
collapses the walking isomorphism to a point along its horizontal legs, and its vertical legs are
identities. Its incoming legs are Cartesian transformations, so its outgoing legs are as well.
-/

open CategoryTheory SSet HigherToposTheory OriginalArrowSquare
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (isInfinityTopos_of_iso)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

noncomputable section

private local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

private theorem spacesTopos : IsInfinityTopos.{0, 1} spaces.{0} :=
  isInfinityTopos_of_iso presheaves.pointIso

example :
    IsPushoutSquare s ∧ IsCartesianTransformation (arrowSquareHorizontal 1 ≫ s) ∧
      IsCartesianTransformation (arrowSquareVertical 1 ≫ s) ∧ ¬ Mono (H.map squareNorth).left ∧
      HasSmallUniversalColimits.{1, 0} spaces.{0} := by
  have hp : IsCartesianFibration (arrowEndpoint spaces.{0} 1) :=
    (spacesTopos.hasSmallUniversalColimits (Δ[0] : SSet.{1})).1
  have hN' : Cartesian (horizontal 0 ≫ s) := moving_cartesian false 0
  have hW' : Cartesian (vertical 0 ≫ s) := moving_cartesian true 0
  have hN : IsCartesianTransformation (arrowSquareHorizontal 0 ≫ s) := by
    rw [isCartesianTransformation_edge_iff hp, arrowSquareHorizontal_eq]
    exact hN'
  have hW : IsCartesianTransformation (arrowSquareVertical 0 ≫ s) := by
    rw [isCartesianTransformation_edge_iff hp, arrowSquareVertical_eq]
    exact hW'
  obtain ⟨hS, hE⟩ :=
    spacesTopos.isCartesianTransformation_of_pushoutSquare s moving_isPushout hN hW
  exact ⟨moving_isPushout, hS, hE, north_not_mono, spacesTopos.hasSmallUniversalColimits⟩
