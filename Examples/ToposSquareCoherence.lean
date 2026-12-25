module

import HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
# Examples for the Vertical Prism Coherence in `rTop`

1. **Coherence of every prism.** For a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`, the comparison
   isomorphism of the outer square is the vertical pasting of those of the upper and lower squares
   (`IsCoherentToposPrism P`), with no hypothesis on `P`.
2. **Vertical pasting of left adjointable squares.** In any prism in `rTop.{u}`, left
   adjointability of the upper and lower squares gives left adjointability of the outer square,
   without assuming the prism coherence.
3. **Grids.** The left prism of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}` is coherent, so the left square
   of the outer rectangle of `G` is left adjointable once the left squares of the upper and lower
   rectangles are.
4. **HTT Proposition 7.3.1.6(4) with only the grid input.** The composite of a proper geometric
   morphism with an identity is proper, given only the grid input.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
  HigherToposTheory.ToposSquareCoherence
open scoped Simplicial

namespace ToposSquareCoherenceExamples

noncomputable section

universe u

/-- Every prism in `rTop.{u}` is coherent. -/
example (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}) : IsCoherentToposPrism P :=
  isCoherentToposPrism P

/-- Vertical pasting of left adjointable squares in `rTop.{u}`, with no coherence hypothesis. -/
example (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})
    (hTop : IsLeftAdjointableToposSquare (prismTopSquare P))
    (hBottom : IsLeftAdjointableToposSquare (prismBottomSquare P)) :
    IsLeftAdjointableToposSquare (prismOuterSquare P) :=
  isLeftAdjointableToposSquare_prismOuterSquare P (isCoherentToposPrism P) hTop hBottom

/-- In a grid, the left square of the outer rectangle is left adjointable once the left squares of
the upper and lower rectangles are. -/
example (G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})
    (hTop : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridTopRectangle G))
    (hBottom : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridBottomRectangle G)) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ gridOuterRectangle G) := by
  rw [leftSquareInclusion_comp_gridTopRectangle] at hTop
  rw [leftSquareInclusion_comp_gridBottomRectangle] at hBottom
  rw [leftSquareInclusion_comp_gridOuterRectangle]
  exact isLeftAdjointableToposSquare_prismOuterSquare _ (toposPrismCoherence _) hTop hBottom

/-- HTT Proposition 7.3.1.6(4) for a composite with an identity, from properness of the factor and
the grid input only. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p)
    (hGrid : HasCompositionGrids p (identityGeometricMorphism p.targetTopos)) :
    IsProperGeometricMorphism (p.comp (identityGeometricMorphism p.targetTopos)) :=
  isProperGeometricMorphism_comp_of_hasCompositionGrids hp
    (isProperGeometricMorphism_id p.targetTopos) hGrid

end

end ToposSquareCoherenceExamples
