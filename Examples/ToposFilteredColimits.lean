import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
# Filtered colimits of pullback squares in an ∞-topos

By HTT Example 7.3.4.7 a small filtered colimit of pullback squares in an ∞-topos, computed
pointwise, is again a pullback square. For the ∞-topos of spaces the general theorem recovers
HTT Example 7.3.4.4.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.ToposFilteredColimits

/-- In an ∞-topos, a small filtered family of pullback squares with pointwise colimit cones has a
pullback square as its colimit. -/
theorem isPullbackSquare_colimitConeApex {X I : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [FunctorToTypes.Small.{u} I] (hI : IsFiltered I)
    (q : simplicialRightCone I ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj X)
    (hq : ∀ x, IsColimitDiagram (q ≫ evalAtVertex x X))
    (hs : ∀ i : I _⦋0⦌, IsPullbackSquare ((functionSpaceVertexEquiv _ X).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsPullbackSquare ((functionSpaceVertexEquiv _ X).symm (colimitConeApex q)) := by
  obtain ⟨L⟩ := hX.hasLeftExactFilteredColimits I hI
  exact L.isPullbackSquare_colimitConeApex q hq hs

/-- The ∞-topos of spaces has left exact filtered colimits. -/
example : HasLeftExactFilteredColimits.{u + 1, u} spaces.{u} :=
  isInfinityTopos_spaces.hasLeftExactFilteredColimits

end HigherToposTheoryExamples.ToposFilteredColimits
