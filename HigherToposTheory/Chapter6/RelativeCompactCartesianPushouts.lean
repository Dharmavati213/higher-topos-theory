module

public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.SlicePresentability

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FixedRankSpanPresentation
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactnessBridge
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutFromSmallSpan
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanCompactClosure

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u v w

public noncomputable section

namespace HigherToposTheory

/-- The vertex in the actual square with coordinates i and j. -/
@[expose] def cartesianPushoutVertex (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The original edge of an arrow-valued square at the given vertex. -/
@[expose] def cartesianPushoutComponent {X : SSet.{u}}
    (α : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i j : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  arrowVertexEquiv X (α.app (op ⦋0⦌) (cartesianPushoutVertex i j))

open RelativeCompactCartesianPushout

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **HTT Lemma 6.1.6.6.** In a presentable infinity-category with universal small colimits,
suppose it is accessible at a regular rank smaller than the specified regular compactness rank,
and the objects compact at that rank are stable under pullbacks. For a Cartesian
transformation of the two actual pushout squares, relative compactness of its
three span components implies relative compactness of its fourth component. -/
theorem isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] {κ τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hPres : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,v,w} X κ)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} X)
    (hPullback : ∀ P : (Δ[1] : SSet.{max (u+1) w}) ⊗ Δ[1] ⟶ X, IsPullbackSquare P →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 1 0)) →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 0 1)) →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 1 1)) →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 0 0)))
    (α : (Δ[1] : SSet.{max (u+1) w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{max (u+1) w})).obj X)
    (hα : IsCartesianTransformation α)
    (hσ : IsPushoutSquare (α ≫ arrowEndpoint X 0) ∧ IsPushoutSquare (α ≫ arrowEndpoint X 1))
    (h00 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 0 0))
    (h10 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 1 0))
    (h01 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 0 1)) :
    IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 1 1) := by
  have hClose : CompactSmallColimitsClosed.{max (u+1) w,v,u} X τ := by
    intro J hJ hSmall c hc hSt
    exact @compactSmallColimitsClosed_of_admitsSmallColimits.{max (u+1) w,v,u}
      X inferInstance τ hτ hPres.2 J hJ hSmall c hc hSt
  let : FunctorToTypes.Small.{u} (SpanShape.{max (u + 1) w}) := small_spanShape
  exact relativelyCompact_fourth_of_smallCompactSpanPresentation hτ hPres.2
    (hU (SpanShape.{max (u + 1) w})) hClose
    (compactPushoutClosed_of_compactSmallColimitsClosed hτ hClose) hPullback
    α hα hσ.2 h00 h10 h01
    (hasSmallCompactSpanPresentation_of_accessible hκ hτ hκτ.le hPres.2 hAcc _)

end HigherToposTheory
