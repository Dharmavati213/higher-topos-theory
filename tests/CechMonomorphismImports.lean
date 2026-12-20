module

import HigherToposTheory

/-! The monomorphism criteria in `Fun(Δ¹, C)` and the reduction of the first part of HTT
Proposition 6.2.3.4 are available through the Book root. The square `minSquare` and the edges
`CechTruncation.apexEdge` and `CechTruncation.baseEdge` unfold for a public caller. -/

open CategoryTheory MonoidalCategory MonoidalClosed HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

example {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    minSquare f = curry (MonomorphismCriteria.squareMin ≫ f) := rfl

example {K C : SSet.{u}}
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    CechTruncation.apexEdge Φ = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ := rfl

example : List Lean.Name :=
  [``MonomorphismCriteria.squareMin, ``minSquare, ``arrowCoherentSquare_minSquare,
    ``isCartesianEdge_minSquare_iff, ``isMonomorphism_of_isCartesianEdge_minSquare,
    ``isMonomorphism_iff_isCartesianEdge_minSquare, ``arrowVertexEquiv_yonedaEquiv_curry,
    ``arrowVertexEquiv_δ_comp, ``arrowVertexEdge_edge_eq, ``isIso_homMk_arrowVertexEdge_iff,
    ``isEquivalenceEdge_comp_arrowEndpoint_zero, ``arrowVertexEquiv_δ_zero_minSquare,
    ``arrowVertexEquiv_δ_one_minSquare, ``minSquare_comp_arrowEndpoint_one,
    ``isMonomorphism_of_isCartesianEdge, ``isEquivalenceEdge_source_iff_of_isCartesianEdge,
    ``isEquivalenceEdge_source_of_isCartesianEdge,
    ``isEquivalenceEdge_apex_of_isCartesianTransformation,
    ``isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero,
    ``CechTruncation.apexEdge, ``CechTruncation.baseEdge,
    ``CechTruncation.isMonomorphism_apexEdge_of_exists]
