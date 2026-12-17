import HigherToposTheory.Chapter3.MarkedTriangleRestrictions

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.MarkedSSet

noncomputable section

universe u

variable {S : SSet.{u}} (g : Δ[2] ⟶ S) (Y : MarkedSSetOver S) (K : SSet.{u})
  (family : K ⟶ (flatMapOver (MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 1) g) Y : SSet.{u}))

-- These equations test restriction of the entire parameter family.
example :
    (flatMapOverEquiv K _ Y (family ≫ flatMapOverPrecomp (markedTriangleInnerHornOver g) Y)).1 =
      flat.obj K ◁ markedTriangleInnerHornInclusion ≫ (flatMapOverEquiv K _ Y family).1 :=
  flatMapOverEquiv_comp_precomp (markedTriangleInnerHornOver g) Y family

example :
    (flatMapOverEquiv K _ Y (family ≫ flatMapOverPrecomp (markedTriangleLongEdgeOver g) Y)).1 =
      flat.obj K ◁ markedTriangleLongEdgeInclusion ≫ (flatMapOverEquiv K _ Y family).1 :=
  flatMapOverEquiv_comp_precomp (markedTriangleLongEdgeOver g) Y family

-- Keep the named restriction results available to downstream callers.
example : List Lean.Name :=
  [``markedAnodyne_markedTriangleInnerHornInclusion, ``markedAnodyne_markedTriangleLongEdgeInclusion,
    ``trivialKanFibrations_markedTriangleInnerHornRestriction,
    ``trivialKanFibrations_markedTriangleLongEdgeRestriction]

end

end HigherToposTheory.MarkedSSet
