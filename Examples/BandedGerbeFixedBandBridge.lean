module

import HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.BandedGerbeFixedBandBridge

/-- Pull the arrow `B(ℤ/2) ⟶ 1` back to the slice over the non-final
space `B(ℤ/2)` and exhibit geometric pullback data there. -/
theorem witness_geometricPullback_B2 :
    let e := spacesEdge (toPt B2)
    ¬ IsFinal spaces.{0} xB2 ∧ ¬ IsTruncatedObject 0 xB2 ∧
      Nonempty (SliceBandPullbackData (overcategoryVertex e)
        (overcategoryVertex (Edge.id xB2)) e) := by
  exact ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2,
    ⟨sliceBandPullbackData isInfinityTopos_spaces
      (overcategoryVertex (spacesEdge (toPt B2))) (overcategoryVertex (Edge.id xB2))
      (spacesEdge (toPt B2))⟩⟩

end HigherToposTheory.Examples.BandedGerbeFixedBandBridge
