module

import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.ConnectiveMorphisms

/-!
# Cohomological dimension of the `∞`-topos of spaces from global sections

The `∞`-topos of spaces has homotopy dimension `0`, so every `n`-connective truncated space has a
point. By the unconditional half of HTT Theorem 7.2.2.29, in the form of Definition 7.2.2.18, the
`∞`-topos of spaces then has cohomological dimension `≤ n` for every `n`. For `n = 0` and degree `1`
this applies to `B(ℤ/2)`, which is not final: the vanishing is not the trivial statement about
final objects.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_one)
open HigherToposTheory.HomotopyVsCohomologicalDim (HasTruncatedConnectiveGlobalSections
  hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open scoped Simplicial

namespace HigherToposTheory.Examples.GerbesCohomologicalDimension

noncomputable section

/-- In spaces, every `n`-connective truncated object has a point, for every `n`. -/
theorem hasTruncatedConnectiveGlobalSections_spaces (n : ℕ) :
    HasTruncatedConnectiveGlobalSections spaces.{0} (spaces.ofKan (KanCat.of pt)) n := by
  have := spacesAmbient.quasicategory
  exact hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE isFinal_pt
    (HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_mono (by exact_mod_cast Nat.zero_le n)
      (hasHomotopyDimensionLE_zero_spaces isFinal_pt))

/-- The `∞`-topos of spaces has cohomological dimension `≤ n` (HTT Definition 7.2.2.18) for every
`n`, by the unconditional half of HTT Theorem 7.2.2.29. -/
theorem hasCohomologicalDimensionLE_spaces (n : ℕ) :
    HasCohomologicalDimensionLE spaces.{0} (spaces.ofKan (KanCat.of pt)) n :=
  isInfinityTopos_spaces.hasCohomologicalDimensionLE_of_hasTruncatedConnectiveGlobalSections
    isFinal_pt (hasTruncatedConnectiveGlobalSections_spaces n)

/-- Any two global sections of `B(ℤ/2)` are homotopic: the case `n = 0`, degree `1`. -/
theorem subsingleton_globalSection_xB2 :
    Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶ HomotopyCategory.mk xB2) := by
  have := spacesAmbient.quasicategory
  have hEM := HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory.1
    (HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections
      isInfinityTopos_spaces isFinal_pt (hasTruncatedConnectiveGlobalSections_spaces 0))
  have h := (hEM 1 (by decide) _ isEilenbergMacLaneObject_pointedB2).2
  rwa [pointedB2, arrowVertexOfEdge_endpoint_one] at h

-- `B(ℤ/2)` is not final, but its global sections are unique up to homotopy.
example : ¬ IsFinal spaces.{0} xB2 ∧
    Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶ HomotopyCategory.mk xB2) :=
  ⟨not_isFinal_xB2, subsingleton_globalSection_xB2⟩

end

end HigherToposTheory.Examples.GerbesCohomologicalDimension
