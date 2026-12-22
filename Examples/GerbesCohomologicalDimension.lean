module

import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.ConnectiveMorphisms

/-!
# Global sections of truncated objects in the `∞`-topos of spaces

The `∞`-topos of spaces has homotopy dimension `0`, so it satisfies the condition of HTT Theorem
7.2.2.29 for every `n`: each `n`-connective truncated space has a point. By the unconditional half of
the theorem, every Eilenberg-MacLane object of degree `k > n` then has only one global section up to
homotopy. For `n = 0` and `k = 1` this applies to `B(ℤ/2)`, which is not final: the vanishing is
not the trivial statement about final objects.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_one)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open scoped Simplicial

namespace HigherToposTheory.Examples.GerbesCohomologicalDimension

noncomputable section

/-- In spaces, every `n`-connective truncated object has a point, for every `n`. -/
theorem hasTruncatedGlobalSections_spaces (n : ℕ) :
    HasTruncatedGlobalSections spaces.{0} (spaces.ofKan (KanCat.of pt)) n := by
  have := spacesAmbient.quasicategory
  exact ((hasHomotopyDimensionLE_zero_spaces isFinal_pt).hasTruncatedGlobalSections
    isFinal_pt).mono (Nat.zero_le n)

/-- Any two global sections of `B(ℤ/2)` are homotopic, by the first half of HTT Theorem 7.2.2.29 for
`n = 0` and `k = 1`. -/
theorem subsingleton_globalSection_xB2 :
    Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶ HomotopyCategory.mk xB2) := by
  have h := (hasTruncatedGlobalSections_spaces 0).subsingleton_of_isEilenbergMacLaneObject
    spacesAmbient isFinal_pt (by decide) isEilenbergMacLaneObject_pointedB2
  rwa [pointedB2, arrowVertexOfEdge_endpoint_one] at h

-- `B(ℤ/2)` is not final, but its global sections are unique up to homotopy.
example : ¬ IsFinal spaces.{0} xB2 ∧
    Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶ HomotopyCategory.mk xB2) :=
  ⟨not_isFinal_xB2, subsingleton_globalSection_xB2⟩

end

end HigherToposTheory.Examples.GerbesCohomologicalDimension
