module

import HigherToposTheory.Chapter7.GerbeObstructionConstruction
import HigherToposTheory.Chapter6.EtalePropositionComplete
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all Examples.GerbesCohomologicalDimension
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.ConnectiveMorphisms

/-!
# Unconditional gerbe obstruction classes and HTT Theorem 7.2.2.29

Exercises the unconditional public theorems of
`HigherToposTheory.Chapter7.GerbeObstructionConstruction` on non-trivial Book `∞`-topoi and
non-final gerbes:

1. **Non-final `2`-gerbe `K(ℤ/2, 2)` in `spaces.{0}`**:
   - `isInfinityTopos_spaces.gerbeObstructionClasses isFinal_pt` directly produces a degree-`3`
     Eilenberg–MacLane object `p` and global section `c` classifying global sections of `xK2`
     without any ad-hoc `GerbeObstructionClasses` hypothesis.
   - `isInfinityTopos_spaces.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional`
     (unconditional HTT Theorem 7.2.2.29 for `n = 2`) deduces a global section of `xK2`.
   - `isInfinityTopos_spaces.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_unconditional`
     gives the unconditional Corollary 7.2.2.30 equivalence for `n = 2`.
2. **Non-trivial slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 2)}` over the non-final base `xK2`**:
   - Applies `gerbeObstructionClasses` and unconditional HTT Theorem 7.2.2.29 to the slice
     `∞`-topos `simplicialOvercategory (SSet.const xK2)` with final object
     `overcategoryVertex (Edge.id xK2)`.
3. **Negative controls**:
   - `¬ IsFinal spaces.{0} xK2` and `¬ IsFinal spaces.{0} xB2` confirm that both the `2`-gerbe
     `K(ℤ/2, 2)` (and slice base) and the `1`-gerbe `B(ℤ/2)` are genuinely non-final.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open HigherToposTheory.HomotopyVsCohomologicalDim
  (HasTruncatedConnectiveGlobalSections HasEilenbergMacLaneCohomologicalDimLE)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.Examples.GerbesCohomologicalDimension
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.GerbeObstructionConstruction

noncomputable section

/-- Unconditional `GerbeObstructionClasses` in `spaces.{0}` applied to the non-final `2`-gerbe
`K(ℤ/2, 2)` yields a degree-`3` Eilenberg–MacLane object `p` and obstruction class `c`
characterizing global sections of `K(ℤ/2, 2)`. -/
theorem obstructionClass_xK2 :
    letI := spacesAmbient.quasicategory
    ∃ (p : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌)
      (c : HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
        HomotopyCategory.mk ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) p)),
      IsEilenbergMacLaneObject 3 p ∧
        (Nonempty (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
          HomotopyCategory.mk xK2) ↔
          ∃ e : HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
              HomotopyCategory.mk ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p),
            c = e ≫ homMk (evaluatedEdge p)) :=
  isInfinityTopos_spaces.gerbeObstructionClasses isFinal_pt 2 le_rfl xK2 isGerbe_two_xK2

/-- Unconditional HTT Theorem 7.2.2.29 (`n = 2`) on `spaces.{0}` yields a global section of the
non-final `2`-gerbe `K(ℤ/2, 2)` directly from `hasCohomologicalDimensionLE_spaces 2`, with no
`GerbeObstructionClasses` hypothesis. -/
theorem nonempty_globalSection_xK2_unconditional :
    Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xK2) :=
  (isInfinityTopos_spaces.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional
    isFinal_pt le_rfl).1 (hasCohomologicalDimensionLE_spaces 2)
    xK2 isGerbe_two_xK2.2 ⟨_, isGerbe_two_xK2.1⟩

/-- Unconditional HTT Corollary 7.2.2.30 converse on `spaces.{0}` for `n = 2`. -/
example : HasHomotopyDimensionLE spaces.{0} (spaces.ofKan (KanCat.of pt)) (2 : ℕ) ↔
    HasEilenbergMacLaneCohomologicalDimLE spaces.{0} (spaces.ofKan (KanCat.of pt)) (2 : ℕ) :=
  isInfinityTopos_spaces.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_unconditional
    isFinal_pt le_rfl ⟨0, hasHomotopyDimensionLE_zero_spaces isFinal_pt⟩

/-- Non-trivial slice `∞`-topos over the non-final `2`-gerbe `K(ℤ/2, 2)`: unconditional
`GerbeObstructionClasses` and HTT Theorem 7.2.2.29 (`n = 2`) hold on `spaces.{0}_{/K(ℤ/2, 2)}`. -/
theorem slice_xK2_gerbeObstruction_and_theorem72229 :
    let Y := simplicialOvercategory (SSet.const xK2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    let tY : Y _⦋0⦌ := overcategoryVertex (Edge.id xK2)
    GerbeObstructionClasses Y tY ∧
      (HasCohomologicalDimensionLE Y tY 2 ↔ HasTruncatedConnectiveGlobalSections Y tY 2) := by
  have := spacesAmbient.quasicategory
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xK2
  have htY := isFinal_overcategoryVertex_id xK2
  exact ⟨hY.gerbeObstructionClasses htY,
    hY.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional htY le_rfl⟩

/-- Negative controls: both `K(ℤ/2, 2)` (the `2`-gerbe and slice base above) and `B(ℤ/2)`
(a nonabelian/low-degree `1`-gerbe) are genuinely non-final, while `K(ℤ/2, 2)` admits an
unconditional global section via Theorem 7.2.2.29. -/
example : ¬ IsFinal spaces.{0} xK2 ∧ ¬ IsFinal spaces.{0} xB2 ∧
    IsGerbe 2 xK2 ∧ Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xK2) :=
  ⟨not_isFinal_xK2, not_isFinal_xB2, isGerbe_two_xK2, nonempty_globalSection_xK2_unconditional⟩

end

end HigherToposTheory.Examples.GerbeObstructionConstruction
