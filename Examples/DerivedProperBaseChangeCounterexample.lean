module

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCounterexample
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchange
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchangeReceiver
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open HigherToposTheory HigherToposTheory.DerivedProperBaseChange ProperBaseChangeCounterexample
open HigherToposTheory.DerivedProperBaseChange.CubicalExchange
open HigherToposTheory.DerivedProperBaseChange.CubicalExchangeReceiver
open HigherToposTheory.DerivedProperBaseChange.CubicalExchangeCounterexample
open scoped unitInterval

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The surviving whole stages and the boxes meeting the actual boundary
read back the native calculations at the chosen resolutions. -/
example {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval)
    (hJ : ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set)
    {ε : ℝ} (hε : stageHeight n < ε) :
    Nonempty ((shiftedCubicalSections n (chosenStageResolutions n) ⊤).homology 0
      ≅ AddCommGrpCat.of ℤ) ∧
      (shiftedStageSections n (chosenStageResolutions n) (boxStrip J ε)).Acyclic := by
  let P := cubicalSectionProvider_of_absoluteComparison actualCubicalAbsoluteComparison
  refine ⟨(P.whole_cube n (chosenStageResolutions n)).1, ?_⟩
  change (shiftedCubicalSections n (chosenStageResolutions n)
    (Opens.comap (cubicalStage n) (boxStrip J ε))).Acyclic
  simpa [cubicalStage_preimage_box J ε hm, hε] using
    P.boundary_prefix hm J (chosenStageResolutions n) hJ

/-- Positive and complementary degrees on actual surviving boxes, with the
original height parameter and the original shift. -/
example {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) (hJ : ∀ i,
      (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set)
    {ε : ℝ} (hε : stageHeight n < ε) :
    let K := shiftedStageSections n (chosenStageResolutions n) (boxStrip J ε)
    Nonempty (K.homology (-(m : ℤ)) ≅ AddCommGrpCat.of ℤ) ∧
      ∀ d : ℤ, d ≠ -(m : ℤ) → IsZero (K.homology d) := by
  let U := Opens.comap (cubicalStage n) (boxStrip J ε)
  have hU : U = cubeOpenBox hm J := by
    change Opens.comap (cubicalStage n) (boxStrip J ε) = _
    rw [cubicalStage_preimage_box J ε hm]
    simp [hε]
  change Nonempty ((shiftedCubicalSections n (chosenStageResolutions n) U).homology
      (-(m : ℤ)) ≅ AddCommGrpCat.of ℤ) ∧
    ∀ d : ℤ, d ≠ -(m : ℤ) →
      IsZero ((shiftedCubicalSections n (chosenStageResolutions n) U).homology d)
  rw [hU]
  exact (cubicalSectionProvider_of_absoluteComparison actualCubicalAbsoluteComparison).interior_prefix
    hm J (chosenStageResolutions n) hJ

end
