module

import HigherToposTheory.Appendix.ProjectiveYonedaOriginalQuillenSpan
import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationCounterexample
import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement
import HigherToposTheory.Chapter4.ModelStructureChange
import Mathlib.CategoryTheory.Presentable.Adjunction
import all Examples.DerivedQuillenAdjunction
import all Examples.ModelStructureChange

/-!
Two models on the walking arrow have disjoint bifibrant objects. Their
actual weighted span has endpoints in object universe zero and a strict
presheaf middle in universe one. The reverse comparison returns to
simplicial universe zero and sends the bottom vertex to the top.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra SSet
open HigherToposTheory.ModelStructureChange HigherToposTheory.ProjectiveYoneda
open HigherToposTheory.EnrichedPresheafWeightedRealization
open scoped Simplicial SimplicialSelfEnrichment

noncomputable section

set_option backward.isDefEq.respectTransparency false in
example :
    letI : ModelCategory (Underlying (Fin 2)) := few
    letI : ModelCategory (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := many
    let A : SimplicialModelCat.{0, 0} :=
      SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) fewModel
    let B : SimplicialModelCat.{0, 0} :=
      SimplicialModelCat.ofEnrichedOrdinaryModel
        (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) manyModel
    ∃ (K : SSet.{0}) (P : SimplicialModelCat.{0, 1}),
      P.carrier = EnrichedPresheaf SSet.{0} (realizationSingularCategory K) ∧
      Nonempty (P.QuillenEquivalence A) ∧ Nonempty (P.QuillenEquivalence B) ∧
      ∃ f : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences f ∧
        ∀ x, (show Fin 2 from
          (simplicialNerveVertexEquiv _ (f.app (Opposite.op ⦋0⦌) x)).val) = 1 := by
  let : ModelCategory (Underlying (Fin 2)) := few
  let : ModelCategory (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := many
  let : IsLocallyPresentable.{0} (Fin 2) :=
    HomotopyLeftKanReplacement.isLocallyPresentable_of_finite (Fin 2)
  let hPres : IsLocallyPresentable.{0} (Underlying (Fin 2)) :=
    (originalEquivalence (Fin 2)).symm.isLocallyPresentable
  let : IsLocallyPresentable.{0} (Underlying (Fin 2)) := hPres
  let : IsLocallyPresentable.{0} (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := hPres
  have hCombA := isCombinatorialModelCategory_of_small (C := Underlying (Fin 2))
  have hCombB := isCombinatorialModelCategory_of_small
    (C := ForgetEnrichment SSet.{0} (WithModel Arrow₂ many))
  obtain ⟨f, hf, _⟩ := exists_nerve_equivalence_of_modelStructures (C := Arrow₂) (I := many)
    fewModel manyModel (fun _ _ _ _ ↦ trivial) rfl
  obtain ⟨K, P, hP, ⟨qA⟩, ⟨qB⟩⟩ :=
    exists_originalQuillenSpan_of_categoricalEquivalence fewModel manyModel hCombA hCombB hf
  obtain ⟨g, hg⟩ := SimplicialModelCat.exists_categoricalEquivalence_of_quillenSpan qA qB
  exact ⟨K, P, hP, ⟨qA⟩, ⟨qB⟩, g, hg, fun _ ↦ eq_one _⟩
