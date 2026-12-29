module

import HigherToposTheory.Chapter5.FilteredSimplicialSets
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open HigherToposTheory SSet
open LeanFormalizations.Quasicategories (isKappaFiltered_nerve_of_orderTop)
open scoped Simplicial

namespace FilteredSimplicialSetsExamples

-- The inner two-horn is κ-filtered as a simplicial set, despite failing the
-- quasicategory lifting condition. Both Δ[2] and the functorial replacement
-- compute its filteredness through categorical equivalences.
example {κ : Cardinal.{1}} (hκ : κ.IsRegular) :
    ¬ (Λ[2, 1] : SSet.{0}).Quasicategory ∧
      SimplicialMap.IsCategoricalEquivalence (horn.{0} 2 1).ι ∧
      IsKappaFilteredSimplicialSet (Λ[2, 1] : SSet.{0}) κ ∧
      IsKappaFiltered (quasicategoryReplacement.obj (Λ[2, 1] : SSet.{0})) κ := by
  have hSimplex : IsKappaFiltered (Δ[2] : SSet.{0}) κ :=
    (isKappaFiltered_iff_of_iso (stdSimplex.isoNerve.{0} 2) κ).2
      ((isKappaFiltered_iff_shared _ κ).2 (isKappaFiltered_nerve_of_orderTop (ULift (Fin 3)) hκ))
  have hHorn := (isKappaFilteredSimplicialSet_iff_of_isCategoricalEquivalence
    SimplicialMap.isCategoricalEquivalence_horn_two_one).2 hSimplex
  exact ⟨not_quasicategory_horn_two_one, SimplicialMap.isCategoricalEquivalence_horn_two_one, hHorn,
    (isKappaFilteredSimplicialSet_iff_quasicategoryReplacement _ _).1 hHorn⟩

end FilteredSimplicialSetsExamples
