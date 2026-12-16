import HigherToposTheory

/-! Concrete witnesses for the unit half of the paragraph after HTT Remark 1.1.5.17 and for
Remark 1.1.5.18 through the public import. Run with
`lake env lean -DwarningAsError=true tests/CoherentNerveUnitEquivalence.lean` after building
the Book.

The inner horn Λ[2, 1] is not a quasicategory, but its unit Λ[2, 1] ⟶ N|C[Λ[2, 1]]| is a
categorical equivalence to a quasicategory. The same holds for Δ[1]. Naturality of the unit and
two-out-of-three then show that N|C[-]| carries the horn inclusion Λ[2, 1] ⟶ Δ[2] to a
categorical equivalence. -/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace CoherentNerveUnitEquivalenceTests

noncomputable section

/-! (a) The unit for Δ[1] and Λ[2, 1]. -/

example : SimplicialMap.IsCategoricalEquivalence
    (topologicalCoherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u})) :=
  topologicalCoherentRealizationUnit_isCategoricalEquivalence _

example : SimplicialMap.IsCategoricalEquivalence
    (topologicalCoherentRealizationAdjunction.unit.app (Λ[2, 1] : SSet.{u})) :=
  topologicalCoherentRealizationUnit_isCategoricalEquivalence _

/-! (b) Remark 1.1.5.18 for Λ[2, 1], which is not itself a quasicategory. -/

example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory ∧
    (topologicalNerve (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u}))).Quasicategory :=
  ⟨not_quasicategory_horn_two_one,
    (topologicalCoherentRealizationUnit_quasicategory_isCategoricalEquivalence _).1⟩

example : ∃ (T : SSet.{u}) (f : (Λ[2, 1] : SSet.{u}) ⟶ T),
    T.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.exists_isCategoricalEquivalence_quasicategory _

/-! (c) N|C[-]| carries the inner horn inclusion to a categorical equivalence. -/

example : SimplicialMap.IsCategoricalEquivalence
    (topologicalNerveFunctor.map
      (topologicalCoherentRealization.map (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]))) := by
  have naturality : Λ[2, 1].ι ≫ topologicalCoherentRealizationAdjunction.unit.app Δ[2] =
      topologicalCoherentRealizationAdjunction.unit.app (Λ[2, 1] : SSet.{u}) ≫
        topologicalNerveFunctor.map (topologicalCoherentRealization.map Λ[2, 1].ι) :=
    topologicalCoherentRealizationAdjunction.unit.naturality _
  refine (topologicalCoherentRealizationUnit_isCategoricalEquivalence _).of_precomp ?_
  rw [← naturality]
  exact SimplicialMap.isCategoricalEquivalence_horn_two_one.comp
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence _)

/-! (d) The topological two-out-of-three on the triangle identity at Δ[1]. -/

example : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor
    (topologicalCoherentRealization.map
      (topologicalCoherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u})))) := by
  let ε := topologicalCoherentRealizationAdjunction.counit.app
    (topologicalCoherentRealization.obj (Δ[1] : SSet.{u}))
  have triangle : EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u}
      (topologicalCoherentRealization.map
        (topologicalCoherentRealizationAdjunction.unit.app (Δ[1] : SSet.{u}))) ε =
        EnrichedFunctor.id _ _ :=
    topologicalCoherentRealizationAdjunction.left_triangle_components _
  refine TopologicalCategory.isGeometricEquivalence_of_comp_right _ ε
    (topologicalCoherentRealizationCounit_isGeometricEquivalence _) ?_
  rw [triangle]
  exact TopologicalCategory.isGeometricEquivalence_id _

end

end CoherentNerveUnitEquivalenceTests
