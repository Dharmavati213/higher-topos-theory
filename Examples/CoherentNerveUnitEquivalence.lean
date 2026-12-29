import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence

/-! Concrete witnesses for the unit half of the paragraph after HTT Remark 1.1.5.17 and for
Remark 1.1.5.18. Run with
`lake env lean -DwarningAsError=true Examples/CoherentNerveUnitEquivalence.lean` after building
the Book.

The inner horn Λ[2, 1] is not a quasicategory, but its unit Λ[2, 1] ⟶ N|C[Λ[2, 1]]| is a
categorical equivalence to a quasicategory. The same holds for Δ[1]. Naturality of the unit and
two-out-of-three then show that N|C[-]| carries the horn inclusion Λ[2, 1] ⟶ Δ[2] to a
categorical equivalence. Finally, naturality of the counit and the topological two-out-of-three
of `HigherToposTheory.Chapter1.GeometricFunctorInvariance` show that the topological nerve
carries equivalences of topological categories to categorical equivalences. -/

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

/-! (d) Two-out-of-three on the counit square: the topological nerve carries an equivalence
G : A ⟶ B of topological categories to a categorical equivalence. By naturality of the counit,
|C[N(G)]| followed by the counit at B is the counit at A followed by G. The counits are
equivalences, so the composite is one, and two-out-of-three applies to |C[N(G)]|. -/

example {A B : TopologicalCategory.{u, u}} (G : A ⟶ B)
    (hG : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor G)) :
    SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map G) := by
  let εA := topologicalCoherentRealizationAdjunction.counit.app A
  let εB := topologicalCoherentRealizationAdjunction.counit.app B
  have naturality : EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u}
      (cgRealizationEnrichedFunctor (coherentRealization.map (topologicalNerveFunctor.map G))) εB =
        EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u} εA G :=
    topologicalCoherentRealizationAdjunction.counit.naturality G
  have composite : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor
      (EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u} εA G)) := by
    have hcomp : geometricHomotopyFunctor (EnrichedFunctor.comp CompactlyGeneratedWeakHausdorff.{u}
        εA G) = (geometricHomotopyFunctor εA).comp _ (geometricHomotopyFunctor G) :=
      enrichedFunctorTransport_comp _ εA G
    rw [hcomp]
    obtain ⟨ff, es⟩ := (EnrichedEquivalence.isEquivalence_iff _).1
      (topologicalCoherentRealizationCounit_isGeometricEquivalence A)
    have h := GeometricFunctorInvariance.postcomp_iff (geometricHomotopyFunctor εA) _ hG
    exact (EnrichedEquivalence.isEquivalence_iff _).2 ⟨h.1.2 ff, h.2.2 es⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_topological]
  refine TopologicalCategory.isGeometricEquivalence_of_comp_right _ εB
    (topologicalCoherentRealizationCounit_isGeometricEquivalence B) ?_
  rw [naturality]
  exact composite

end

end CoherentNerveUnitEquivalenceTests
