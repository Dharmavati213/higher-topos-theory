module

public import HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
public import HigherToposTheory.Chapter1.CoherentRealizationHoms

/-!
# Geometric equivalences of simplicial functors and maps

[HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
tests full faithfulness on the geometric hom objects and essential surjectivity on the
ordinary homotopy functor. The unnumbered criterion following Remark 1.2.10.2
characterizes geometric equivalence by these two conditions.

The ordinary comparison identifies the essential image of the geometric hF.
The shared enriched criterion then supplies the enriched equivalence. For a simplicial
map we apply this to its actual coherent realization and use the natural comparison
with the ordinary homotopy category.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u v w

namespace HigherToposTheory
noncomputable section

namespace SimplicialFunctor

local notation "H" => SimplicialGeometricHomotopyCategory

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  (F : EnrichedFunctor SSet.{u} C D)

/-- Essential surjectivity of the component functor agrees with that of the ordinary geometric hF. -/
theorem isEssentiallySurjective_iff_geometric :
    IsEssentiallySurjective F ↔ (simplicialGeometricHomotopyFunctor F).forget.EssSurj := by
  constructor
  · intro h
    constructor
    intro y
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage (of.{u} (show D from y))
    exact ⟨ForgetEnrichment.of H (show simplicialGeometricHomotopyEnrichment C from x),
      ⟨(geometricComponentComparison D).mapIso e⟩⟩
  · intro h
    constructor
    intro y
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage
      (ForgetEnrichment.of H (show simplicialGeometricHomotopyEnrichment D from y))
    exact ⟨of.{u} (show C from x), ⟨(geometricComponentComparisonFullyFaithful D).preimageIso e⟩⟩

/-- The geometric hF admits an enriched quasi-inverse exactly under the two tests of
HTT Definition 1.2.10.1. -/
theorem isGeometricEquivalence_iff :
    EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor F) ↔
      IsFullyFaithful F ∧ IsEssentiallySurjective F :=
  (EnrichedEquivalence.isEquivalence_iff _).trans
    (and_congr (isFullyFaithful_iff_geometric F).symm (isEssentiallySurjective_iff_geometric F).symm)

end SimplicialFunctor

namespace SimplicialMap

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- The full-faithfulness test uses the actual geometric enrichment of the coherent realization. -/
theorem isFullyFaithful_iff_geometric :
    IsFullyFaithful f ↔
      EnrichedEquivalence.FullyFaithful (simplicialGeometricHomotopyFunctor (coherentRealization.map f)) :=
  SimplicialFunctor.isFullyFaithful_iff_geometric _

/-- The ordinary homotopy functor and the underlying geometric hF have the same
essential-surjectivity test. -/
theorem isEssentiallySurjective_iff_geometric :
    IsEssentiallySurjective f ↔
      (simplicialGeometricHomotopyFunctor (coherentRealization.map f)).forget.EssSurj :=
  (isEssentiallySurjective_iff f).trans (SimplicialFunctor.isEssentiallySurjective_iff_geometric _)

/-- The equivalence criterion on p. 43 for the actual coherent realization of any simplicial map. -/
theorem isGeometricEquivalence_iff :
    EnrichedEquivalence.IsEquivalence (simplicialGeometricHomotopyFunctor (coherentRealization.map f)) ↔
      IsFullyFaithful f ∧ IsEssentiallySurjective f :=
  (SimplicialFunctor.isGeometricEquivalence_iff _).trans
    (and_congr Iff.rfl (isEssentiallySurjective_iff f).symm)

end SimplicialMap

end
end HigherToposTheory
