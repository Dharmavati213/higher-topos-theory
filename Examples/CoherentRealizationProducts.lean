import HigherToposTheory.Chapter4.CoherentRealizationProducts

/-! The actual projections on a mixed product of simplices and the nerve case
on the locally Kan models of the 2-simplex and the interval. -/

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial

noncomputable section

namespace CoherentRealizationProductsTests

private abbrev x : (Δ[2] : SSet.{1}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm (2 : Fin 3)

private abbrev y : (Δ[1] : SSet.{1}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm (0 : Fin 2)

private abbrev v :=
  vertex coherentRealization.{1} coherentRealizationObjectsIso
    (X := (Δ[2] : SSet.{1}) ⊗ Δ[1]) (x, y)

example :
    (coherentRealizationProductComparison (Δ[2] : SSet.{1}) Δ[1]).obj v =
      (vertex coherentRealization coherentRealizationObjectsIso x,
        vertex coherentRealization coherentRealizationObjectsIso y) := by
  apply Prod.ext
  · have h := congrArg (fun F => F.obj v)
      (coherentRealizationProductComparison_π₁ (Δ[2] : SSet.{1}) Δ[1])
    exact h.trans (vertex_map coherentRealization coherentRealizationObjectsIso (fst _ _) (x, y))
  · have h := congrArg (fun F => F.obj v)
      (coherentRealizationProductComparison_π₂ (Δ[2] : SSet.{1}) Δ[1])
    exact h.trans (vertex_map coherentRealization coherentRealizationObjectsIso (snd _ _) (x, y))

private abbrev K (n : ℕ) : SmallSimplicialCategory.{1} :=
  cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj Δ[n])

private theorem locallyKan (n : ℕ) (a b : K n) : (a ⟶[SSet.{1}] b).KanComplex :=
  singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj Δ[n]) a b

example : SimplicialFunctor.IsGeometricEquivalence
    (coherentRealizationProductComparison (simplicialNerveFunctor.obj (K 2))
      (simplicialNerveFunctor.obj (K 1))) :=
  @coherentRealizationProductComparison_of_locallyKan (K 2) (K 1) (locallyKan 2) (locallyKan 1)

end CoherentRealizationProductsTests
