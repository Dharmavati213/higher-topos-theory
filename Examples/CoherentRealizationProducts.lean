module

import HigherToposTheory.Chapter4.CoherentRealizationProducts

/-!
Witnesses and negative controls for HTT Corollaries 2.2.5.4 and 2.2.5.6:

* Concrete projections on a mixed product of simplices `Δ[2] ⊗ Δ[1]` and the locally Kan nerve case.
* HTT Corollary 2.2.5.4 positive witnesses: right whiskering, left whiskering, and binary products
  of inner horn inclusions (`Λ[2, 1].ι`, `Λ[3, 1].ι`) are Book categorical equivalences.
* HTT Corollary 2.2.5.4 negative control: right whiskering the non-equivalence `stdSimplex.δ 1`
  by `Δ[0]` is not a Book categorical equivalence.
* HTT Corollary 2.2.5.6 positive witnesses: unconditional simplicial and CG-realized geometric
  equivalences on `Δ[1] ⊗ Δ[1]` and on a product of non-quasicategories `Λ[2, 1] ⊗ ∂Δ[1]`.
* Strict-commutation negative control: `coherentRealizationProductComparison Δ[1] Δ[1]` is not an
  isomorphism, and no isomorphism `C[Δ[1] ⊗ Δ[1]] ≅ C[Δ[1]] × C[Δ[1]]` exists.
-/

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

/-! ### HTT Corollary 2.2.5.4: positive witnesses and negative control -/

private theorem hornTwoOne :
    SimplicialMap.IsCategoricalEquivalence (Λ[2, 1].ι : (Λ[2, 1] : SSet.{1}) ⟶ Δ[2]) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))

private theorem hornThreeOne :
    SimplicialMap.IsCategoricalEquivalence (Λ[3, 1].ι : (Λ[3, 1] : SSet.{1}) ⟶ Δ[3]) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))

example : SimplicialMap.IsCategoricalEquivalence
    ((Λ[2, 1].ι : (Λ[2, 1] : SSet.{1}) ⟶ Δ[2]) ▷ (Δ[1] : SSet.{1})) :=
  hornTwoOne.whiskerRight Δ[1]

example : SimplicialMap.IsCategoricalEquivalence
    ((Δ[1] : SSet.{1}) ◁ (Λ[2, 1].ι : (Λ[2, 1] : SSet.{1}) ⟶ Δ[2])) :=
  hornTwoOne.whiskerLeft Δ[1]

example : SimplicialMap.IsCategoricalEquivalence
    ((Λ[2, 1].ι : (Λ[2, 1] : SSet.{1}) ⟶ Δ[2]) ⊗ₘ
      (Λ[3, 1].ι : (Λ[3, 1] : SSet.{1}) ⟶ Δ[3])) :=
  hornTwoOne.tensorHom hornThreeOne

private def tensorPointIso (X : SSet.{1}) : X ⊗ (Δ[0] : SSet.{1}) ≅ X where
  hom := fst X Δ[0]
  inv := CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by simp

/-- Negative control for Corollary 2.2.5.4: whiskering the non-equivalence `δ₁ : Δ[0] ⟶ Δ[1]`
by `Δ[0]` is not a categorical equivalence. -/
example :
    ¬ SimplicialMap.IsCategoricalEquivalence
      ((stdSimplex.{1}.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{1})) := by
  intro h
  have hsq :
      (tensorPointIso (Δ[0] : SSet.{1})).inv ≫
          ((stdSimplex.{1}.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{1})) ≫
          (tensorPointIso (Δ[1] : SSet.{1})).hom =
        stdSimplex.{1}.δ (1 : Fin 2) := by
    simp [tensorPointIso]
  apply SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one.{1}
  rw [← hsq]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (h.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _))

/-! ### HTT Corollary 2.2.5.6: unconditional witnesses and strict-iso negative control -/

example : SimplicialFunctor.IsGeometricEquivalence
    (coherentRealizationProductComparison (Δ[1] : SSet.{1}) Δ[1]) :=
  isGeometricEquivalence_coherentRealizationProductComparison Δ[1] Δ[1]

example : SimplicialFunctor.IsFullyFaithful
    (coherentRealizationProductComparison (Δ[1] : SSet.{1}) Δ[1]) :=
  isFullyFaithful_coherentRealizationProductComparison Δ[1] Δ[1]

example : SimplicialFunctor.IsEssentiallySurjective
    (coherentRealizationProductComparison (Δ[1] : SSet.{1}) Δ[1]) :=
  isEssentiallySurjective_coherentRealizationProductComparison Δ[1] Δ[1]

example : LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
    (geometricHomotopyFunctor
      (cgRealizationEnrichedFunctor
        (coherentRealizationProductComparison (Δ[1] : SSet.{1}) Δ[1]))) :=
  isCGGeometricEquivalence_coherentRealizationProductComparison Δ[1] Δ[1]

/-- Unconditional product equivalence on non-quasicategories `Λ[2, 1]` and `∂Δ[1]`. -/
example : SimplicialFunctor.IsGeometricEquivalence
    (coherentRealizationProductComparison (Λ[2, 1] : SSet.{1}) (∂Δ[1] : SSet.{1})) :=
  isGeometricEquivalence_coherentRealizationProductComparison _ _

/-- Negative control: `C[Δ[1] ⊗ Δ[1]] ⟶ C[Δ[1]] × C[Δ[1]]` is not an isomorphism. -/
example : ¬ IsIso (coherentRealizationProductComparison (Δ[1] : SSet.{1}) Δ[1]) :=
  coherentRealizationProductComparison_not_isIso

example :
    ¬ Nonempty (coherentRealization.obj ((Δ[1] : SSet.{1}) ⊗ Δ[1]) ≅
      SimplicialCategoryProduct.obj (coherentRealization.obj Δ[1])
        (coherentRealization.obj Δ[1])) :=
  coherentRealizationProduct_not_nonempty_iso

end CoherentRealizationProductsTests
