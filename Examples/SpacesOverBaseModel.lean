module

import HigherToposTheory.Chapter7.SpacesOverBaseModel
import Mathlib.Tactic.FinCases

/-!
# Examples for spaces over a topological base (HTT 7.1.2.1–7.1.2.3)

Positive witnesses and negative controls for:
1. **HTT Proposition 7.1.2.1**: the model structure on `Over X` associated to a basis `B`, its
   uniqueness, and two concrete negative controls (`∅ → *` fails to be a weak equivalence;
   `{0} ↪ I` fails to be a fibration).
2. **HTT Remark 7.1.2.2**: genuine basis dependence on the three-point Alexandrov space
   `threePtSpace`, where `threePtBasis₁` and `threePtBasis₂` are both topological bases giving
   distinct weak equivalences and distinct model structures.
3. **HTT Proposition 7.1.2.3**: the simplicial Quillen adjunction `|-|_X ⊣ Sing_X|_B`, tensor
   identification `p ⊗ Δ[n] ≅ p × |Δⁿ|`, colimit preservation, representable realization, and
   commutation with simplicial tensors.
-/

open CategoryTheory Convexity HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SpacesOverBaseModel

noncomputable section

/-- Positive witness for HTT Proposition 7.1.2.1 over a one-point base space: the identity on
`𝟙 (TopCat.of PUnit)` is a weak equivalence, fibration, and cofibration, and the model structure is
uniquely determined by its weak equivalences and fibrations. -/
theorem pointBase_positive :
    let X : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let B : Set (Opens X) := Set.univ
    letI := spacesOverBaseModelCategory X B
    let p : Over X := Over.mk (𝟙 X)
    weakEquivalences (Over X) (𝟙 p) ∧
      fibrations (Over X) (𝟙 p) ∧
      cofibrations (Over X) (𝟙 p) ∧
      (∀ M' : ModelCategory (Over X),
        @weakEquivalences _ _ M'.categoryWithWeakEquivalences =
          spacesOverBaseWeakEquivalences X B →
        @fibrations _ _ M'.categoryWithFibrations = spacesOverBaseFibrations X B →
        @cofibrations _ _ M'.categoryWithCofibrations = spacesOverBaseCofibrations X B) := by
  intro X B
  let _ := spacesOverBaseModelCategory X B
  refine ⟨?_, ?_, ?_, fun M' hW hF ↦ spacesOverBaseModelCategory_unique X B M' hW hF⟩
  · exact (weakEquivalence_iff _).1 inferInstance
  · exact (fibration_iff _).1 inferInstance
  · exact (cofibration_iff _).1 inferInstance

/-- Negative control 1 for HTT Proposition 7.1.2.1: over a one-point space `X` with basis
`B = {⊤}`, the unique morphism from the empty space over `X` to `𝟙 X` is NOT a weak equivalence
(its relative singular complex over `⊤` is empty whereas that of `𝟙 X` has a `0`-simplex). -/
theorem emptyToPoint_not_weakEquivalence :
    let X : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let B : Set (Opens X) := {⊤}
    let e : Over X := Over.mk (TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩)
    let t : Over X := Over.mk (𝟙 X)
    let f : e ⟶ t := Over.homMk (TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩) (by
      ext x)
    ¬ spacesOverBaseWeakEquivalences X B f := by
  intro X B e t f hW
  let U : B := ⟨⊤, rfl⟩
  have hsec : RelativeSingularSimplex t U.1 ⦋0⦌ :=
    ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, fun _ ↦ rfl⟩
  obtain ⟨g, _, _⟩ := (spacesOverBaseWeakEquivalences_iff_hasSimplicialHomotopyInverse X B f).1
    hW U
  exact PEmpty.elim ((g.app (op ⦋0⦌) hsec).val (⟨PUnit.unit, trivial⟩,
    StdSimplex.single (0 : Fin 1)))

/-- Negative control 2 for HTT Proposition 7.1.2.1: over a one-point space `X` with basis
`B = {⊤}`, the inclusion `0 : PUnit → ULift ℝ` is NOT a fibration (it fails the right lifting
property against the `1`-horn `⊤ × Λ¹₀ ↪ ⊤ × |Δ¹|`). -/
theorem endpointInclusion_not_fibration :
    let X : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let B : Set (Opens X) := {⊤}
    let pt : Over X := Over.mk (𝟙 X)
    let line : Over X := Over.mk (TopCat.ofHom ⟨fun _ : ULift.{u} ℝ ↦ PUnit.unit,
      continuous_const⟩)
    let f : pt ⟶ line := Over.homMk (TopCat.ofHom ⟨fun _ ↦ ULift.up (0 : ℝ),
      continuous_const⟩) (by ext)
    ¬ spacesOverBaseFibrations X B f := by
  intro X B pt line f hF
  let U : B := ⟨⊤, rfl⟩
  have hrlp : HasLiftingProperty (hornOverInclusion U.1 0 0) f := by
    have hgen := spacesOverBaseGeneratingTrivialCofibrations_rlp X B
    have hf' : (spacesOverBaseGeneratingTrivialCofibrations X B).rlp f := by
      rw [hgen]; exact hF
    exact hf' (hornOverInclusion U.1 0 0)
      (MorphismProperty.ofHoms.mk (⟨U, ⟨0, 0⟩⟩ : B × (Σ n : ℕ, Fin (n + 2))))
  let topMap : hornOverDomain U.1 0 0 ⟶ pt :=
    Over.homMk (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩) (by ext)
  let botMap : simplexOverDomain U.1 1 ⟶ line :=
    Over.homMk (TopCat.ofHom ⟨fun z ↦ ULift.up (z.2.weights 1),
      continuous_uliftUp.comp ((continuous_apply (1 : Fin 2)).comp
        ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous.comp
          continuous_snd))⟩) (by ext)
  have hsq : CommSq topMap (hornOverInclusion U.1 0 0) f botMap := ⟨by
    apply Over.OverMorphism.ext; ext ⟨u, ⟨t, ht⟩⟩
    change ULift.up (0 : ℝ) = ULift.up (t.weights 1)
    congr 1
    rcases ht with ⟨j, hjne, hj0⟩
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    exact hj0.symm⟩
  have hfac := hsq.fac_right
  have h1 := ConcreteCategory.congr_hom (congrArg Over.Hom.left hfac)
    (⟨PUnit.unit, trivial⟩, StdSimplex.single (1 : Fin 2))
  have h01 : (0 : ℝ) = (1 : ℝ) := by
    have hval := congrArg ULift.down h1
    change (0 : ℝ) = (Finsupp.single (1 : Fin 2) (1 : ℝ)) 1 at hval
    rwa [Finsupp.single_eq_same] at hval
  exact zero_ne_one h01

/-- Positive witness for HTT Remark 7.1.2.2: there exists a topological space `X` with two genuine
topological bases `B₁` and `B₂` whose Proposition 7.1.2.1 model structures on `Over X` have
distinct weak equivalences and are distinct model structures. -/
theorem basisDependence_witness :
    ∃ (X : TopCat.{u}) (B₁ B₂ : Set (Opens X)),
      IsTopologicalBasis (Opens.carrier '' B₁) ∧
      IsTopologicalBasis (Opens.carrier '' B₂) ∧
      spacesOverBaseWeakEquivalences X B₁ ≠ spacesOverBaseWeakEquivalences X B₂ ∧
      spacesOverBaseModelCategory X B₁ ≠ spacesOverBaseModelCategory X B₂ :=
  spacesOverBaseModelCategory_depends_on_basis

/-- Positive witness for HTT Proposition 7.1.2.3: on any base space `X` and basis `B`, the
simplicial Quillen adjunction `|-|_X ⊣ Sing_X|_B` satisfies all printed properties on HTT p. 694
(simplicial model structures on both sides, Quillen adjunction, enriched hom isomorphism,
colimit preservation, representable realization, tensor commutation, and `p ⊗ Δ[n] ≅ p × |Δⁿ|`). -/
theorem simplicialQuillenAdjunction_witness (X : TopCat.{u}) (B : Set (Opens X))
    (U : B) (F : Bᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) (p : Over X) (n : SimplexCategory) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    IsSimplicialModelCategory.{u} (Over X) ∧
      IsSimplicialModelCategory.{u} (Bᵒᵖ ⥤ SSet.{u}) ∧
      IsQuillenAdjunction (relativeRealizationAdjunction X B) ∧
      IsIso (enrichedAdjunctionHom (relativeRealizationAdjunction X B) F p) ∧
      PreservesColimits (relativeRealizationFunctor X B) ∧
      Nonempty ((relativeRealizationFunctor X B).obj
        ((evaluationLeftAdjoint SSet.{u} (op U)).obj Δ[0]) ≅ Over.mk (Opens.inclusion' U.1)) ∧
      Nonempty ((relativeRealizationFunctor X B).obj (presheafTensor F K) ≅
        ((overTensorBifunctor X).obj ((relativeRealizationFunctor X B).obj F)).obj K) ∧
      Nonempty (((overTensorBifunctor X).obj p).obj (stdSimplex.{u}.obj n) ≅
        Over.mk (TopCat.ofHom (p.hom.hom.comp ContinuousMap.fst :
          C(p.left × StdSimplex ℝ (Fin (n.len + 1)), X)))) :=
  ⟨spacesOverBase_isSimplicialModelCategory X B,
   projectiveKanQuillen_isSimplicialModelCategory B,
   relativeRealization_isQuillenAdjunction X B,
   relativeRealization_isIso_enrichedAdjunctionHom X B F p,
   relativeRealization_preservesColimits X B,
   ⟨relativeRealization_representableIso X B U⟩,
   ⟨relativeRealization_tensorIso X B F K⟩,
   ⟨overTensorSimplexIso X p n⟩⟩

end
end HigherToposTheory.Examples.SpacesOverBaseModel
