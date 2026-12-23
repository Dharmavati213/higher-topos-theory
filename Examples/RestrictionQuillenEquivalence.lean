module

import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence
import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel

/-!
Witnesses for HTT Proposition A.3.3.8.

* Restriction along the automorphism of the enriched walking isomorphism that exchanges its two
  objects is a Quillen equivalence in both clauses, for every excellent base and every
  combinatorial enriched coefficient category, with independent universes.
* The same holds for simplicial sets with the Kan–Quillen model structure as both the base and the
  coefficients, so the hypotheses are satisfiable.
* Restriction along a cofibrant replacement of an arbitrary small enriched category is a Quillen
  equivalence of the projective structures.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.RestrictionEquivalence

namespace HigherToposTheory.Examples.RestrictionQuillenEquivalence

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u w a h

attribute [local instance] EnrichedModel.enrichedCategory

section Swap

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

/-- Exchange the two objects of the enriched walking isomorphism. -/
def exchangeObj : WalkingIsomorphismObject.{w} V → WalkingIsomorphismObject.{w} V
  | .source => .target
  | .target => .source

private theorem leftUnitor_comp_id :
    (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V) = (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)) ≫ (λ_ (𝟙_ V)).hom := by
  simp

/-- The automorphism of the enriched walking isomorphism that exchanges its two objects. -/
def exchange : walkingIsomorphism V ⟶ walkingIsomorphism V where
  obj := exchangeObj V
  map _ _ := 𝟙 (𝟙_ V)
  map_id x := by
    rw [walkingIsomorphism_eId V x, walkingIsomorphism_eId V (exchangeObj V x)]
    exact Category.comp_id _
  map_comp x y z := by
    rw [walkingIsomorphism_eComp V x y z,
      walkingIsomorphism_eComp V (exchangeObj V x) (exchangeObj V y) (exchangeObj V z)]
    exact leftUnitor_comp_id V

theorem exchange_obj (x : WalkingIsomorphismObject.{w} V) : (exchange V).obj x = exchangeObj V x :=
  rfl

/-- The exchange moves both objects. -/
theorem exchange_obj_ne (x : WalkingIsomorphismObject.{w} V) : (exchange V).obj x ≠ x := by
  rw [exchange_obj]
  cases x
  · exact (walkingIsomorphism_source_ne_target V).symm
  · exact walkingIsomorphism_source_ne_target V

theorem exchange_surjective : Function.Surjective (exchange V).obj := fun x ↦
  ⟨exchangeObj V x, by rw [exchange_obj]; cases x <;> rfl⟩

variable {V} [ModelCategory V] [(weakEquivalences V).IsMonoidal]

theorem exchange_enrichedWeakEquivalence : enrichedWeakEquivalences V (exchange V) :=
  enrichedWeakEquivalences_of_surjective V (exchange V) (exchange_surjective V) (fun _ _ ↦ by
    change WeakEquivalence (𝟙 (𝟙_ V))
    infer_instance)

variable [SymmetricCategory V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  [IsLocallyPresentable.{w} A] (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

/-- Both clauses of HTT Proposition A.3.3.8 for the exchange of the two objects, for an
arbitrary excellent base and combinatorial coefficients in independent universes. -/
example (h : IsExcellentModelCategory V) (hT : T.IsModelCompatible) (I J : MorphismProperty A)
    [IsSmall.{w} I] [IsSmall.{w} J] (hI : I.rlp = trivialFibrations A)
    (hJ : J.rlp = fibrations A) :
    (restrictionLocalization (A := A) (exchange V)).IsEquivalence ∧
    (∀ (_ : ModelCategory (EnrichedFunctorCategory V (walkingIsomorphism V) A))
      (_ : cofibrations (EnrichedFunctorCategory V (walkingIsomorphism V) A) =
        EnrichedFunctorCategory.projectiveCofibrations)
      (hf : fibrations (EnrichedFunctorCategory V (walkingIsomorphism V) A) =
        EnrichedFunctorCategory.projectiveFibrations)
      (hw : weakEquivalences (EnrichedFunctorCategory V (walkingIsomorphism V) A) =
        EnrichedFunctorCategory.diagramWeakEquivalences),
      (extensionLeft_isQuillen_projective T S (exchange V) hf hf hw hw).WeakEquivalenceCriterion) ∧
    (∀ (_ : ModelCategory (EnrichedFunctorCategory V (walkingIsomorphism V) A))
      (hc : cofibrations (EnrichedFunctorCategory V (walkingIsomorphism V) A) =
        EnrichedFunctorCategory.injectiveCofibrations)
      (hw : weakEquivalences (EnrichedFunctorCategory V (walkingIsomorphism V) A) =
        EnrichedFunctorCategory.diagramWeakEquivalences),
      (extensionRight_isQuillen_injective T S (exchange V) hc hc hw hw).WeakEquivalenceCriterion) :=
  ⟨restrictionLocalization_isEquivalence T S h hT I J hI hJ (exchange V) exchange_enrichedWeakEquivalence,
    fun _ hc hf hw ↦ extensionLeft_weakEquivalenceCriterion T S h hT I J hI hJ (exchange V)
      exchange_enrichedWeakEquivalence hc hc hf hf hw hw,
    fun _ hc hw ↦ restriction_weakEquivalenceCriterion_injective T S h hT I J hI hJ (exchange V)
      exchange_enrichedWeakEquivalence hc hc hw hw⟩

/-- A cofibrant replacement of an arbitrary small enriched category induces a Quillen
equivalence of the projective structures on enriched diagrams. -/
example (h : IsExcellentModelCategory V) (hT : T.IsModelCompatible) (I J : MorphismProperty A)
    [IsSmall.{w} I] [IsSmall.{w} J] (hI : I.rlp = trivialFibrations A)
    (hJ : J.rlp = fibrations A) (C : EnrichedCat.{w, u, w} V) :
    letI := h.enrichedModel
    let p := (MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
      (initial.to C)).p
    IsCofibrant (MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
      (initial.to C)).Z ∧ (restrictionLocalization (A := A) p).IsEquivalence := by
  let := h.enrichedModel
  let fac := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to C)
  have hp : enrichedWeakEquivalences V fac.p := h.enrichedModel_weakEquivalences ▸ fac.hp.2
  refine ⟨?_, restrictionLocalization_isEquivalence T S h hT I J hI hJ fac.p hp⟩
  rw [isCofibrant_iff, show initial.to fac.Z = fac.i from initial.hom_ext _ _, cofibration_iff]
  exact fac.hi

end Swap

section KanQuillen

open scoped SimplicialSelfEnrichment

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

/-- Simplicial sets with the Kan–Quillen model structure as base and as coefficients: restriction
along the exchange of the two objects of the walking isomorphism induces an equivalence of the
localized diagram categories. -/
example : (restrictionLocalization (A := SSet.{u}) (exchange SSet.{u})).IsEquivalence := by
  have := isExcellentModelCategory_kan.{u}.isLocallyPresentable
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  have hJ : SSet.modelCategoryQuillen.J.rlp = fibrations SSet.{u} :=
    SSet.modelCategoryQuillen.fibrations_eq.symm
  have : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorLeft X) :=
    fun X ↦ have := isExcellentModelCategory_kan.preservesColimits_tensorLeft X; inferInstance
  have : ∀ X : SSet.{u}, PreservesColimit (Functor.empty.{0} SSet.{u}) (tensorRight X) :=
    fun X ↦ have := isExcellentModelCategory_kan.preservesColimits_tensorRight X; inferInstance
  exact restrictionLocalization_isEquivalence simplicialEnrichedTensors
    simplicialEnrichedCotensors isExcellentModelCategory_kan
    simplicialEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I
    SSet.modelCategoryQuillen.J hI hJ (exchange SSet.{u}) exchange_enrichedWeakEquivalence

end KanQuillen

end

end HigherToposTheory.Examples.RestrictionQuillenEquivalence
