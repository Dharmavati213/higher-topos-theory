module

public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientQuillenChain
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-!
# The weighted Quillen span on the original models

HTT §1.2.15 permits enlarging the ambient universe. The zigzag in
Remark A.3.7.7 can have a middle model in the projective presheaf universe
while both endpoint carriers and their simplicial enrichments stay fixed.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.EnrichedPresheafWeightedRealization HigherToposTheory.PresheafModels
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped SimplicialSelfEnrichment

namespace HigherToposTheory

noncomputable section

universe u v w s a b

namespace SimplicialModelCat

/-- A simplicial Quillen equivalence with separately sized source and target
object types. Both functors act on the simplicial Homs in the original universe. -/
structure QuillenEquivalence (P : SimplicialModelCat.{u, s}) (A : SimplicialModelCat.{u, v}) where
  /-- The enriched left adjoint. -/
  left : EnrichedFunctor SSet.{u} P.carrier A.carrier
  /-- The enriched right adjoint. -/
  right : EnrichedFunctor SSet.{u} A.carrier P.carrier
  /-- The adjunction on the underlying ordinary categories. -/
  adjunction : left.forget ⊣ right.forget
  /-- The enriched counit and its invertible Hom mate. -/
  enrichedAdjunction : ObjectPresentation.Adjunction left right
  /-- Preservation of cofibrations and trivial cofibrations. -/
  quillen : IsQuillenAdjunction adjunction
  /-- The derived left adjoint is an equivalence. -/
  derivedEquivalence : quillen.leftDerived.IsEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- A mixed-size span into two endpoints at one object level recovers an
equivalence of the original bifibrant nerves at their own simplicial level. -/
theorem exists_categoricalEquivalence_of_quillenSpan {P : SimplicialModelCat.{u, s}}
    {A B : SimplicialModelCat.{u, v}} (qA : QuillenEquivalence P A) (qB : QuillenEquivalence P B) :
    ∃ e : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences e := by
  let P' := P.liftObjects.{u, s, max s v}
  let A' := A.liftObjects.{u, v, max s v}
  let B' := B.liftObjects.{u, v, max s v}
  have hA : P'.IsQuillenEquivalentTo A' :=
    isQuillenEquivalentTo_liftObjects.{u, s, v, 0} qA.quillen qA.enrichedAdjunction qA.derivedEquivalence
  have hB : P'.IsQuillenEquivalentTo B' :=
    isQuillenEquivalentTo_liftObjects.{u, s, v, 0} qB.quillen qB.enrichedAdjunction qB.derivedEquivalence
  obtain ⟨e, he⟩ := exists_categoricalEquivalence_of_liftObjects_isJoinedTo.{u, v, v, s}
    (.trans A' P' B' (.symm P' A' hA.isJoinedTo) hB.isJoinedTo)
  let ff := fullyFaithfulSSetULift.{max u v, max u v s}
  let f := ff.preimage e
  refine ⟨f, (categoricalEquivalences_uliftFunctor_map_iff f).1 ?_⟩
  rwa [ff.map_preimage]

end SimplicialModelCat

namespace ProjectiveYoneda

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false in
/-- The common weighted localization yields an actual span with the original
models as endpoints, even when their shared object universe is arbitrary.
The middle carrier is a category of strict presheaves at level `u + 1`. -/
theorem exists_originalQuillenSpan_of_categoricalEquivalence
    {M N : Type v} [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    {e : (SimplicialModelCat.ofEnrichedOrdinaryModel M hM).bifibrantNerve ⟶
      (SimplicialModelCat.ofEnrichedOrdinaryModel N hN).bifibrantNerve} (he : categoricalEquivalences e) :
    ∃ (K : SSet.{u}) (P : SimplicialModelCat.{u, u + 1}),
      P.carrier = EnrichedPresheaf SSet.{u} (realizationSingularCategory K) ∧
      Nonempty (P.QuillenEquivalence (SimplicialModelCat.ofEnrichedOrdinaryModel M hM)) ∧
      Nonempty (P.QuillenEquivalence (SimplicialModelCat.ofEnrichedOrdinaryModel N hN)) := by
  let : ModelCategory (ForgetEnrichment SSet.{u} M) :=
    ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
  let : ModelCategory (ForgetEnrichment SSet.{u} N) :=
    ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  have he' := categoricalEquivalences_uliftFunctor_map.{max u v, max (u + 1) v} he
  obtain ⟨K, _, TM, SM, TN, SN, gM, gN, _, _, _, _, loc, _, _, _, _, hLoc, _, qM, qN, hqM, hqN, _⟩ :=
    exists_ambientCommonWeightedLocalization_of_equivalence (M := M) (N := N)
      hM hN hCombM hCombN he'
  let Pr := EnrichedPresheaf SSet.{u} (realizationSingularCategory K)
  let : ModelCategory Pr := (strictPresheafModel (realizationSingularCategory K)).model
  let : ModelCategory (ForgetEnrichment SSet.{u} Pr) := transportModelToForgetEnrichment Pr
  let P : SimplicialModelCat.{u, u + 1} :=
    { carrier := Pr
      model := loc.model
      isSimplicial := hLoc }
  let FM : EnrichedFunctor SSet.{u} P.carrier M := realizationEnriched TM gM SM
  let GM : EnrichedFunctor SSet.{u} M P.carrier := coefficientEnriched gM
  let FN : EnrichedFunctor SSet.{u} P.carrier N := realizationEnriched TN gN SN
  let GN : EnrichedFunctor SSet.{u} N P.carrier := coefficientEnriched gN
  exact ⟨K, P, rfl,
    ⟨⟨FM, GM, realizationAdjunctionOnForgetEnrichment K TM SM gM,
      realizationObjectAdjunction TM gM SM, qM, hqM⟩⟩,
    ⟨⟨FN, GN, realizationAdjunctionOnForgetEnrichment K TN SN gN,
      realizationObjectAdjunction TN gN SN, qN, hqN⟩⟩⟩

end ProjectiveYoneda

end

end HigherToposTheory
