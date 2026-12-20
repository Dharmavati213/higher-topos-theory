module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter2.CovariantSimplicialModel

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# The simplicial structure of the contravariant model category

The simplicial enrichment, tensor and cotensor are those of the original
slice. The actual pushout-product reverses to the covariant pushout-product,
since reversal preserves products and pushouts. Geometric equivalences of
simplicial sets are invariant under reversal.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open scoped CategoryTheory.Prod SimplicialUnstraightening

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

/-- Reversing the actual slice pushout-product gives the pushout-product of
the two reversed maps. Its source comparison is the canonical comparison
of the pushouts and its target comparison is the identity on the product. -/
def overOpSliceSimplicialPushoutProductIso {A B : Over S} {K L : SSet.{u}}
    (f : A ⟶ B) (g : K ⟶ L) :
    Arrow.mk ((overOpFunctor S).map (sliceSimplicialPushoutProduct f g)) ≅
      Arrow.mk (sliceSimplicialPushoutProduct ((overOpFunctor S).map f) (SSet.opFunctor.map g)) := by
  let op := SSet.opFunctor.{u}
  let : op.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let f' := (overOpFunctor S).map f
  let q := sliceTensorPushoutSquare f g
  let q' := sliceTensorPushoutSquare f' (op.map g)
  have hp : IsPushout (op.map f.left ▷ K.op) (A.left.op ◁ op.map g)
      (op.map q.inl) (op.map q.inr) :=
    q.isPushout.map op
  let e := hp.isoPushout
  have hι : e.hom ≫ q'.ι = op.map q.ι := by
    apply hp.hom_ext
    · exact Eq.trans (hp.inl_isoPushout_hom_assoc q'.ι) (Eq.trans q'.inl_ι
        (Eq.trans ((congrArg op.map q.inl_ι).symm) (op.map_comp _ _)))
    · exact Eq.trans (hp.inr_isoPushout_hom_assoc q'.ι) (Eq.trans q'.inr_ι
        (Eq.trans ((congrArg op.map q.inr_ι).symm) (op.map_comp _ _)))
  let T := ((sliceSimplicialTensor S L).obj B).hom
  let T' := ((sliceSimplicialTensor S.op L.op).obj ((overOpFunctor S).obj B)).hom
  have hT : T' = op.map T := rfl
  refine Arrow.isoMk (Over.isoMk e ?_) (Over.isoMk (Iso.refl _) ?_) ?_
  · change e.hom ≫ q'.ι ≫ T' = op.map (q.ι ≫ T)
    exact Eq.trans (Category.assoc e.hom q'.ι T').symm
      (Eq.trans (congrArg (· ≫ T') hι)
        (Eq.trans (congrArg (op.map q.ι ≫ ·) hT) (op.map_comp q.ι T).symm))
  · change 𝟙 _ ≫ T' = op.map T
    rw [Category.id_comp, hT]
  · apply Over.OverMorphism.ext
    change e.hom ≫ q'.ι = op.map q.ι ≫ 𝟙 _
    rw [Category.comp_id, hι]

/-- The pushout-product axiom for the contravariant classes, using the same
slice tensor and simplicial monomorphisms as in the covariant case. -/
theorem contravariantCofibrations_sliceSimplicialPushoutProduct {A B : Over S} {K L : SSet.{u}}
    (f : A ⟶ B) (g : K ⟶ L) (hf : contravariantCofibrations S f) (hg : Mono g) :
    contravariantCofibrations S (sliceSimplicialPushoutProduct f g) ∧
      ((contravariantHEquivalences S f ∨ simplicialGeometricWeakEquivalences g) →
        contravariantHEquivalences S (sliceSimplicialPushoutProduct f g)) := by
  let : Mono f.left := (contravariantCofibrations_iff f).1 hf
  let : Mono g := hg
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  refine ⟨(contravariantCofibrations_iff _).2 (SSet.mono_pushoutProduct (sliceTensorPushoutSquare f g)), ?_⟩
  have hop := covariantCofibrations_sliceSimplicialPushoutProduct ((overOpFunctor S).map f)
    (SSet.opFunctor.map g) ((contravariantCofibrations_iff_op f).1 hf)
    ((SSet.opFunctor.mono_map_iff_mono g).2 hg)
  intro h
  have hw := hop.2 (h.imp ((contravariantHEquivalences_iff f).1)
    ((simplicialGeometricWeakEquivalences_opFunctor_map_iff g).2))
  rw [contravariantHEquivalences_iff, covariantHEquivalences_eq_inverseImage S.op]
  rw [covariantHEquivalences_eq_inverseImage S.op] at hw
  exact (MorphismProperty.arrow_mk_iso_iff
    (SSet.categoricalEquivalences.inverseImage (simplicialRelativeLeftConeFunctor S.op))
    (overOpSliceSimplicialPushoutProductIso f g)).2 hw

open HomotopicalAlgebra in
/-- The dual of HTT Proposition 2.1.4.8. The contravariant model category has
the actual simplicial enrichment, tensor and cotensor of the original slice,
and its pushout-product obeys both trivial cofibration clauses. -/
theorem exists_contravariantSimplicialModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (Over S), letI := M
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      (∀ K : SSet.{u}, Nonempty (sliceSimplicialTensor S K ⊣ sliceSimplicialCotensor S K)) ∧
      (∀ (A B : Over S) (K : SSet.{u}),
        (∃ i : ((sliceSimplicialTensor S K).obj A ⟶[SSet.{u}] B) ≅ (ihom K).obj (A ⟶[SSet.{u}] B),
          i.hom = (ihom.adjunction K).homEquiv _ _ ((sliceSimplicialTensorEnrichedUnit A K ⊗ₘ 𝟙 _) ≫
            EnrichedCategory.comp A ((sliceSimplicialTensor S K).obj A) B)) ∧
        (∃ i : (A ⟶[SSet.{u}] (sliceSimplicialCotensor S K).obj B) ≅ (ihom K).obj (A ⟶[SSet.{u}] B),
          i.hom = (sliceSimplicialProductAdjunction K).homEquiv _ _
            ((𝟙 _ ⊗ₘ sliceSimplicialCotensorEnrichedCounit B K) ≫
              EnrichedCategory.comp A ((sliceSimplicialCotensor S K).obj B) B))) ∧
      (∀ K : SSet.{u}, (Prod.sectL (Over S) K ⋙ sliceSimplicialTensorBifunctor S).IsLeftAdjoint) ∧
      (∀ A : Over S, PreservesColimits
        (Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S)) ∧
      ∀ ⦃A B : Over S⦄ ⦃K L : SSet.{u}⦄ (f : A ⟶ B) (g : K ⟶ L),
        cofibrations (Over S) f → Mono g →
          cofibrations (Over S) (sliceSimplicialPushoutProduct f g) ∧
          ((trivialCofibrations (Over S) f ∨ SSet.anodyneExtensions g) →
            trivialCofibrations (Over S) (sliceSimplicialPushoutProduct f g)) := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
  let := M
  refine ⟨M, hC, hW, hF, fun K ↦ ⟨sliceSimplicialTensorCotensorAdjunction S K⟩,
    fun A B K ↦ ⟨⟨sliceSimplicialTensorEnrichedHomIso A B K,
      sliceSimplicialTensorEnrichedHomIso_hom_eq A B K⟩,
      ⟨sliceSimplicialCotensorEnrichedHomIso A B K, sliceSimplicialCotensorEnrichedHomIso_hom_eq A B K⟩⟩,
    isLeftAdjoint_sliceSimplicialTensorObj, preservesColimits_sliceSimplicialTensorParameter, ?_⟩
  intro A B K L f g hf hg
  rw [hC] at hf ⊢
  rw [trivialCofibrations, hC, hW]
  obtain ⟨hc, hw⟩ := contravariantCofibrations_sliceSimplicialPushoutProduct f g hf hg
  refine ⟨hc, ?_⟩
  rintro (h | h)
  · exact ⟨hc, hw (Or.inl h.2)⟩
  · exact ⟨hc, hw (Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences g).1 h).2)⟩

end

end HigherToposTheory
