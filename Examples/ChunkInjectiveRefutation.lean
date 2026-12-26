module

import HigherToposTheory.Chapter4.ChunkInjectiveRefutation
import HigherToposTheory.Chapter4.DiagramModelStructureComparison

/-!
# Positive and negative witnesses for HTT Remark 4.2.4.5 on `(FolkCat, BF)`

This file exercises both the preserved positive theorems in
`HigherToposTheory/Chapter4/DiagramModelStructureComparison.lean` and the formal refutation of
the printed `C`-chunk claim in `HigherToposTheory/Chapter4/ChunkInjectiveRefutation.lean` on the
same combinatorial simplicial model category `FolkCat` and non-discrete index `C_BF = BF`
(`F = FreeGroup ℕ`):

1. **Ambient positive witness (`W = FolkCat`)**: using
   `exists_nerve_equivalence_projective_injective` and
   `categoricalEquivalences_comparison_projective_iff_injective`, the projective and injective
   bifibrant diagram nerves for `FolkCat^{BF}` are categorically equivalent compatibly with
   evaluation along `s_BF : S_BF ⟶ N(C_BF)`, and both comparison maps are categorical equivalences.
2. **Both-replacement positive witness (`equivBC2`)**: enlarging `countableBC2` to the
   weak-equivalence-saturated full subcategory `equivBC2` of small categories equivalent to `BC₂`
   supplies both projective cofibrant replacements and injective fibrant replacements, so
   `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective` applies and the
   projective and injective comparison maps agree.
3. **Printed `C`-chunk refutation (`countableBC2`, Hub #3965)**: restricting to the literal
   `C_BF`-chunk `countableBC2` of countable groupoids equivalent to `BC₂` (`isDiagramChunk_countableBC2`),
   the projective comparison map `chunkEvaluationMap` **is** a categorical equivalence
   (`categoricalEquivalences_projectiveChunkEvaluationMap`) with nonempty domain
   (`projectiveChunkNerve_nonempty`), whereas the injective bifibrant chunk nerve is empty
   (`injectiveChunkNerve_isEmpty`, via `no_injectiveFibrant_in_countableBC2`), so the injective
   comparison map is **not** a categorical equivalence
   (`not_categoricalEquivalences_injectiveChunkEvaluationMap`) and no categorical equivalence
   exists between the two bifibrant chunk nerves
   (`not_exists_categoricalEquivalence_projective_injective_chunk`), refuting both universal forms
   of printed HTT Remark 4.2.4.5 (`not_printedRemark4245ComparisonStatement`,
   `not_printedRemark4245NerveEquivalenceStatement`).
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra SSet
open HigherToposTheory.ChunkInjectiveRefutation
open HigherToposTheory.JoyalBergner
open HigherToposTheory.SplitUniverseQuillen HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

namespace HigherToposTheoryExamples.ChunkInjectiveRefutation

noncomputable section

/-- The weak-equivalence-saturated full subcategory of `FolkCat` consisting of all small
categories equivalent to `BC₂` (without the countability restriction of `countableBC2`). -/
private def equivBC2 : ObjectProperty FolkCat :=
  fun X ↦ Nonempty (X.Carrier ≌ BC2)

/-- Positive ambient witness: on `(FolkCat, C_BF)`, where `C_BF = BF` is non-discrete,
the projective and injective bifibrant ambient diagram nerves are categorically equivalent
compatibly with evaluation along `s_BF`, and the projective/injective comparison maps agree. -/
example :
    ∃ (P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat))
      (hP : IsProjectiveDiagramModel C_BF FolkCat P)
      (hI : IsInjectiveDiagramModel C_BF FolkCat I),
      (∃ f : SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor P))) ⟶
          SimplicialNerve (ForgetEnrichment SSet.{0} (FullSubcategory (BifibrantFor I))),
        SSet.categoricalEquivalences f ∧
        AreHomotopic
          (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
            folk_isCombinatorialModelCategory) s_BF)
          (f ≫ evaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
            folk_isCombinatorialModelCategory) s_BF)) ∧
      (SSet.categoricalEquivalences
          (evaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
            folk_isCombinatorialModelCategory) s_BF) ↔
        SSet.categoricalEquivalences
          (evaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
            folk_isCombinatorialModelCategory) s_BF)) := by
  obtain ⟨P, I, hP, hI⟩ := exists_projective_injective_diagramModels C_BF
    folk_isSimplicialModelCategory folk_isCombinatorialModelCategory
  obtain ⟨f, hf, hHom⟩ := exists_nerve_equivalence_projective_injective
    folk_isSimplicialModelCategory folk_isCombinatorialModelCategory hP hI
  exact ⟨P, I, hP, hI, ⟨f, hf, hHom s_BF⟩,
    categoricalEquivalences_comparison_projective_iff_injective
      folk_isSimplicialModelCategory folk_isCombinatorialModelCategory hP hI u_BF⟩

/-- Positive both-replacement witness: removing countability from `countableBC2` yields the
saturated subcategory `equivBC2`, which contains `folkBC2` and satisfies both replacement
hypotheses of `categoricalEquivalences_chunkEvaluationMap_projective_iff_injective`. -/
example {P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat)}
    (hP : IsProjectiveDiagramModel C_BF FolkCat P)
    (hI : IsInjectiveDiagramModel C_BF FolkCat I) :
    equivBC2 folkBC2 ∧
      (SSet.categoricalEquivalences
          (chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
            folk_isCombinatorialModelCategory) equivBC2 s_BF) ↔
        SSet.categoricalEquivalences
          (chunkEvaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
            folk_isCombinatorialModelCategory) equivBC2 s_BF)) := by
  have sat {X Y : FolkCat} (t : X ⟶ Y) (ht : weakEquivalences FolkCat t) :
      equivBC2 X ↔ equivBC2 Y := by
    have : t.IsEquivalence := (folkWeakEquivalences_iff t).1 ht
    exact ⟨fun ⟨e⟩ ↦ ⟨t.asEquivalence.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨t.asEquivalence.trans e⟩⟩
  refine ⟨countableBC2_folkBC2.2,
    categoricalEquivalences_chunkEvaluationMap_projective_iff_injective
      folk_isSimplicialModelCategory folk_isCombinatorialModelCategory hP hI
      (hasCofibrantReplacementsIn_of_weakEquivalence P fun F G t ht hG c ↦
        (sat _ ((hP.weakEquivalences_eq ▸ ht :) c)).2 (hG c))
      (hasFibrantReplacementsIn_of_weakEquivalence I fun F G t ht hF c ↦
        (sat _ ((hI.weakEquivalences_eq ▸ ht :) c)).1 (hF c))
      s_BF⟩

/-- Negative control / refutation witness (Hub #3965): for the literal `C_BF`-chunk
`countableBC2` of countable groupoids equivalent to `BC₂`, the projective comparison map
`chunkEvaluationMap` is a categorical equivalence on a nonempty domain, whereas the injective
bifibrant chunk nerve is empty, the injective comparison map is not a categorical equivalence,
and no categorical equivalence exists between the two bifibrant chunk nerves in either
direction. -/
example :
    (¬ PrintedRemark4245ComparisonStatement) ∧
    (¬ PrintedRemark4245NerveEquivalenceStatement) ∧
    ∃ (P I : ModelCategory (EnrichedFunctorCategory SSet.{0} C_BF FolkCat))
      (hP : IsProjectiveDiagramModel C_BF FolkCat P)
      (hI : IsInjectiveDiagramModel C_BF FolkCat I),
      (letI := kanQuillenModelCategory.{0}; letI := P
        EnrichedModel.IsDiagramChunk SSet.{0} C_BF countableBC2) ∧
      bergnerWeakEquivalences u_BF ∧
      Nonempty ((SimplicialNerve (ForgetEnrichment SSet.{0}
        (FullSubcategory fun F : EnrichedFunctorCategory SSet.{0} C_BF FolkCat ↦
          BifibrantFor P F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c)))) _⦋0⦌) ∧
      IsEmpty ((SimplicialNerve (ForgetEnrichment SSet.{0}
        (FullSubcategory fun F : EnrichedFunctorCategory SSet.{0} C_BF FolkCat ↦
          BifibrantFor I F ∧ ∀ c, countableBC2 (F.toEnrichedFunctor.obj c)))) _⦋0⦌) ∧
      SSet.categoricalEquivalences
        (chunkEvaluationMap (hP.bifibrantFor_obj folk_isSimplicialModelCategory
          folk_isCombinatorialModelCategory) countableBC2 s_BF) ∧
      ¬ SSet.categoricalEquivalences
        (chunkEvaluationMap (hI.bifibrantFor_obj folk_isSimplicialModelCategory
          folk_isCombinatorialModelCategory) countableBC2 s_BF) := by
  obtain ⟨P, I, hP, hI, hChunk, hu, hProj, hNotInj, _⟩ :=
    exists_counterexample_printedRemark4245
  exact ⟨not_printedRemark4245ComparisonStatement,
    not_printedRemark4245NerveEquivalenceStatement,
    P, I, hP, hI, hChunk, hu,
    projectiveChunkNerve_nonempty hP,
    injectiveChunkNerve_isEmpty hI,
    hProj, hNotInj⟩

end

end HigherToposTheoryExamples.ChunkInjectiveRefutation
