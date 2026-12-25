module

import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses
import HigherToposTheory.Chapter3.EnrichedModel.DiagramClasses
import HigherToposTheory.Chapter1.KanModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Spans in the path category, and the diagram chunk statements over Kan complexes

The category of spans of Notation A.3.4.7 for `V = A = Type`, with the self-enrichment
of `Type`. A map of spans from `ℕ ← ℕ → ℕ` (legs `id` and `succ`) to itself is a triple
of maps commuting with both legs. Shifting every object by two is such a map, and the
three projections recover it. Shifting only the apex is not.

Lemma A.3.4.10, Corollary A.3.4.11 and Proposition A.3.4.12 are then instantiated for the
Kan–Quillen model structure on simplicial sets, with Theorem A.3.4.8, the "if" direction of
Theorem A.3.2.24 (1) and Lemma A.3.4.15 as the named hypotheses of the general statements.
Corollary A.3.4.11 is applied to the inclusion `V° → U°` of nested full subcategories, which is
the identity on mapping spaces but in general not surjective on objects.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed TypeCat HomotopicalAlgebra
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.DiagramChunks

noncomputable section

section Spans

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The span `ℕ ← ℕ → ℕ` with legs `id` and `succ`. -/
def succSpan : ChunkSpan (Type) where
  apex := ℕ
  left := ℕ
  right := ℕ
  l := 𝟙 ℕ
  r := ↾Nat.succ

/-- The shift by `k`, as a global element of the enriched hom `ℕ ⟶[Type] ℕ`. -/
def shift (k : ℕ) : PUnit.{1} ⟶ EnrichedCategory.Hom (V := Type) (ℕ : Type) (ℕ : Type) :=
  ↾fun _ ↦ (MonoidalClosed.curry' (↾fun n : ℕ ↦ n + k) : PUnit ⟶ (ihom ℕ).obj ℕ) PUnit.unit

/-- The shift by two on all three objects is a map of spans. -/
def shiftHom : PUnit.{1} ⟶ ChunkSpan.Hom (Type) succSpan succSpan :=
  ChunkSpan.homLift (shift 2) (shift 2) (shift 2) (by
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    ext ⟨⟩
    rfl) (by
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    ext ⟨⟩
    rfl)

/-- The projections recover the three components. -/
example : shiftHom ≫ ChunkSpan.apexMap (Type) succSpan succSpan = shift 2 :=
  ChunkSpan.homLift_apex ..

example : shiftHom ≫ ChunkSpan.leftMap (Type) succSpan succSpan = shift 2 :=
  ChunkSpan.homLift_left ..

example : shiftHom ≫ ChunkSpan.rightMap (Type) succSpan succSpan = shift 2 :=
  ChunkSpan.homLift_right ..

/-- Shifting the apex by two and the right end by zero is not compatible with the
leg `succ`, so it does not define a map of spans. -/
example : shift 2 ≫ eHomWhiskerLeft (Type) (ℕ : Type) (↾Nat.succ : ℕ ⟶ ℕ) ≠
    shift 0 ≫ eHomWhiskerRight (Type) (↾Nat.succ : ℕ ⟶ ℕ) (ℕ : Type) := by
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  intro h
  have h' := congrArg (fun f : PUnit.{1} ⟶ (ihom ℕ).obj ℕ ↦ f PUnit.unit) h
  dsimp [shift] at h'
  have h'' := congrArg (fun g ↦ (MonoidalClosed.uncurry' (↾fun _ ↦ g) : ℕ ⟶ ℕ) 0) h'
  exact absurd (h'' : (3 : ℕ) = 1) (by decide)

end Spans

section Kan

attribute [local instance] kanQuillenModelCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

/-- Lemma A.3.4.10 for simplicially enriched categories over Kan complexes. -/
example (h8 : PathObjectTheorem.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    (h24 : LocallyFibrantIsFibrant SSet.{0} isExcellentModelCategory_kan)
    {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0}) [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)]
    (hP : IsProjectiveModel SSet.{0} C A)
    (hC : letI := isExcellentModelCategory_kan.{0}.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{0} U.FullSubcategory] (hU : IsDiagramChunk SSet.{0} C U)
    (f f' : EnrichedFunctor SSet.{0} C (bifibrantPart U).FullSubcategory) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0})).Q.map (shrinkTarget f) =
        (weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0})).Q.map (shrinkTarget f') ↔
      Nonempty ((weakEquivalences (EnrichedFunctorCategory SSet.{0} C A)).Q.obj
          (underlyingDiagram SSet.{0} f) ≅
        (weakEquivalences (EnrichedFunctorCategory SSet.{0} C A)).Q.obj
          (underlyingDiagram SSet.{0} f')) :=
  localized_eq_iff_diagram_iso isExcellentModelCategory_kan h8 h24 hA hAe C hP hC U hU f f'

/-- Corollary A.3.4.11 for simplicially enriched categories over Kan complexes. -/
example (h8 : PathObjectTheorem.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    (h24 : LocallyFibrantIsFibrant SSet.{0} isExcellentModelCategory_kan)
    (hChunk : ChunkEnlargement SSet.{0})
    (h15 : DiagramChunkEnlargement.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    {C C' : EnrichedCat.{0, 1, 0} SSet.{0}} (f : C ⟶ C')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) (D : EnrichedCat.{0, 1, 0} SSet.{0})
    (g : letI := isExcellentModelCategory_kan.{0}.enrichedModel
      (toHoEnrichedCat SSet.{0}).obj D ⟶ (toHoEnrichedCat SSet.{0}).obj C') :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (∃ φ, φ ≫ (toHoEnrichedCat SSet.{0}).map f = g) ↔
      (inducedHoFunctor isExcellentModelCategory_kan.enrichedModel_weakEquivalences
        g).essImage ≤ (forgetHo f).essImage :=
  (fullyFaithful_classes isExcellentModelCategory_kan h8 h24 hChunk h15 f hf D).2 g

/-- The inclusion `V° → U°` of nested full subcategories is the identity on mapping spaces, so
by Corollary A.3.4.11 composition with it is injective on maps out of any `D` in `hCat_Δ`. -/
example (h8 : PathObjectTheorem.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    (h24 : LocallyFibrantIsFibrant SSet.{0} isExcellentModelCategory_kan)
    (hChunk : ChunkEnlargement SSet.{0})
    (h15 : DiagramChunkEnlargement.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    {U V : ObjectProperty A} [Small.{0} U.FullSubcategory] [Small.{0} V.FullSubcategory]
    (h : V ≤ U) (D : EnrichedCat.{0, 1, 0} SSet.{0}) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat SSet.{0}).obj D ⟶
        (toHoEnrichedCat SSet.{0}).obj (smallModel SSet.{0} (bifibrantPart V).FullSubcategory) ↦
      φ ≫ (toHoEnrichedCat SSet.{0}).map (smallMap (bifibrantInclusion SSet.{0} h))) :=
  (fullyFaithful_classes isExcellentModelCategory_kan h8 h24 hChunk h15 _
    (smallMap_bifibrantInclusion_map_weakEquivalence h) D).1

/-- Proposition A.3.4.12 for cofibrant simplicial categories over Kan complexes, with the named
inputs of Lemma A.3.4.10 and Lemma A.3.4.15: `π₀ A^C ≃ Hom_{hCat_Δ}(C, A°)`. -/
example (h8 : PathObjectTheorem.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    (h24 : LocallyFibrantIsFibrant SSet.{0} isExcellentModelCategory_kan)
    (h15 : DiagramChunkEnlargement.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0})
    [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)] (hP : IsProjectiveModel SSet.{0} C A)
    (hC : letI := isExcellentModelCategory_kan.{0}.enrichedModel; IsCofibrant C) :
    Nonempty (DiagramClasses SSet.{0} C A ≃
      BifibrantHom SSet.{0} isExcellentModelCategory_kan C A) :=
  ⟨(exists_diagramClasses_equiv isExcellentModelCategory_kan hA hAe C hP h8 h24 h15 hC).choose⟩

end Kan

end

end HigherToposTheory.Examples.DiagramChunks
