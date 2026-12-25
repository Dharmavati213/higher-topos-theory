module

public import HigherToposTheory.Chapter4.KanEvaluationClasses
public import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalizationReduction
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedQuillenEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses

/-!
# HTT Lemma A.3.5.14 over Kan complexes

[HTT Lemma A.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896, for the excellent model category of Kan complexes.

By `weakEquivalence_tensorLocalizationMap_iff` it suffices to show, for every small simplicial
category `A`, that composition with `C ⊗ D → C[W⁻¹] ⊗ D` is an injection
`Hom_{hCat_Δ}(C[W⁻¹] ⊗ D, A) → Hom_{hCat_Δ}(C ⊗ D, A)` onto the maps inverting `W'`
(`TensorLocalizationTest`). We follow the printed chain of bijections
`Hom(C[W⁻¹] ⊗ D, A°) ≃ Hom(C[W⁻¹], (A^D)°) ≃ Hom^W(C, (A^D)°) ≃ Hom^{W'}(C ⊗ D, A°)`.

* Lemma A.3.4.6 and Lemma A.3.4.15 embed `A` in the fibrant-cofibrant part `V°` of a chunk `V` of
  a combinatorial simplicial model category `B` (`exists_chunkEmbedding`); by Corollary
  A.3.4.11 (`fullyFaithful_classes`) maps to `A` are the maps to `B°` whose induced functor
  has essential image in that of `A`.
* `Hom_{hCat_Δ}(-, B°)` is `BifibrantHom`. Proposition A.3.5.5 holds for it
  (`bifibrantHom_precomp_localization_injective`, `bifibrantHom_precomp_localization_exists`).
* Proposition A.3.4.13 (`bijective_compEvaluation_kan`) identifies maps `X → (B^D)°` with maps
  `D × X → B°`; the swap `X ⊗ D ≅ D × X` is `tensorSwapIso`.
* Every object of `h(C[W⁻¹])` comes from `hC` (`essSurj_forgetHo_toEnrichedLocalization`), so the
  essential image condition of Corollary A.3.4.11 passes from `C ⊗ D` to `C[W⁻¹] ⊗ D`.

* The step `Hom^W(C, (B^D)°) ≃ Hom^{W'}(C ⊗ D, B°)`, in the direction needed, is
  `evaluationReflectsInverting`: a morphism of `h(B^D)°` is invertible when all its evaluations
  are, since weak equivalences of projective diagrams are detected componentwise
  (`isIso_of_forall_evaluation`).

The results `tensorLocalizationTest_kan`, `weakEquivalence_tensorLocalizationMap_kan` and
`tensorLocalizationLemma_kan` take the inputs of Proposition A.3.5.5
(`weakEquivalence_tensorLocalizationMap_iff`) as hypotheses. For the model structure of
Proposition A.3.2.4 on simplicial categories these inputs hold: left properness and the
invertibility hypothesis come with the excellent model category of Kan complexes, and the
walking arrow is cofibrant (`isCofibrant_walkingArrow_kan`). So
`weakEquivalence_tensorLocalizationMap_sSet` and `tensorLocalizationLemma_sSet` state the lemma
for `S = sSet` with only the printed hypotheses, for an attachment of the walking arrow as in
Section A.3.5.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

universe s b w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] enrichedCategory

/-! ### Induced functors and fully faithful enriched functors -/

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- An enriched functor inducing weak equivalences on mapping objects induces a fully faithful
functor of homotopy categories. -/
def forgetHoFullyFaithful {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    (hF : ∀ x y, WeakEquivalence (F.map x y)) : (forgetHo F).FullyFaithful :=
  underlyingFullyFaithful (transport (homotopyBase V) F)
    (fun x y ↦ Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      ((weakEquivalence_iff _).1 (hF x y)))

variable [ModelCategory (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)

/-- Postcomposition with the class of an enriched functor which is fully faithful (on mapping
objects) does not change whether the induced functor carries a morphism to an isomorphism. -/
theorem isIso_inducedHoFunctor_comp_map_iff_of_map {X A A' : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj X ⟶ (toHoEnrichedCat V).obj A) (f : A ⟶ A')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) {x y : enrichedHo X} (m : x ⟶ y) :
    IsIso ((inducedHoFunctor hW (φ ≫ (toHoEnrichedCat V).map f)).map m) ↔
      IsIso ((inducedHoFunctor hW φ).map m) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hW φ ((toHoEnrichedCat V).map f)
  obtain ⟨b⟩ := inducedHoFunctor_map hW f
  have ff := forgetHoFullyFaithful f hf
  have := ff.full
  have := ff.faithful
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerLeft _ b) m, Functor.comp_map]
  exact ⟨fun _ ↦ isIso_of_reflects_iso _ (forgetHo f), fun _ ↦ inferInstance⟩

variable [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
/-- Precomposition with the class of an enriched functor `f` moves the test edge along `f`. -/
theorem isIso_inducedHoFunctor_map_comp_iff {X' X A : EnrichedCat.{w,u,w} V} (f : X' ⟶ X)
    (φ : (toHoEnrichedCat V).obj X ⟶ (toHoEnrichedCat V).obj A)
    (k : walkingArrow (𝟙_ V) ⟶ X') :
    IsIso ((inducedHoFunctor hW ((toHoEnrichedCat V).map f ≫ φ)).map
        (localizedClassifiedEdge k)) ↔
      IsIso ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (k ≫ f))) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hW ((toHoEnrichedCat V).map f) φ
  obtain ⟨b⟩ := inducedHoFunctor_map hW f
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerRight b _), Functor.comp_map,
    localizedClassifiedEdge_comp]

end General

open SimplicialCategoryProduct EnrichedChunk
open scoped EnrichedChunk

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

local instance : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}

local instance : HasLimitsOfSize.{0, 0} SSet.{s} :=
  isExcellentModelCategory_kan.{s}.hasLimitsOfSize₀

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft X
  preservesColimitsOfSize_shrink _

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight X
  preservesColimitsOfSize_shrink _

local instance : ModelCategory SmallSimplicialCategory.{s} :=
  isExcellentModelCategory_kan.{s}.enrichedModel

local notation "L" => toHoEnrichedCat SSet
local notation "hK" => isExcellentModelCategory_kan
local notation "hWK" => isExcellentModelCategory_kan.enrichedModel_weakEquivalences

/-! ### Swapping the factors of `X ⊗ D` -/

section Swap

variable (X D : SmallSimplicialCategory.{s})

/-- `X ⊗ D ⟶ D × X`, swapping the factors. -/
def tensorSwap : tensorObj X D ⟶ obj D X where
  obj p := (p.2, p.1)
  map p q := (β_ _ _).hom
  map_id p := by
    apply SSet.hom_ext; intro n; ext x; rfl
  map_comp p q r := by
    apply SSet.hom_ext; intro n; ext x; rfl

/-- `D × X ⟶ X ⊗ D`, swapping the factors. -/
def tensorSwapInv : obj D X ⟶ tensorObj X D where
  obj p := ⟨p.2, p.1⟩
  map p q := (β_ _ _).hom
  map_id p := by
    apply SSet.hom_ext; intro n; ext x; rfl
  map_comp p q r := by
    apply SSet.hom_ext; intro n; ext x; rfl

@[reassoc (attr := simp)]
theorem tensorSwap_tensorSwapInv : tensorSwap X D ≫ tensorSwapInv X D = 𝟙 _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    apply SSet.hom_ext; intro n; ext x; rfl

@[reassoc (attr := simp)]
theorem tensorSwapInv_tensorSwap : tensorSwapInv X D ≫ tensorSwap X D = 𝟙 _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    apply SSet.hom_ext; intro n; ext x; rfl

/-- The swap `X ⊗ D ≅ D × X`. -/
@[simps]
def tensorSwapIso : tensorObj X D ≅ obj D X where
  hom := tensorSwap X D
  inv := tensorSwapInv X D

variable {X D} in
@[reassoc]
theorem tensorMap_tensorSwap {X' : SmallSimplicialCategory.{s}} (F : X ⟶ X') :
    tensorMap F (𝟙 D) ≫ tensorSwap X' D = tensorSwap X D ≫ SimplicialCategoryProduct.map (𝟙 D) F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    apply SSet.hom_ext; intro n; ext x; rfl

end Swap

/-! ### `Hom_{hCat_Δ}(-, B°)` and Proposition A.3.5.5 -/

section Chunks

variable {B : Type b} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]

theorem smallMap_bifibrantInclusion_comp {U U' U'' : ObjectProperty B}
    [Small.{s} U.FullSubcategory] [Small.{s} U'.FullSubcategory] [Small.{s} U''.FullSubcategory]
    (h : U ≤ U') (h' : U' ≤ U'') :
    smallMap (bifibrantInclusion SSet.{s} h) ≫ smallMap (bifibrantInclusion SSet.{s} h') =
      smallMap (bifibrantInclusion SSet.{s} (h.trans h')) := by
  rw [smallMap_comp, bifibrantInclusion_comp]

variable (hB : IsCombinatorialModelCategory.{s} B) (hBe : IsEnrichedModelCategory SSet.{s} B)

include hB hBe in
/-- The identification of representatives of `Hom_{hCat_Δ}(X, B°)` is an equivalence relation:
any two chunks lie in a common chunk (Lemma A.3.4.15). -/
theorem chunkHom_rel_equivalence (X : SmallSimplicialCategory.{s}) :
    Equivalence (ChunkHom.Rel (S := SSet.{s}) (hS := hK) (C := X) (A := B)) := by
  refine ⟨fun x ↦ ⟨x.U, inferInstance, le_rfl, le_rfl, x.isChunk, rfl⟩,
    fun ⟨W, hW, hx, hy, hc, h⟩ ↦ ⟨W, hW, hy, hx, hc, h.symm⟩, ?_⟩
  rintro x y z ⟨W₁, hW₁, hx₁, hy₁, -, h₁⟩ ⟨W₂, hW₂, hy₂, hz₂, -, h₂⟩
  obtain ⟨V, hVs, hVX, hV⟩ := exists_chunk_kan hB hBe
    (Shrink.{s} W₁.FullSubcategory ⊕ Shrink.{s} W₂.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
  have h₁V : W₁ ≤ V := fun Y hY ↦ by simpa using hVX (Sum.inl (equivShrink _ ⟨Y, hY⟩))
  have h₂V : W₂ ≤ V := fun Y hY ↦ by simpa using hVX (Sum.inr (equivShrink _ ⟨Y, hY⟩))
  refine ⟨V, hVs, hx₁.trans h₁V, hz₂.trans h₂V, hV, ?_⟩
  rw [← smallMap_bifibrantInclusion_comp hx₁ h₁V, ← smallMap_bifibrantInclusion_comp hz₂ h₂V,
    Functor.map_comp, Functor.map_comp, reassoc_of% h₁, ← reassoc_of% h₂, ← Functor.map_comp,
    ← Functor.map_comp, smallMap_bifibrantInclusion_comp, smallMap_bifibrantInclusion_comp]

include hB hBe in
theorem chunkHom_rel_of_eq {X : SmallSimplicialCategory.{s}} {x y : ChunkHom SSet.{s} hK X B}
    (h : (Quot.mk _ x : BifibrantHom SSet.{s} hK X B) = Quot.mk _ y) : x.Rel y :=
  (chunkHom_rel_equivalence hB hBe X).eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- A representative `x` of a map `X → B°` inverts a family of morphisms of `X`. -/
def ChunkHom.Inverts {X : SmallSimplicialCategory.{s}} (x : ChunkHom SSet.{s} hK X B)
    {ι : Type*} (ψ : ι → (walkingArrow (𝟙_ SSet.{s}) ⟶ X)) : Prop :=
  ∀ k, IsIso ((inducedHoFunctor hWK x.hom).map (localizedClassifiedEdge (ψ k)))

theorem ChunkHom.inverts_comp_iff {X : SmallSimplicialCategory.{s}} {U W : ObjectProperty B}
    [Small.{s} U.FullSubcategory] [Small.{s} W.FullSubcategory] (hUW : U ≤ W)
    (f : (L).obj X ⟶ (L).obj (smallModel SSet.{s} (bifibrantPart U).FullSubcategory))
    {x y : enrichedHo X} (m : x ⟶ y) :
    IsIso ((inducedHoFunctor hWK (f ≫ (L).map (smallMap (bifibrantInclusion SSet.{s} hUW)))).map
      m) ↔ IsIso ((inducedHoFunctor hWK f).map m) :=
  isIso_inducedHoFunctor_comp_map_iff_of_map hWK f _
    (smallMap_bifibrantInclusion_map_weakEquivalence hUW) m

theorem ChunkHom.Rel.inverts_iff {X : SmallSimplicialCategory.{s}} {x y : ChunkHom SSet.{s} hK X B}
    (h : x.Rel y) {ι : Type*} (ψ : ι → (walkingArrow (𝟙_ SSet.{s}) ⟶ X)) :
    x.Inverts ψ ↔ y.Inverts ψ := by
  obtain ⟨W, hW, hx, hy, -, he⟩ := h
  refine forall_congr' fun k ↦ ?_
  rw [← ChunkHom.inverts_comp_iff hx, he, ChunkHom.inverts_comp_iff hy]

end Chunks

/-! ### Proposition A.3.5.5 for maps to `B°` -/

section LocalizationChunks

variable {B : Type b} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{s} B) (hBe : IsEnrichedModelCategory SSet.{s} B)
  (hProper : IsLeftProper SmallSimplicialCategory.{s})
  (hInvert : EnrichedInvertibility (V := SSet.{s}))
  {E : SmallSimplicialCategory.{s}} (i : walkingArrow (𝟙_ SSet.{s}) ⟶ E)
  (e : E ⟶ walkingIsomorphism SSet.{s}) (he : i ≫ e = walkingArrowToIsomorphism SSet.{s})
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{s} (𝟙_ SSet.{s}))]
  {C : SmallSimplicialCategory.{s}} {W : Type s} (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))

include hB hBe hProper hInvert he in
/-- HTT Proposition A.3.5.5 for `Hom_{hCat_Δ}(-, B°)`, injectivity. -/
theorem bifibrantHom_precomp_localization_injective :
    Function.Injective (BifibrantHom.precomp (B := B) ((L).map (toEnrichedLocalization i ψ))) := by
  intro a c
  induction a using Quot.ind with | mk x => ?_
  induction c using Quot.ind with | mk y => ?_
  intro h
  obtain ⟨W', hW', hx, hy, hc, h'⟩ := chunkHom_rel_of_eq hB hBe h
  refine Quot.sound ⟨W', hW', hx, hy, hc, ?_⟩
  refine enrichedLocalization_precomp_injective hWK hProper hInvert i e he ψ _ ?_
  change (L).map (toEnrichedLocalization i ψ) ≫ x.hom ≫ _ =
    (L).map (toEnrichedLocalization i ψ) ≫ y.hom ≫ _
  rw [← Category.assoc, ← Category.assoc]
  exact h'

include hProper hInvert he in
/-- HTT Proposition A.3.5.5 for `Hom_{hCat_Δ}(-, B°)`: a representative inverting the family
comes from `C[W⁻¹]`. -/
theorem bifibrantHom_precomp_localization_exists (x : ChunkHom SSet.{s} hK C B)
    (hx : x.Inverts ψ) :
    ∃ z, BifibrantHom.precomp ((L).map (toEnrichedLocalization i ψ)) z = Quot.mk _ x := by
  have hmem : x.hom ∈ Set.range (fun φ : (L).obj (enrichedLocalization i ψ) ⟶
      (L).obj (smallModel SSet.{s} (bifibrantPart x.U).FullSubcategory) ↦
        (L).map (toEnrichedLocalization i ψ) ≫ φ) := by
    rw [enrichedLocalization_precomp_range hWK hProper hInvert i e he ψ]
    exact hx
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨Quot.mk _ ⟨x.U, x.isChunk, φ⟩, ?_⟩
  obtain ⟨U, hU, hom⟩ := x
  exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) hφ)

end LocalizationChunks

/-! ### The slices of `D × X` -/

section Slices

variable {D : SmallSimplicialCategory.{s}}

/-- The slice `X ⟶ D × X`, `x ↦ (d, x)`. -/
def productSlice (X : SmallSimplicialCategory.{s}) (d : D) : X ⟶ obj D X :=
  tensorInl d ≫ tensorSwap X D

theorem productSlice_tensorSwapInv (X : SmallSimplicialCategory.{s}) (d : D) :
    productSlice X d ≫ tensorSwapInv X D = tensorInl d := by
  rw [productSlice, Category.assoc, tensorSwap_tensorSwapInv, Category.comp_id]

end Slices

/-! ### The step `Hom^W(C, (A^D)°) ≃ Hom^{W'}(C ⊗ D, A°)` -/

/-- The step of the printed proof of HTT Lemma A.3.5.14 identifying the maps
`C → (A^D)°` inverting `W` with the maps `C ⊗ D → A°` inverting `W'` (by Proposition
A.3.4.13), in the direction used here: if the composite with the evaluation, a map
`D × C → A°` of `hCat_Δ`, inverts the morphisms `(id_d, w)`, then `C → (A^D)°` inverts `W`. -/
def EvaluationReflectsInverting : Prop :=
  ∀ (B : Type (s + 1)) [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
    (hB : IsCombinatorialModelCategory.{s} B) (hBe : IsEnrichedModelCategory SSet.{s} B)
    (D : SmallSimplicialCategory.{s}) [ModelCategory (EnrichedFunctorCategory SSet.{s} D B)]
    (hP : IsProjectiveModel SSet.{s} D B) (C : SmallSimplicialCategory.{s}) (W : Type s)
    (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))
    (y : ChunkHom SSet.{s} hK C (EnrichedFunctorCategory SSet.{s} D B)),
    (compEvaluationRep hB hBe D hP y).Inverts (fun q : W × D ↦ ψ q.1 ≫ productSlice C q.2) →
      y.Inverts ψ

/-! ### Embedding a small simplicial category in a chunk -/

/-- Every small simplicial category admits an enriched functor to the fibrant-cofibrant part of
a chunk (with a small set of objects) of a combinatorial simplicial model category, inducing
weak equivalences of mapping spaces (Lemma A.3.4.6 and Lemma A.3.4.15). -/
theorem exists_chunkEmbedding (A : SmallSimplicialCategory.{s}) :
    ∃ (B : Type (s + 1)) (_ : Category.{s} B) (_ : EnrichedOrdinaryCategory SSet.{s} B)
      (_ : ModelCategory B), IsCombinatorialModelCategory.{s} B ∧
      IsEnrichedModelCategory SSet.{s} B ∧ ∃ (V : ObjectProperty B)
        (_ : Small.{s} V.FullSubcategory), IsChunk SSet.{s} V ∧
        ∃ G : A ⟶ smallModel SSet.{s} (bifibrantPart V).FullSubcategory,
          ∀ x y, WeakEquivalence (G.map x y) := by
  obtain ⟨B, _, _, _, hB, hBe, U, -, F, hF⟩ := exists_enrichedWeakEquivalence_bifibrantChunk.{s, s + 1} isExcellentModelCategory_kan A
  obtain ⟨V, hVs, hVX, hV⟩ := exists_chunk_kan hB hBe A (fun a ↦ (F.obj a).obj)
  let F' : EnrichedFunctor SSet.{s} A (bifibrantPart V).FullSubcategory :=
    { obj a := ⟨(F.obj a).obj, hVX a, (F.obj a).property.2⟩
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  refine ⟨B, _, _, _, hB, hBe, V, hVs, hV, shrinkTarget F', fun x y ↦ ?_⟩
  change WeakEquivalence (F.map x y ≫ eqToHom _)
  have := (weakEquivalence_iff (F.map x y)).2 (hF.1 x y)
  infer_instance

/-! ### Full enriched subcategories and the objects of `C[W⁻¹]` -/

section FullSub

variable {X : SmallSimplicialCategory.{s}} (P : X → Prop)

/-- The enrichment of the full subcategory on the objects satisfying `P`. -/
@[instance_reducible]
def fullSubEnrichment : EnrichedCategory SSet.{s} {x // P x} where
  Hom x y := (x.1 ⟶[SSet.{s}] y.1)
  id x := eId SSet.{s} x.1
  comp x y z := eComp SSet.{s} x.1 y.1 z.1
  id_comp x y := e_id_comp SSet.{s} x.1 y.1
  comp_id x y := e_comp_id SSet.{s} x.1 y.1
  assoc x y z t := e_assoc SSet.{s} x.1 y.1 z.1 t.1

/-- The full subcategory on the objects satisfying `P`. -/
def fullSub : SmallSimplicialCategory.{s} :=
  letI := fullSubEnrichment P
  EnrichedCat.of SSet.{s} {x // P x}

/-- The inclusion of the full subcategory. -/
def fullSubι : fullSub P ⟶ X where
  obj x := x.1
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    change eComp SSet.{s} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{s} _ _ _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

variable {P}

/-- An enriched functor with values satisfying `P` factors through the full subcategory. -/
def fullSubLift {Y : SmallSimplicialCategory.{s}} (F : Y ⟶ X) (hF : ∀ y, P (F.obj y)) :
    Y ⟶ fullSub P where
  obj y := ⟨F.obj y, hF y⟩
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

@[reassoc (attr := simp)]
theorem fullSubLift_ι {Y : SmallSimplicialCategory.{s}} (F : Y ⟶ X) (hF : ∀ y, P (F.obj y)) :
    fullSubLift F hF ≫ fullSubι P = F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ by
    change (F.map _ _ ≫ 𝟙 _) ≫ 𝟙 _ = F.map _ _
    rw [Category.comp_id, Category.comp_id]

theorem fullSubLift_congr {Y : SmallSimplicialCategory.{s}} {F G : Y ⟶ X} (h : F = G)
    (hF : ∀ y, P (F.obj y)) (hG : ∀ y, P (G.obj y)) : fullSubLift F hF = fullSubLift G hG := by
  subst h
  rfl

end FullSub

section EssSurj

variable {E : SmallSimplicialCategory.{s}} (i : walkingArrow (𝟙_ SSet.{s}) ⟶ E)
  (e : E ⟶ walkingIsomorphism SSet.{s}) (he : i ≫ e = walkingArrowToIsomorphism SSet.{s})
  [WeakEquivalence e]
  {C : SmallSimplicialCategory.{s}} {W : Type s} (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))

include he in
/-- Every object of `E` is isomorphic in `hE` to one of the two endpoints of `i`. -/
theorem exists_iso_endpoint (y : E) : ∃ a : walkingArrow (𝟙_ SSet.{s}),
    Nonempty ((ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase SSet.{s}) E) y :
      enrichedHo E) ≅ ForgetEnrichment.of _ (i.obj a)) := by
  have : (forgetHo e).IsEquivalence :=
    isEquivalence_forgetHo e (hWK ▸ (weakEquivalence_iff e).1 inferInstance)
  have hobj (a : walkingArrow (𝟙_ SSet.{s})) :
      e.obj (i.obj a) = (walkingArrowToIsomorphism SSet.{s}).obj a :=
    congrArg (fun F : walkingArrow (𝟙_ SSet.{s}) ⟶ walkingIsomorphism SSet.{s} ↦ F.obj a) he
  have key (a : walkingArrow (𝟙_ SSet.{s})) (h : e.obj y = e.obj (i.obj a)) :
      Nonempty ((ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase SSet.{s}) E) y :
        enrichedHo E) ≅ ForgetEnrichment.of _ (i.obj a)) :=
    ⟨(forgetHo e).preimageIso (eqToIso (congrArg (ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase SSet.{s}) (walkingIsomorphism SSet.{s}))) h))⟩
  cases hy : e.obj y with
  | source => exact ⟨WalkingArrow.Obj.source, key _ (hy.trans (hobj WalkingArrow.Obj.source).symm)⟩
  | target => exact ⟨WalkingArrow.Obj.target, key _ (hy.trans (hobj WalkingArrow.Obj.target).symm)⟩

include he in
/-- Every object of `h(C[W⁻¹])` is isomorphic to an object of `hC`. -/
theorem essSurj_forgetHo_toEnrichedLocalization :
    (forgetHo (toEnrichedLocalization i ψ)).EssSurj := by
  let j := toEnrichedLocalization i ψ
  let P : enrichedLocalization i ψ → Prop := fun x ↦ ∃ c : C,
    Nonempty ((forgetHo j).obj (ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase SSet.{s}) C) c) ≅
      ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase SSet.{s})
        (enrichedLocalization i ψ)) x)
  have hj (c : C) : P (j.obj c) := ⟨c, ⟨Iso.refl _⟩⟩
  have hcell (w : W) (y : E) : P ((enrichedLocalizationCell i ψ w).obj y) := by
    obtain ⟨a, ⟨k⟩⟩ := exists_iso_endpoint i e he y
    have h : (enrichedLocalizationCell i ψ w).obj (i.obj a) = j.obj ((ψ w).obj a) :=
      congrArg (fun F : walkingArrow (𝟙_ SSet.{s}) ⟶ enrichedLocalization i ψ ↦ F.obj a)
        (enrichedLocalizationCell_condition i ψ w)
    exact ⟨(ψ w).obj a, ⟨eqToIso (congrArg (ForgetEnrichment.of _
      (C := TransportEnrichment (homotopyBase SSet.{s}) (enrichedLocalization i ψ))) h.symm) ≪≫
        ((forgetHo (enrichedLocalizationCell i ψ w)).mapIso k).symm⟩⟩
  let s₀ : enrichedLocalization i ψ ⟶ fullSub P :=
    enrichedLocalizationDesc (fullSubLift j hj)
      (fun w ↦ fullSubLift (enrichedLocalizationCell i ψ w) (hcell w)) fun w ↦
        fullSubLift_congr (enrichedLocalizationCell_condition i ψ w) _ _
  have hs : s₀ ≫ fullSubι P = 𝟙 _ := enrichedLocalization_hom_ext
    (by rw [toEnrichedLocalization_desc_assoc, fullSubLift_ι, Category.comp_id])
    (fun w ↦ by rw [enrichedLocalizationCell_desc_assoc, fullSubLift_ι, Category.comp_id])
  refine ⟨fun x ↦ ?_⟩
  let x' : enrichedLocalization i ψ :=
    ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase SSet.{s})
      (enrichedLocalization i ψ)) x
  have hx : P x' := by
    have h := (s₀.obj x').2
    have h' : (fullSubι P).obj (s₀.obj x') = x' :=
      congrArg (fun F : enrichedLocalization i ψ ⟶ enrichedLocalization i ψ ↦ F.obj x') hs
    rw [← h']
    exact h
  obtain ⟨c, ⟨k⟩⟩ := hx
  exact ⟨_, ⟨k⟩⟩

end EssSurj

/-! ### Isomorphisms in the homotopy category of `U°` -/

section Classes

variable {B : Type b} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
  {U : ObjectProperty B} [Small.{s} U.FullSubcategory]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

/-- The object of `hU°` given by an object of the small model of `U°`. -/
abbrev hoObj (X : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)) : enrichedHo (smallModel SSet.{s} (bifibrantPart U).FullSubcategory) :=
  ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase SSet.{s}) (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)) X

/-- The class in `hU°` of a map between bifibrant objects of `U`. -/
def hoClass {X Y : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)} (f : (originalObject SSet.{s} _ X).obj ⟶ (originalObject SSet.{s} _ Y).obj) :
    hoObj X ⟶ hoObj Y :=
  ForgetEnrichment.homOf (localizedBase SSet.{s}) (C := TransportEnrichment (homotopyBase SSet.{s}) (smallModel SSet.{s} (bifibrantPart U).FullSubcategory))
    (Functor.LaxMonoidal.ε (homotopyBase SSet.{s}) ≫ (homotopyBase SSet.{s}).map (eHomEquiv SSet.{s} f))

theorem hoClass_id (X : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)) : hoClass (𝟙 (originalObject SSet.{s} _ X).obj) = 𝟙 (hoObj X) := by
  rw [hoClass, eHomEquiv_id]
  exact ForgetEnrichment.homOf_eId (localizedBase SSet.{s}) (C := TransportEnrichment (homotopyBase SSet.{s}) (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)) X

theorem hoClass_comp {X Y Z : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)}
    (f : (originalObject SSet.{s} _ X).obj ⟶ (originalObject SSet.{s} _ Y).obj)
    (g : (originalObject SSet.{s} _ Y).obj ⟶ (originalObject SSet.{s} _ Z).obj) :
    hoClass (f ≫ g) = hoClass f ≫ hoClass g := by
  let F := (homotopyBase SSet.{s})
  let ε := Functor.LaxMonoidal.ε F
  change ε ≫ F.map (eHomEquiv SSet.{s} (f ≫ g)) =
    ((λ_ (𝟙_ (localizedBase SSet.{s}))).inv ≫
      ((ε ≫ F.map (eHomEquiv SSet.{s} f)) ⊗ₘ (ε ≫ F.map (eHomEquiv SSet.{s} g)))) ≫
      (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp SSet.{s} (originalObject SSet.{s} _ X).obj
        (originalObject SSet.{s} _ Y).obj (originalObject SSet.{s} _ Z).obj))
  rw [eHomEquiv_comp, F.map_comp, F.map_comp, ← Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

variable (hBe : IsEnrichedModelCategory SSet.{s} B)

include hBe in
theorem hoClass_surjective {X Y : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)} (k : hoObj X ⟶ hoObj Y) :
    ∃ f : (originalObject SSet.{s} _ X).obj ⟶ (originalObject SSet.{s} _ Y).obj, hoClass f = k := by
  let M := hBe.modelTensors hBe.tensored.some
  have : IsCofibrant (𝟙_ SSet.{s}) := isExcellentModelCategory_kan.allCofibrant _
  let X' := originalObject SSet.{s} _ X
  let Y' := originalObject SSet.{s} _ Y
  have : IsCofibrant X'.obj := X'.property.2.1
  have : IsFibrant Y'.obj := Y'.property.2.2
  let ε := Functor.Monoidal.εIso (homotopyBase SSet.{s})
  let k' : (Q[SSet.{s}]).obj (𝟙_ SSet.{s}) ⟶ (Q[SSet.{s}]).obj (X'.obj ⟶[SSet.{s}] Y'.obj) :=
    ε.inv ≫ ForgetEnrichment.homTo (localizedBase SSet.{s}) k
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[B]) X'.obj Y'.obj
    ((M.unitLocalizedHomEquiv X'.obj Y'.obj).symm k')
  refine ⟨f, ?_⟩
  have h₁ : (Q[SSet.{s}]).map (eHomEquiv SSet.{s} f) = k' := by
    rw [← M.unitLocalizedHomEquiv_map, hf, Equiv.apply_symm_apply]
  change ForgetEnrichment.homOf (localizedBase SSet.{s}) (ε.hom ≫ (Q[SSet.{s}]).map
    (eHomEquiv SSet.{s} f)) = k
  rw [h₁]
  change ForgetEnrichment.homOf (localizedBase SSet.{s})
    (ε.hom ≫ ε.inv ≫ ForgetEnrichment.homTo (localizedBase SSet.{s}) k) = k
  rw [Iso.hom_inv_id_assoc]
  exact ForgetEnrichment.homOf_homTo (localizedBase SSet.{s}) k

include hBe in
theorem hoClass_eq_iff {X Y : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)}
    (f g : (originalObject SSet.{s} _ X).obj ⟶ (originalObject SSet.{s} _ Y).obj) :
    hoClass f = hoClass g ↔ (Q[B]).map f = (Q[B]).map g := by
  let M := hBe.modelTensors hBe.tensored.some
  have : IsCofibrant (𝟙_ SSet.{s}) := isExcellentModelCategory_kan.allCofibrant _
  have : IsCofibrant (originalObject SSet.{s} _ X).obj := (originalObject SSet.{s} _ X).property.2.1
  have : IsFibrant (originalObject SSet.{s} _ Y).obj := (originalObject SSet.{s} _ Y).property.2.2
  rw [localization_map_eq_iff_eHomEquiv (Q[SSet.{s}]) (Q[B]) M f g]
  constructor
  · intro h
    have h' := congrArg (ForgetEnrichment.homTo (localizedBase SSet.{s})) h
    simp only [hoClass, ForgetEnrichment.homTo_homOf] at h'
    exact (Iso.cancel_iso_hom_left (Functor.Monoidal.εIso (homotopyBase SSet.{s})) _ _).1 h'
  · intro h
    exact congrArg (fun k ↦ ForgetEnrichment.homOf (localizedBase SSet.{s})
      (C := TransportEnrichment (homotopyBase SSet.{s}) (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)) (Functor.LaxMonoidal.ε (homotopyBase SSet.{s}) ≫ k)) h

include hBe in
/-- A map between bifibrant objects of `U` is a weak equivalence if and only if its class in
the homotopy category of `U°` is an isomorphism. -/
theorem isIso_hoClass_iff {X Y : (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)}
    (f : (originalObject SSet.{s} _ X).obj ⟶ (originalObject SSet.{s} _ Y).obj) :
    IsIso (hoClass f) ↔ WeakEquivalence f := by
  rw [weakEquivalence_iff_localization_isIso]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := hoClass_surjective hBe (inv (hoClass f))
    refine ⟨(Q[B]).map g, ?_, ?_⟩
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      refine (hoClass_eq_iff hBe _ _).1 ?_
      rw [hoClass_comp, hoClass_id, hg, IsIso.hom_inv_id]
    · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      refine (hoClass_eq_iff hBe _ _).1 ?_
      rw [hoClass_comp, hoClass_id, hg, IsIso.inv_hom_id]
  · intro h
    let X' := originalObject SSet.{s} _ X
    let Y' := originalObject SSet.{s} _ Y
    have : IsCofibrant X'.obj := X'.property.2.1
    have : IsFibrant X'.obj := X'.property.2.2
    have : IsCofibrant Y'.obj := Y'.property.2.1
    have : IsFibrant Y'.obj := Y'.property.2.2
    obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (Q[B]) Y'.obj X'.obj (inv ((Q[B]).map f))
    refine ⟨hoClass g, ?_, ?_⟩
    · rw [← hoClass_comp, ← hoClass_id, hoClass_eq_iff hBe, CategoryTheory.Functor.map_comp, hg,
        IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [← hoClass_comp, ← hoClass_id, hoClass_eq_iff hBe, CategoryTheory.Functor.map_comp, hg,
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

include hBe in
/-- An edge `[1] → U°` classifies an isomorphism of `hU°` if and only if the underlying map of
`B` is a weak equivalence. -/
theorem isIso_localizedClassifiedEdge_iff (k : walkingArrow (𝟙_ SSet.{s}) ⟶ (smallModel SSet.{s} (bifibrantPart U).FullSubcategory)) :
    IsIso (localizedClassifiedEdge k) ↔
      WeakEquivalence ((eHomEquiv SSet.{s}).symm (k.map WalkingArrow.Obj.source
        WalkingArrow.Obj.target) : (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.source)).obj ⟶
          (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.target)).obj) := by
  rw [← isIso_hoClass_iff hBe]
  have : localizedClassifiedEdge k = hoClass ((eHomEquiv SSet.{s}).symm (k.map
      WalkingArrow.Obj.source WalkingArrow.Obj.target) :
        (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.source)).obj ⟶
          (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.target)).obj) := by
    rw [hoClass, Equiv.apply_symm_apply]
    rfl
  rw [this]

end Classes

/-! ### Evaluating at an object of `D` -/

section Evaluation

open StrictSimplicialDiagrams

variable {B : Type b} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
  {D : SmallSimplicialCategory.{s}}

theorem weakEquivalence_eHomEquiv_symm_comp_eqToHom {P Q P' Q' : B} (hP : P = P')
    (hQ : Q = Q') (v : 𝟙_ SSet.{s} ⟶ (P ⟶[SSet.{s}] Q))
    (h : (P ⟶[SSet.{s}] Q) = (P' ⟶[SSet.{s}] Q')) :
    WeakEquivalence ((eHomEquiv SSet.{s}).symm (v ≫ eqToHom h) : P' ⟶ Q') ↔
      WeakEquivalence ((eHomEquiv SSet.{s}).symm v) := by
  subst hP hQ
  simp

/-- Shrinking the target does not change whether the underlying map of a vertex is a weak
equivalence. -/
theorem weakEquivalence_shrinkTarget_iff {X : SmallSimplicialCategory.{s}} {W₀ : ObjectProperty B}
    [Small.{s} W₀.FullSubcategory] (F : EnrichedFunctor SSet.{s} X (bifibrantPart W₀).FullSubcategory)
    {x y : X} (v : 𝟙_ SSet.{s} ⟶ (x ⟶[SSet.{s}] y)) :
    WeakEquivalence ((eHomEquiv SSet.{s}).symm (v ≫ (shrinkTarget F).map x y) :
      (originalObject SSet.{s} _ ((shrinkTarget F).obj x)).obj ⟶
        (originalObject SSet.{s} _ ((shrinkTarget F).obj y)).obj) ↔
      WeakEquivalence ((eHomEquiv SSet.{s}).symm (v ≫ F.map x y) : (F.obj x).obj ⟶ (F.obj y).obj) := by
  change WeakEquivalence ((eHomEquiv SSet.{s}).symm (v ≫ (F.map x y ≫ eqToHom _))) ↔ _
  rw [← Category.assoc]
  exact weakEquivalence_eHomEquiv_symm_comp_eqToHom
    (congrArg (fun Z : (bifibrantPart W₀).FullSubcategory ↦ Z.obj)
      ((equivShrink _).symm_apply_apply _).symm)
    (congrArg (fun Z : (bifibrantPart W₀).FullSubcategory ↦ Z.obj)
      ((equivShrink _).symm_apply_apply _).symm) _ _

variable [ModelCategory (EnrichedFunctorCategory SSet.{s} D B)]
  (U' : ObjectProperty (EnrichedFunctorCategory SSet.{s} D B)) [Small.{s} U'.FullSubcategory]
  (Wc : ObjectProperty B) [Small.{s} Wc.FullSubcategory]
  (hUW : ∀ (F : (bifibrantPart U').FullSubcategory) (x : D),
    bifibrantPart Wc (F.obj.toEnrichedFunctor.obj x))

omit [Small.{s} Wc.FullSubcategory] in
/-- On mapping spaces, the slice at `d` followed by the evaluation is the projection of the
mapping space of diagrams to the component at `d`. -/
theorem productSlice_evaluate_map (X Y : smallModel SSet.{s} (bifibrantPart U').FullSubcategory)
    (d : D) :
    (productSlice _ d).map X Y ≫ (evaluate D (bifibrantPart U') (bifibrantPart Wc) hUW
      ((π₂ D _).comp SSet.{s} (toOriginal SSet.{s} _)) (π₁ D _)).map ((productSlice _ d).obj X)
        ((productSlice _ d).obj Y) =
      diagramEnrichedHomProjection (originalObject SSet.{s} _ X).obj.toEnrichedFunctor
        (originalObject SSet.{s} _ Y).obj.toEnrichedFunctor d := by
  apply SSet.hom_ext
  intro n
  ext v
  have hβ : ((originalObject SSet.{s} _ Y).obj.toEnrichedFunctor.map d d).app n (idAt n d) =
      idAt n ((originalObject SSet.{s} _ Y).obj.toEnrichedFunctor.obj d) :=
    congr($((originalObject SSet.{s} _ Y).obj.toEnrichedFunctor.map_id d).app n PUnit.unit)
  change ((evaluate D (bifibrantPart U') (bifibrantPart Wc) hUW
      ((π₂ D _).comp SSet.{s} (toOriginal SSet.{s} _)) (π₁ D _)).map (d, X) (d, Y)).app n
        (idAt n d, v) = _
  rw [evaluate_map_app]
  change compAt _ (((originalObject SSet.{s} _ Y).obj.toEnrichedFunctor.map d d).app n
    (idAt n d)) = _
  rw [hβ]
  exact congr($(e_comp_id SSet.{s} _ _).app n _)

/-- The edge `[1] → U° → D × U° → W°` at `d` has underlying map the component at `d`. -/
theorem weakEquivalence_evaluation_iff
    (k : walkingArrow (𝟙_ SSet.{s}) ⟶ smallModel SSet.{s} (bifibrantPart U').FullSubcategory)
    (d : D) :
    WeakEquivalence ((eHomEquiv SSet.{s}).symm
      ((k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).map WalkingArrow.Obj.source
        WalkingArrow.Obj.target) :
        (originalObject SSet.{s} _ ((k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).obj
          WalkingArrow.Obj.source)).obj ⟶
        (originalObject SSet.{s} _ ((k ≫ productSlice _ d ≫ evaluationHom U' Wc hUW).obj
          WalkingArrow.Obj.target)).obj) ↔
      WeakEquivalence (component ((eHomEquiv SSet.{s}).symm (k.map WalkingArrow.Obj.source
        WalkingArrow.Obj.target) : (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.source)).obj ⟶
          (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.target)).obj) d) := by
  let v := k.map WalkingArrow.Obj.source WalkingArrow.Obj.target
  have hv : v ≫ diagramEnrichedHomProjection _ _ d = eHomEquiv SSet.{s} (component
      ((eHomEquiv SSet.{s}).symm v : (originalObject SSet.{s} _ (k.obj
        WalkingArrow.Obj.source)).obj ⟶ (originalObject SSet.{s} _ (k.obj
          WalkingArrow.Obj.target)).obj) d) := by
    rw [← diagram_eHomEquiv_π, Equiv.apply_symm_apply]
  refine (weakEquivalence_shrinkTarget_iff (evaluate D (bifibrantPart U') (bifibrantPart Wc) hUW
      ((π₂ D _).comp SSet.{s} (toOriginal SSet.{s} _)) (π₁ D _))
    (v ≫ (productSlice _ d).map _ _ : 𝟙_ SSet.{s} ⟶ _)).trans ?_
  rw [Category.assoc, productSlice_evaluate_map, hv]
  change WeakEquivalence ((eHomEquiv SSet.{s}).symm (eHomEquiv SSet.{s} (component
    ((eHomEquiv SSet.{s}).symm v : (originalObject SSet.{s} _ (k.obj
        WalkingArrow.Obj.source)).obj ⟶ (originalObject SSet.{s} _ (k.obj
          WalkingArrow.Obj.target)).obj) d)) :
    (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.source)).obj.toEnrichedFunctor.obj d ⟶
      (originalObject SSet.{s} _ (k.obj WalkingArrow.Obj.target)).obj.toEnrichedFunctor.obj d) ↔ _
  rw [Equiv.symm_apply_apply]

end Evaluation

/-! ### Evaluation reflects the inverted edges -/

section Reflect

theorem productSlice_naturality {D : SmallSimplicialCategory.{s}} {X Y : SmallSimplicialCategory.{s}} (f : X ⟶ Y) (d : D) :
    productSlice X d ≫ SimplicialCategoryProduct.map (𝟙 D) f = f ≫ productSlice Y d := by
  rw [productSlice, productSlice, Category.assoc, ← tensorMap_tensorSwap, ← Category.assoc,
    tensorInl_tensorMap, Category.assoc]

/-- The slices `X → D × X` are natural on `hCat_Δ`. -/
theorem productSlice_productLeftHom {D : SmallSimplicialCategory.{s}} {X Y : SmallSimplicialCategory.{s}} (a : (L).obj X ⟶ (L).obj Y)
    (d : D) :
    (L).map (productSlice X d) ≫ productLeftHom a = a ≫ (L).map (productSlice Y d) := by
  let σ : 𝟭 SmallSimplicialCategory.{s} ⟶ productLeft D :=
    { app := fun X ↦ productSlice X d
      naturality := fun _ _ f ↦ (productSlice_naturality f d).symm }
  let : Localization.Lifting L (weakEquivalences SmallSimplicialCategory.{s})
      (productLeft D ⋙ L) (hoProductLeft D) := ⟨hoProductLeftIso D⟩
  let τ := Localization.liftNatTrans L (weakEquivalences SmallSimplicialCategory.{s}) L
    (productLeft D ⋙ L) (𝟭 _) (hoProductLeft D) (Functor.whiskerRight σ L)
  have hτ (Z : SmallSimplicialCategory.{s}) :
      τ.app ((L).obj Z) = (L).map (productSlice Z d) ≫ (hoProductLeftIso D).inv.app Z := by
    rw [Localization.liftNatTrans_app]
    simp [σ, Localization.Lifting.iso]
    rfl
  have h := τ.naturality a
  rw [hτ, hτ] at h
  change (L).map (productSlice X d) ≫ (hoProductLeftIso D).inv.app X ≫ (hoProductLeft D).map a ≫
    (hoProductLeftIso D).hom.app Y = _
  have h' := congrArg (· ≫ (hoProductLeftIso D).hom.app Y) h
  simp only [Functor.id_map, Category.assoc, Iso.inv_hom_id_app] at h'
  exact h'.symm

/-- Postcomposition with the class of an enriched functor `G`. -/
theorem isIso_inducedHoFunctor_comp_forgetHo_iff {X A A' : SmallSimplicialCategory.{s}}
    (φ : (L).obj X ⟶ (L).obj A) (G : A ⟶ A') {x y : enrichedHo X} (m : x ⟶ y) :
    IsIso ((inducedHoFunctor hWK (φ ≫ (L).map G)).map m) ↔
      IsIso ((forgetHo G).map ((inducedHoFunctor hWK φ).map m)) := by
  obtain ⟨a⟩ := inducedHoFunctor_comp hWK φ ((L).map G)
  obtain ⟨b⟩ := inducedHoFunctor_map hWK G
  rw [NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerLeft _ b) m, Functor.comp_map]

variable {B : Type (s + 1)} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{s} B) (hBe : IsEnrichedModelCategory SSet.{s} B)
  (D : SmallSimplicialCategory.{s}) [ModelCategory (EnrichedFunctorCategory SSet.{s} D B)]
  (hP : IsProjectiveModel SSet.{s} D B)

include hB hBe hP in
/-- A morphism of `hU°` for a chunk `U` of diagrams is invertible as soon as each of its
evaluations is invertible. -/
theorem isIso_of_forall_evaluation (U' : ObjectProperty (EnrichedFunctorCategory SSet.{s} D B))
    [Small.{s} U'.FullSubcategory] (Wc : ObjectProperty B) [Small.{s} Wc.FullSubcategory]
    (hUW : ∀ (F : (bifibrantPart U').FullSubcategory) (x : D),
      bifibrantPart Wc (F.obj.toEnrichedFunctor.obj x))
    {x y : enrichedHo (smallModel SSet.{s} (bifibrantPart U').FullSubcategory)} (m : x ⟶ y)
    (hm : ∀ d, IsIso ((forgetHo (productSlice _ d ≫ evaluationHom U' Wc hUW)).map m)) :
    IsIso m := by
  have hBe' := (diagram_isCombinatorial_kan D hB hBe hP).2
  obtain ⟨f, rfl⟩ := hoClass_surjective hBe' (X := x) (Y := y) m
  rw [isIso_hoClass_iff hBe', weakEquivalence_iff, hP.weakEquivalences_eq]
  intro d
  rw [← weakEquivalence_iff]
  let k : walkingArrow (𝟙_ SSet.{s}) ⟶ smallModel SSet.{s} (bifibrantPart U').FullSubcategory :=
    WalkingArrow.desc (𝟙_ SSet.{s}) x y (eHomEquiv SSet.{s} f)
  have hk : hoClass f = localizedClassifiedEdge k := rfl
  have h := hm d
  rw [hk, ← localizedClassifiedEdge_comp, isIso_localizedClassifiedEdge_iff hBe,
    weakEquivalence_evaluation_iff] at h
  change WeakEquivalence (component ((eHomEquiv SSet.{s}).symm (eHomEquiv SSet.{s} f)) d) at h
  rwa [Equiv.symm_apply_apply] at h

include hB hBe hP in
theorem evaluationReflectsInverting_aux (C : SmallSimplicialCategory.{s}) {W : Type s}
    (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))
    (y : ChunkHom SSet.{s} hK C (EnrichedFunctorCategory SSet.{s} D B))
    (h : (compEvaluationRep hB hBe D hP y).Inverts (fun q : W × D ↦ ψ q.1 ≫ productSlice C q.2)) :
    y.Inverts ψ := by
  intro w
  refine isIso_of_forall_evaluation hB hBe D hP y.U _ (evaluationChunk_values hB hBe D hP y.U) _
    fun d ↦ ?_
  have h' := h (w, d)
  change IsIso ((inducedHoFunctor hWK (productLeftHom y.hom ≫ (L).map _)).map
    (localizedClassifiedEdge (ψ w ≫ productSlice C d))) at h'
  rw [← isIso_inducedHoFunctor_map_comp_iff hWK, ← Category.assoc,
    productSlice_productLeftHom, Category.assoc, ← (L).map_comp,
    isIso_inducedHoFunctor_comp_forgetHo_iff] at h'
  exact h'

end Reflect

theorem evaluationReflectsInverting : EvaluationReflectsInverting.{s} :=
  fun _ _ _ _ hB hBe D _ hP C _ ψ y h ↦ evaluationReflectsInverting_aux hB hBe D hP C ψ y h

/-! ### HTT Lemma A.3.5.14 for simplicial sets -/

section Lemma

variable (hProper : IsLeftProper SmallSimplicialCategory.{s})
  (hInvert : EnrichedInvertibility (V := SSet.{s}))
  {E : SmallSimplicialCategory.{s}} (i : walkingArrow (𝟙_ SSet.{s}) ⟶ E)
  (e : E ⟶ walkingIsomorphism SSet.{s}) (he : i ≫ e = walkingArrowToIsomorphism SSet.{s})
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{s} (𝟙_ SSet.{s}))]
  {C : SmallSimplicialCategory.{s}} {W : Type s} (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))
  (D : SmallSimplicialCategory.{s})

omit [Cofibration i] [IsCofibrant (walkingArrow (𝟙_ SSet))] in
/-- The factorization `C ⊗ D → C[W⁻¹] ⊗ D` through the swaps. -/
theorem tensorMap_eq_swap :
    tensorMap (toEnrichedLocalization i ψ) (𝟙 D) = tensorSwap C D ≫
      SimplicialCategoryProduct.map (𝟙 D) (toEnrichedLocalization i ψ) ≫
        tensorSwapInv (enrichedLocalization i ψ) D := by
  rw [← tensorMap_tensorSwap_assoc, tensorSwap_tensorSwapInv, Category.comp_id]

omit [Cofibration i] [IsCofibrant (walkingArrow (𝟙_ SSet))] in
/-- Every object of `h(C[W⁻¹] ⊗ D)` comes from `h(C ⊗ D)` up to isomorphism, if every object of
`h(C[W⁻¹])` comes from `hC`. -/
theorem essSurj_forgetHo_tensorMap (hess : (forgetHo (toEnrichedLocalization i ψ)).EssSurj) :
    (forgetHo (tensorMap (toEnrichedLocalization i ψ) (𝟙 D))).EssSurj := by
  refine ⟨fun y ↦ ?_⟩
  let p : tensorObj (enrichedLocalization i ψ) D :=
    ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase SSet.{s})
      (tensorObj (enrichedLocalization i ψ) D)) y
  let c' : enrichedHo (enrichedLocalization i ψ) :=
    ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase SSet.{s})
      (enrichedLocalization i ψ)) p.1
  let c := (forgetHo (toEnrichedLocalization i ψ)).objPreimage c'
  let k := (forgetHo (toEnrichedLocalization i ψ)).objObjPreimageIso c'
  exact ⟨ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase SSet.{s}) (tensorObj C D))
    ⟨ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase SSet.{s}) C) c, p.2⟩,
    ⟨(forgetHo (tensorInl (C := enrichedLocalization i ψ) p.2)).mapIso k⟩⟩

variable {A : SmallSimplicialCategory.{s}} {B : Type (s + 1)} [Category.{s} B]
  [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
  (hB : IsCombinatorialModelCategory.{s} B) (hBe : IsEnrichedModelCategory SSet.{s} B)
  {V : ObjectProperty B} [Small.{s} V.FullSubcategory] (hV : IsChunk SSet.{s} V)
  (G : A ⟶ smallModel SSet.{s} (bifibrantPart V).FullSubcategory)
  (hG : ∀ x y, WeakEquivalence (G.map x y))

omit [Cofibration i] [IsCofibrant (walkingArrow (𝟙_ SSet))] in
include hB hBe hG in
/-- The last step of the range argument: a map `C[W⁻¹] ⊗ D → B°` whose composite with
`C ⊗ D → C[W⁻¹] ⊗ D` factors through `A`, itself factors through `A`. -/
theorem exists_comp_eq_of_precomp
    (hess : (forgetHo (tensorMap (toEnrichedLocalization i ψ) (𝟙 D))).EssSurj)
    (χ : (L).obj (tensorObj C D) ⟶ (L).obj A)
    (z : ChunkHom SSet.{s} hK (tensorObj (enrichedLocalization i ψ) D) B)
    (hz : BifibrantHom.precomp ((L).map (tensorMap (toEnrichedLocalization i ψ) (𝟙 D)))
      (Quot.mk _ z) = Quot.mk _ ⟨V, hV, χ ≫ (L).map G⟩) :
    ∃ φ, (L).map (tensorMap (toEnrichedLocalization i ψ) (𝟙 D)) ≫ φ = χ := by
  let g := tensorMap (toEnrichedLocalization i ψ) (𝟙 D)
  obtain ⟨W', hW's, h₁, h₂, -, hrel⟩ := chunkHom_rel_of_eq hB hBe hz
  change ((L).map g ≫ z.hom) ≫ _ = (χ ≫ (L).map G) ≫ _ at hrel
  let G' := G ≫ smallMap (bifibrantInclusion SSet.{s} h₂)
  have hG' (x y) : WeakEquivalence (G'.map x y) := by
    have := smallMap_bifibrantInclusion_map_weakEquivalence h₂ (G.obj x) (G.obj y)
    change WeakEquivalence (G.map x y ≫ _)
    infer_instance
  let ζ := z.hom ≫ (L).map (smallMap (bifibrantInclusion SSet.{s} h₁))
  have heq : χ ≫ (L).map G' = (L).map g ≫ ζ := by
    rw [Functor.map_comp, ← Category.assoc, ← hrel, Category.assoc]
  obtain ⟨-, hrng⟩ := fullyFaithful_classes isExcellentModelCategory_kan G' hG' (tensorObj (enrichedLocalization i ψ) D)
  obtain ⟨hinj, -⟩ := fullyFaithful_classes isExcellentModelCategory_kan G' hG' (tensorObj C D)
  obtain ⟨φ, hφ⟩ := (hrng ζ).2 (by
    rintro Y ⟨y, ⟨eY⟩⟩
    let x₀ := (forgetHo g).objPreimage y
    let ex := (forgetHo g).objObjPreimageIso y
    obtain ⟨a₁⟩ := inducedHoFunctor_comp hWK χ ((L).map G')
    obtain ⟨b₁⟩ := inducedHoFunctor_map hWK G'
    obtain ⟨a₂⟩ := inducedHoFunctor_comp hWK ((L).map g) ζ
    obtain ⟨b₂⟩ := inducedHoFunctor_map hWK g
    refine ⟨(inducedHoFunctor hWK χ).obj x₀, ⟨?_⟩⟩
    exact (b₁.app _).symm ≪≫ (a₁.app x₀).symm ≪≫
      eqToIso (congrArg (fun f ↦ (inducedHoFunctor hWK f).obj x₀) heq) ≪≫ a₂.app x₀ ≪≫
      (inducedHoFunctor hWK ζ).mapIso (b₂.app x₀ ≪≫ ex) ≪≫ eY)
  refine ⟨φ, @hinj ((L).map g ≫ φ) χ ?_⟩
  change ((L).map g ≫ φ) ≫ (L).map G' = χ ≫ (L).map G'
  rw [Category.assoc, hφ, heq]

include hProper hInvert he in
/-- **HTT Lemma A.3.5.14, over Kan complexes.** The test of
`weakEquivalence_tensorLocalizationMap_iff` for every target `A`. -/
theorem tensorLocalizationTest_kan (A : SmallSimplicialCategory.{s}) :
    TensorLocalizationTest hWK i ψ D A := by
  have hess := essSurj_forgetHo_toEnrichedLocalization i e he ψ
  obtain ⟨B, _, _, _, hB, hBe, V, hVs, hV, G, hG⟩ := exists_chunkEmbedding A
  obtain ⟨P, hP⟩ := exists_projectiveModel_kan hB hBe D
  obtain ⟨hB', hBe'⟩ := diagram_isCombinatorial_kan D hB hBe hP
  let j := toEnrichedLocalization i ψ
  let Cw := enrichedLocalization i ψ
  let g := tensorMap j (𝟙 D)
  let Θ {X : SmallSimplicialCategory.{s}} (φ : (L).obj X ⟶ (L).obj A) :
      BifibrantHom SSet.{s} hK X B := Quot.mk _ ⟨V, hV, φ ≫ (L).map G⟩
  have hΘ {X : SmallSimplicialCategory.{s}} (φ₁ φ₂ : (L).obj X ⟶ (L).obj A)
      (h : Θ φ₁ = Θ φ₂) : φ₁ = φ₂ := by
    obtain ⟨W', hW's, h₁, h₂, -, hrel⟩ := chunkHom_rel_of_eq hB hBe h
    let G' := G ≫ smallMap (bifibrantInclusion SSet.{s} h₁)
    have hG' (x y) : WeakEquivalence (G'.map x y) := by
      have := smallMap_bifibrantInclusion_map_weakEquivalence h₁ (G.obj x) (G.obj y)
      change WeakEquivalence (G.map x y ≫ _)
      infer_instance
    obtain ⟨hinj, -⟩ := fullyFaithful_classes isExcellentModelCategory_kan G' hG' X
    refine @hinj φ₁ φ₂ ?_
    change φ₁ ≫ (L).map (G ≫ _) = φ₂ ≫ (L).map (G ≫ _)
    simpa only [Functor.map_comp, Category.assoc] using hrel
  have hΘpre {X X' : SmallSimplicialCategory.{s}} (f : (L).obj X' ⟶ (L).obj X)
      (φ : (L).obj X ⟶ (L).obj A) : BifibrantHom.precomp f (Θ φ) = Θ (f ≫ φ) :=
    congrArg (Quot.mk _) (congrArg (ChunkHom.mk V hV) (Category.assoc _ _ _).symm)
  have : IsIso ((L).map (tensorSwap C D)) := (L).map_isIso (tensorSwapIso C D).hom
  have : IsIso ((L).map (tensorSwapInv Cw D)) := (L).map_isIso (tensorSwapIso Cw D).inv
  have hkey : BifibrantHom.precomp (B := B) ((L).map g) =
      BifibrantHom.precomp ((L).map (tensorSwap C D)) ∘
        BifibrantHom.precomp ((L).map (SimplicialCategoryProduct.map (𝟙 D) j)) ∘
          BifibrantHom.precomp ((L).map (tensorSwapInv Cw D)) := by
    funext z
    simp only [Function.comp_apply, BifibrantHom.precomp_precomp, ← Functor.map_comp]
    exact congrArg (BifibrantHom.precomp · z) (congrArg (L).map
      (by simpa only [Category.assoc] using tensorMap_eq_swap i ψ D))
  have hmid : BifibrantHom.precomp ((L).map (SimplicialCategoryProduct.map (𝟙 D) j)) ∘
      compEvaluation hB hBe D hP Cw = compEvaluation hB hBe D hP C ∘
        BifibrantHom.precomp ((L).map j) :=
    funext fun z ↦ (compEvaluation_precomp hB hBe D hP j z).symm
  have hEv := bijective_compEvaluation_kan hB hBe D hP
  have hmidinj : Function.Injective
      (BifibrantHom.precomp (B := B) ((L).map (SimplicialCategoryProduct.map (𝟙 D) j))) := by
    refine Function.Injective.of_comp_right ?_ (hEv Cw).2
    rw [hmid]
    exact (hEv C).1.comp (bifibrantHom_precomp_localization_injective hB' hBe' hProper hInvert i e
      he ψ)
  have hinj : Function.Injective (BifibrantHom.precomp (B := B) ((L).map g)) := by
    rw [hkey]
    exact (BifibrantHom.precomp_bijective _).1.comp
      (hmidinj.comp (BifibrantHom.precomp_bijective _).1)
  refine ⟨fun φ₁ φ₂ h ↦ hΘ _ _ (hinj ?_), ?_⟩
  · change (L).map g ≫ φ₁ = (L).map g ≫ φ₂ at h
    rw [hΘpre, hΘpre, h]
  ext χ
  constructor
  · rintro ⟨φ, rfl⟩
    have hg : (L).map g = (L).map (toEnrichedLocalization i (tensorFamily ψ D)) ≫
        (L).map (tensorLocalizationMap i ψ D) := by
      rw [← Functor.map_comp, toEnrichedLocalization_tensorLocalizationMap]
    have hm : (L).map g ≫ φ ∈ Set.range (fun χ' : (L).obj (enrichedLocalization i
        (tensorFamily ψ D)) ⟶ (L).obj A ↦
          (L).map (toEnrichedLocalization i (tensorFamily ψ D)) ≫ χ') :=
      ⟨(L).map (tensorLocalizationMap i ψ D) ≫ φ, by dsimp only; rw [hg, Category.assoc]⟩
    rw [enrichedLocalization_precomp_range hWK hProper hInvert i e he (tensorFamily ψ D)] at hm
    exact hm
  · intro hχ
    let x : ChunkHom SSet.{s} hK (tensorObj C D) B := ⟨V, hV, χ ≫ (L).map G⟩
    have hx : x.Inverts (tensorFamily ψ D) := fun q ↦
      (isIso_inducedHoFunctor_comp_map_iff_of_map hWK χ G hG _).2 (hχ q)
    let x' := BifibrantHom.precomp ((L).map (tensorSwapInv C D)) (Quot.mk _ x)
    obtain ⟨y, hy⟩ := (hEv C).2 x'
    obtain ⟨y₀, rfl⟩ := Quot.exists_rep y
    have hrel := chunkHom_rel_of_eq hB hBe hy
    have hinv' : (compEvaluationRep hB hBe D hP y₀).Inverts
        (fun q : W × D ↦ ψ q.1 ≫ productSlice C q.2) := by
      refine (hrel.inverts_iff _).2 fun q ↦ ?_
      change IsIso ((inducedHoFunctor hWK ((L).map (tensorSwapInv C D) ≫ χ ≫ (L).map G)).map _)
      rw [isIso_inducedHoFunctor_map_comp_iff hWK, Category.assoc, productSlice_tensorSwapInv]
      exact hx q
    obtain ⟨y', hy'⟩ := bifibrantHom_precomp_localization_exists hProper hInvert i e he ψ y₀
      (evaluationReflectsInverting B hB hBe D hP C W ψ y₀ hinv')
    obtain ⟨z₀, hz₀⟩ := Quot.exists_rep
      (BifibrantHom.precomp ((L).map (tensorSwap Cw D)) (compEvaluation hB hBe D hP Cw y'))
    have hz : BifibrantHom.precomp ((L).map g) (Quot.mk _ z₀) = Quot.mk _ x := by
      rw [hz₀, BifibrantHom.precomp_precomp, ← Functor.map_comp,
        show g ≫ tensorSwap Cw D = tensorSwap C D ≫ SimplicialCategoryProduct.map (𝟙 D) j from
          tensorMap_tensorSwap j, Functor.map_comp, ← BifibrantHom.precomp_precomp,
        ← Function.comp_apply (f := BifibrantHom.precomp _) (g := compEvaluation _ _ _ _ _),
        hmid, Function.comp_apply, hy', hy, BifibrantHom.precomp_precomp, ← Functor.map_comp,
        tensorSwap_tensorSwapInv, CategoryTheory.Functor.map_id, BifibrantHom.precomp_id]
    exact exists_comp_eq_of_precomp i ψ D hB hBe hV G hG
      (essSurj_forgetHo_tensorMap i ψ D hess) χ z₀ hz

include hProper hInvert he in
/-- **HTT Lemma A.3.5.14, over Kan complexes.** The canonical map
`(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence. -/
theorem weakEquivalence_tensorLocalizationMap_kan :
    WeakEquivalence (tensorLocalizationMap i ψ D) :=
  (weakEquivalence_tensorLocalizationMap_iff hWK i ψ D hProper hInvert e he).2
    (tensorLocalizationTest_kan hProper hInvert i e he ψ D)

include hProper hInvert in
omit [Cofibration i] in
/-- HTT Lemma A.3.5.14 for `S = sSet`, in the form `TensorLocalizationLemma`, for an attachment
`i` as in HTT Section A.3.5 (a cofibration followed by a weak equivalence onto the walking
isomorphism), under the remaining inputs of Proposition A.3.5.5. -/
theorem tensorLocalizationLemma_kan : TensorLocalizationLemma SSet.{s} i :=
  fun _ e' _ he' _ D _ ψ' ↦ weakEquivalence_tensorLocalizationMap_kan hProper hInvert i e' he' ψ' D

end Lemma

/-! ### HTT Lemma A.3.5.14 for simplicial sets with only the printed hypotheses -/

section Unconditional

/-- The simplicial walking arrow `[1]` is cofibrant in the model structure of HTT Proposition
A.3.2.4 on simplicial categories. -/
theorem isCofibrant_walkingArrow_kan : IsCofibrant (walkingArrow.{s} (𝟙_ SSet.{s})) := by
  have := isExcellentModelCategory_kan.{s}.isLocallyPresentable
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight
  have := isExcellentModelCategory_kan.{s}.allCofibrant (𝟙_ SSet.{s})
  obtain ⟨I, A, B, i, -, -, hI, -⟩ := isExcellentModelCategory_kan.{s}.exists_generators
  exact isCofibrant_walkingArrow_unit i hI
    (isExcellentModelCategory_kan.enrichedModel_cofibrations.trans
      (weakSaturation_eq_enrichedCofibrations i hI).symm)

variable {E : SmallSimplicialCategory.{s}} (i : walkingArrow (𝟙_ SSet.{s}) ⟶ E)

/-- **HTT Lemma A.3.5.14, for `S = sSet` with the Kan model structure.** Only the printed
hypotheses are used, with the convention of HTT Section A.3.5 for the localization: if `i` is a
cofibration and `[1] ⟶ [1]^≃` factors as `i` followed by a weak equivalence `e`, then for all small
simplicial categories `C` and `D` and every family `ψ` of morphisms of `C`, the canonical map
`(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence. -/
theorem weakEquivalence_tensorLocalizationMap_sSet
    (e : E ⟶ walkingIsomorphism SSet.{s}) (he : i ≫ e = walkingArrowToIsomorphism SSet.{s})
    [Cofibration i] [WeakEquivalence e]
    {C : SmallSimplicialCategory.{s}} {W : Type s} (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))
    (D : SmallSimplicialCategory.{s}) :
    WeakEquivalence (tensorLocalizationMap i ψ D) :=
  have := isCofibrant_walkingArrow_kan.{s}
  weakEquivalence_tensorLocalizationMap_kan isExcellentModelCategory_kan.enrichedModel_isLeftProper
    isExcellentModelCategory_kan.enrichedModel_enrichedInvertibility i e he ψ D

/-- **HTT Lemma A.3.5.14, for `S = sSet` with the Kan model structure.** The lemma in the form
`TensorLocalizationLemma`, with no further hypotheses. -/
theorem tensorLocalizationLemma_sSet : TensorLocalizationLemma SSet.{s} i :=
  fun _ e _ he _ D _ ψ ↦ weakEquivalence_tensorLocalizationMap_sSet i e he ψ D

end Unconditional

end

end HigherToposTheory.EnrichedModel
