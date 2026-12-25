module

public import HigherToposTheory.Chapter1.HomotopyLimitFilteredColimits
public import HigherToposTheory.Chapter1.ProjectiveDiagramCofibrationGeneration
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkExhaustion
public import HigherToposTheory.Chapter3.EnrichedModel.CartesianMultiplication
public import HigherToposTheory.Chapter4.WeakExponentialLimit.MappingSpaceReflection

/-!
# HTT Corollary A.3.6.18, assuming Proposition A.3.6.16

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 2017,
printed p. 905. Let `S` be an excellent model category whose monoidal structure is the Cartesian
product, `𝒜` a combinatorial `S`-enriched model category, `A = A₀ ∪ {∞}` a partially ordered set
with a largest element and `{C_a}` a diagram of small `S`-enriched categories which exhibits `C_∞`
as a homotopy colimit of `{C_a}_{a ∈ A₀}`. Then `{𝒜_f^{C_a}[W_a⁻¹]}` exhibits
`𝒜_f^{C_∞}[W_∞⁻¹]` as a homotopy limit of `{𝒜_f^{C_a}[W_a⁻¹]}_{a ∈ A₀}`.

The printed proof has four steps.

1. Without loss of generality each `C_a` is cofibrant. Here: a projectively cofibrant replacement
   `C' ⟶ C` in `Fun(A, Cat_S)` has cofibrant values, is a componentwise weak equivalence and
   satisfies hypothesis (b) exactly when `C` does
   (`exists_cofibrantReplacement_indexDiagram`); homotopy colimit cocones and homotopy limit
   cones at the top are invariant under componentwise weak equivalences
   (`isHomotopyColimit_topCocone_iff`, and `isHomotopyLimit_topCone_iff` on main). Not formalized:
   that the localized diagrams of `C` and of `C'` are componentwise weakly equivalent (in the
   printed proof, Proposition A.3.3.8 and Lemma A.3.6.17 for the large categories `𝒜_f^{C_a}`).
   So the corollary below assumes that every `C_a` is cofibrant.
2. There is a regular cardinal `κ`, depending only on `A` and `S`, such that homotopy limit
   diagrams in `Fun(Aᵒᵖ, Cat_S)` are stable under `κ`-filtered colimits
   (`exists_isHomotopyLimit_topCone_stable`, from
   `exists_isHomotopyLimit_stable_cardinalFiltered`).
3. `𝒜` is a `κ`-filtered union of small full subcategories which are `C_a`-chunks for every `a`
   (`SimultaneousChunk`, `isCardinalFiltered_simultaneousChunk`, `SimultaneousChunk.exists_mem`).
4. Apply Proposition A.3.6.16 to each such chunk and pass to the colimit
   (`localizedChunkLimits_of_localizedChunkLimitStatement`).

Proposition A.3.6.16 is not proved here; it is the hypothesis `LocalizedChunkLimitStatement`.
Its conclusion concerns the diagrams `a ↦ U_f^{C_a}[W_a⁻¹]` for a small chunk `U`. Their
functorial construction is part of the proof of A.3.6.16 and is not on main, so the results here
take the localized chunk diagrams as a functor `Z` on the simultaneous chunks, ordered by
inclusion, and use nothing about `Z` except the statement of A.3.6.16.

The categories `𝒜_f^{C_a}[W_a⁻¹]` themselves are not small, so they are not objects of `Cat_S`
for the universes of `S`; the printed proof passes to a larger universe, noting that the cardinal
does not change. Here the conclusion is stated for every small
`κ`-filtered family of simultaneous chunks: the colimit of their localized diagrams is a homotopy
limit diagram. Together with the fact that the simultaneous chunks form a `κ`-filtered poset
exhausting `𝒜`, this is the content of the printed proof below the universe enlargement.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory

universe w u a

namespace HigherToposTheory

noncomputable section

open WeakExponentialLimit

/-! ### Step (2) for diagrams indexed by a partially ordered set with a largest element -/

section PosetDiagrams

variable {M : Type u} [Category.{w} M] [ModelCategory M] [IsLocallyPresentable.{w} M]

/-- **Step (2) of the proof of HTT Corollary A.3.6.18.** Let `M` be a combinatorial model
category and `A` a small partially ordered set with a largest element. There is a regular cardinal
`κ₀`, depending only on `M` and `A`, such that for every regular `κ ≥ κ₀` the diagrams
`Z : Aᵒᵖ ⥤ M` exhibiting `Z(⊤)` as a homotopy limit of their restriction to `A₀ = A \ {⊤}` are
stable under `κ`-filtered colimits in `Fun(Aᵒᵖ, M)`. Also, the weak equivalences of `M` are stable
under `κ`-filtered colimits. -/
theorem exists_isHomotopyLimit_topCone_stable (I G : MorphismProperty M) [IsSmall.{w} I]
    [IsSmall.{w} G] (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)
    (A : Type w) [PartialOrder A] [OrderTop A] :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := M)
    ∃ κ₀ : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ],
        (weakEquivalences M).IsStableUnderColimitsOfShape J ∧
        ∀ (Z : J ⥤ Aᵒᵖ ⥤ M) (c : Cocone Z), IsColimit c →
          (∀ j, IsHomotopyLimit (topCone (Z.obj j))) → IsHomotopyLimit (topCone c.pt) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := M)
  obtain ⟨κ₁, h⟩ := exists_isHomotopyLimit_stable_cardinalFiltered I G hI hG (BelowTop A)ᵒᵖ
  have hIsat : cofibrations M = weakSaturation.{w} I := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable I, hI, trivialFibrations_llp]
  have hGsat : trivialCofibrations M = weakSaturation.{w} G := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable G, hG, fibrations_llp]
  obtain ⟨τ, _, -, -, hτ⟩ := smith_accessible_arrowClasses I G hIsat hGsat
  refine ⟨max κ₁ τ, fun κ _ hκ J _ _ ↦ ⟨?_, fun Z c hc hZ ↦ ?_⟩⟩
  · have : IsCardinalFiltered J τ := IsCardinalFiltered.of_le J ((le_max_right _ _).trans hκ)
    let := hτ.closedUnderColimits J
    exact isStableUnderColimitsOfShape_of_arrow _ J
  let R := (Functor.whiskeringLeft _ _ M).obj (belowTopInclusion (A := A)).op
  let E := (evaluation Aᵒᵖ M).obj (op ⊤)
  let π : (Z ⋙ E) ⋙ Functor.const (BelowTop A)ᵒᵖ ⟶ Z ⋙ R :=
    { app j := (topCone (Z.obj j)).π
      naturality j j' g := by
        ext k
        exact ((Z.map g).naturality _).symm }
  exact h κ ((le_max_left _ _).trans hκ) J (Z ⋙ R) (R.mapCocone c) (isColimitOfPreserves R hc)
    (Z ⋙ E) π (topCone c.pt) (E.mapCocone c).ι (isColimitOfPreserves E hc)
    (fun j k ↦ ((c.ι.app j).naturality _).symm) hZ

end PosetDiagrams

/-! ### Step (1): invariance and cofibrant replacement of the index diagram -/

section Invariance

variable {M : Type u} [Category.{w} M] [ModelCategory M] [IsLocallyPresentable.{w} M]
  {I G : MorphismProperty M} [IsSmall.{w} I] [IsSmall.{w} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

include hI hG in
/-- Two cocones related by a componentwise weak equivalence of diagrams and a weak equivalence of
their points, compatible with all legs, are homotopy colimits together. -/
theorem isHomotopyColimit_iff_of_weakEquivalence {J : Type w} [SmallCategory J]
    [HasColimitsOfShape J M] {F F' : J ⥤ M} (c : Cocone F) (c' : Cocone F') (φ : F ⟶ F')
    (e : c.pt ⟶ c'.pt) (hφ : ∀ j, WeakEquivalence (φ.app j)) (he : WeakEquivalence e)
    (w : ∀ j, c.ι.app j ≫ e = φ.app j ≫ c'.ι.app j) :
    IsHomotopyColimit c ↔ IsHomotopyColimit c' := by
  have := he
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hG F
  let R' : ProjectiveCofibrantReplacement F' :=
    ⟨R.diagram, R.hom ≫ φ, (diagramWeakEquivalences_iff _).2 (fun j ↦ by
      let := (diagramWeakEquivalences_iff _).1 R.weakEquivalence j
      change WeakEquivalence (R.hom.app j ≫ φ.app j)
      infer_instance), R.cofibrant⟩
  have hc : R'.comparison c' = R.comparison c ≫ e := by
    apply colimit.hom_ext
    intro j
    rw [R.ι_comparison_assoc, w]
    exact (R'.ι_comparison c' j).trans (Category.assoc _ _ _)
  rw [isHomotopyColimit_iff_of_projectiveReplacement hI hG c R,
    isHomotopyColimit_iff_of_projectiveReplacement hI hG c' R', hc, weakEquivalence_postcomp_iff]

include hI hG in
/-- Cocones at the greatest element are invariant under a componentwise weak equivalence of
covariant diagrams. -/
theorem isHomotopyColimit_topCocone_iff {A : Type w} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] {F F' : A ⥤ M} (φ : F ⟶ F')
    (hφ : ∀ a, WeakEquivalence (φ.app a)) :
    IsHomotopyColimit (topCocone F) ↔ IsHomotopyColimit (topCocone F') := by
  exact isHomotopyColimit_iff_of_weakEquivalence hI hG (topCocone F) (topCocone F')
    (Functor.whiskerLeft belowTopInclusion φ) (φ.app ⊤) (fun a ↦ hφ _) (hφ ⊤)
    (fun a ↦ φ.naturality _)

include hI hG in
/-- **Step (1) of the proof of HTT Corollary A.3.6.18.** A diagram `C : A ⥤ M` indexed by a
partially ordered set with a largest element has a projectively cofibrant replacement
`f : C' ⟶ C`: each `C'(a)` is cofibrant, each `f_a` is a weak equivalence, and `C'` exhibits
`C'(⊤)` as a homotopy colimit of its restriction exactly when `C` does. -/
theorem exists_cofibrantReplacement_indexDiagram {A : Type w} [PartialOrder A] [OrderTop A]
    (C : A ⥤ M) :
    ∃ (C' : A ⥤ M) (f : C' ⟶ C), (∀ a, IsCofibrant (C'.obj a)) ∧
      (∀ a, WeakEquivalence (f.app a)) ∧
      (IsHomotopyColimit (topCocone C') ↔ IsHomotopyColimit (topCocone C)) := by
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hG C
  have hf (a : A) : WeakEquivalence (R.hom.app a) :=
    (diagramWeakEquivalences_iff _).1 R.weakEquivalence a
  refine ⟨R.diagram, R.hom, fun a ↦ ?_, hf, isHomotopyColimit_topCocone_iff hI hG R.hom hf⟩
  let P := projectiveDiagramModelCategory A M I G hI hG
  obtain ⟨-, -, hcof⟩ := projectiveDiagramModelCategory_classes (J := A) I G hI hG
  have hle := (projectiveDiagramCofibrationGeneration P hcof I hI).2.1
  have h := (injectiveCofibrations_iff _).1 (hle _ R.cofibrant) a
  exact (isCofibrant_iff_of_isInitial _ initialIsInitial).2 h

end Invariance

/-! ### Steps (3) and (4) -/

section Corollary

open EnrichedModel

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  (hS : IsExcellentModelCategory S)
  (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
  [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]

/-- The small full subcategories of `𝒜` which are chunks and `C_a`-chunks for every `a ∈ A`,
ordered by inclusion. -/
abbrev IndexChunk : Type a := SimultaneousChunk S 𝒜 (fun a : A ↦ (C.obj a : Type w))

/-- **The statement of HTT Proposition A.3.6.16** (printed pp. 903–904), for given localized chunk
diagrams `Z`, where `Z U` stands for the diagram `a ↦ U_f^{C_a}[W_a⁻¹]` in `Fun(Aᵒᵖ, Cat_S)`.
Let `U` be a chunk such that

* (a) each `C_a` is cofibrant and `U` is a `C_a`-chunk,
* (b) `C` exhibits `C_∞` as a homotopy colimit of its restriction to `A₀ = A \ {∞}`,
* (c) `U` is small.

Then `Z U` exhibits `Z U (∞)` as a homotopy limit of its restriction to `A₀`. In `IndexChunk` the
chunk conditions of (a) and the smallness (c) are part of the data of `U`. -/
def LocalizedChunkLimitStatement (Z : IndexChunk 𝒜 C ⥤ (Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S)) : Prop :=
  letI := hS.enrichedModel
  letI := hS.hasColimitsOfSize_enrichedCat
  letI := hS.isLocallyPresentable_enrichedCat
  letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  ∀ U : IndexChunk 𝒜 C, (∀ a, IsCofibrant (C.obj a)) → IsHomotopyColimit (topCocone C) →
    IsHomotopyLimit (topCone (Z.obj U))

/-- **HTT Corollary A.3.6.18, assuming Proposition A.3.6.16** (printed p. 905). Let `S` be an
excellent model category whose monoidal structure is the Cartesian product, `𝒜` a combinatorial
`S`-enriched model category, `A` a partially ordered set with a largest element and `C` a diagram
of cofibrant small `S`-enriched categories which exhibits `C_∞` as a homotopy colimit of its
restriction to `A₀`. Let `Z` be localized chunk diagrams for which the statement of Proposition
A.3.6.16 holds. Then there is a regular cardinal `κ₀`, depending only on `A` and `S`, such that for
every regular `κ ≥ κ₀`:

* the small chunks of `𝒜` which are `C_a`-chunks for all `a` form a `κ`-filtered poset,
* they exhaust `𝒜`,
* for every small `κ`-filtered family of them, the colimit of their localized diagrams exhibits
  its value at `∞` as a homotopy limit of its restriction to `A₀`.

The printed proof concludes by taking the colimit over all such chunks, which is a colimit in a
larger universe; see the module documentation. -/
theorem localizedChunkLimits_of_localizedChunkLimitStatement
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    (Z : IndexChunk 𝒜 C ⥤ (Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S))
    (h16 : LocalizedChunkLimitStatement hS 𝒜 C Z)
    (hcof : letI := hS.enrichedModel; ∀ a, IsCofibrant (C.obj a))
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
    ∃ κ₀ : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalFiltered (IndexChunk 𝒜 C) κ ∧ (∀ X : 𝒜, ∃ U : IndexChunk 𝒜 C, U.1 X) ∧
      ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ IndexChunk 𝒜 C)
        (c : Cocone (D ⋙ Z)), IsColimit c → IsHomotopyLimit (topCone c.pt) := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  obtain ⟨I, G, hIs, hGs, hI, hG⟩ := hS.enrichedModel_exists_rlpGenerators
  let := hIs
  let := hGs
  obtain ⟨κ₀, h⟩ := exists_isHomotopyLimit_topCone_stable I G hI hG A
  exact ⟨κ₀, fun κ _ hκ ↦ ⟨isCardinalFiltered_simultaneousChunk hS hA hAe hP κ,
    SimultaneousChunk.exists_mem hS hA hAe hP,
    fun J _ _ D c hc ↦ (h κ hκ J).2 (D ⋙ Z) c hc (fun j ↦ h16 _ hcof hb)⟩⟩

end Corollary

end

end HigherToposTheory
