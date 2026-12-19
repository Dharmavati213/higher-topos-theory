module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The suffix filtration of a full simplicial subcategory

[HTT Lemma 4.3.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=292)
(April 2017, printed pp. 274–277) cuts every simplex outside a full
subcategory at its first outside vertex. The cells of the resulting
filtration are the joins of the relative links with these suffixes. Lemma
4.3.2.13 uses the same filtration for pointwise Kan-extension existence.

The boundary of a cell lies in any stage containing all smaller suffix
indices. For a new nondegenerate index, each interior simplex has the
actual first-outside cut of its image. The cut and the surjective suffix
operator recover the cell simplex, and its image is outside the previous
stage. The degreewise pushout argument follows the reduction to sets in
the Book's `DiagramDecomposition.isPushout_cell`.

The degenerate successor still needs the comparison with the union of
the relative links of its proper degeneracy quotients. That comparison is
the next input needed for the global extension of Lemma 4.3.2.13.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B : SSet.{u}}

/-- The object at a vertex of a simplex. -/
@[expose]
def vertexAt {n : ℕ} (x : B _⦋n⦌) (a : Fin (n + 1)) : B.HomotopyCategory :=
  SSet.HomotopyCategory.mk (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op x)

@[simp]
theorem vertexAt_map {m n : ℕ} (x : B _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (a : Fin (m + 1)) :
    vertexAt (B.map f.op x) a = vertexAt x (f.toOrderHom a) := by
  unfold vertexAt
  rw [← Functor.map_comp_apply, ← op_comp]
  congr 2

/-- The first vertex of a simplex outside the full subcategory on `P`. -/
@[expose]
def IsFirstOutside (P : ObjectProperty B.HomotopyCategory)
    {n : ℕ} (x : B _⦋n⦌) (a : Fin (n + 1)) : Prop :=
  ¬ P (vertexAt x a) ∧ ∀ b, b < a → P (vertexAt x b)

theorem IsFirstOutside.unique {P : ObjectProperty B.HomotopyCategory}
    {n : ℕ} {x : B _⦋n⦌} {a b : Fin (n + 1)}
    (ha : IsFirstOutside P x a) (hb : IsFirstOutside P x b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (ha.1 (hb.2 a h)).elim
  · exact h
  · exact (hb.1 (ha.2 b h)).elim

theorem mem_fullSubcategory_iff_forall_vertexAt (P : ObjectProperty B.HomotopyCategory)
    {n : ℕ} (x : B _⦋n⦌) :
    x ∈ (fullSubcategory B P).obj (op ⦋n⦌) ↔ ∀ a, P (vertexAt x a) := by
  rw [mem_fullSubcategory_obj]
  constructor
  · intro h a
    exact h (SimplexCategory.const ⦋0⦌ ⦋n⦌ a)
  · intro h v
    have hv : v = SimplexCategory.const ⦋0⦌ ⦋n⦌ (v.toOrderHom 0) :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [hv]
    exact h _

theorem existsUnique_firstOutside (P : ObjectProperty B.HomotopyCategory)
    {n : ℕ} {x : B _⦋n⦌} (hx : x ∉ (fullSubcategory B P).obj (op ⦋n⦌)) :
    ∃! a, IsFirstOutside P x a := by
  classical
  rw [mem_fullSubcategory_iff_forall_vertexAt] at hx
  obtain ⟨b, hb⟩ := not_forall.mp hx
  let K := Finset.univ.filter (fun a : Fin (n + 1) ↦ ¬ P (vertexAt x a))
  have hK : K.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let a := K.min' hK
  have ha : IsFirstOutside P x a := by
    refine ⟨(Finset.mem_filter.mp (K.min'_mem hK)).2, fun j hj ↦ ?_⟩
    by_contra h
    have hm : j ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact (not_lt_of_ge (K.min'_le j hm)) hj
  exact ⟨a, ha, fun j hj ↦ hj.unique ha⟩

/-- The final interval beginning at `a` in a standard simplex. -/
@[expose]
def suffixInclusion {n : ℕ} (a : Fin (n + 1)) : ⦋n - a.val⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨a.val + j.val, by
      change a.val + j.val < n + 1
      have hj : j.val < n - a.val + 1 := j.isLt
      have ha := a.isLt
      omega⟩,
      fun j k h ↦ by exact Nat.add_le_add_left h _⟩

@[simp]
theorem suffixInclusion_apply_val {n : ℕ} (a : Fin (n + 1)) (j : Fin (n - a.val + 1)) :
    ((suffixInclusion a).toOrderHom j).val = a.val + j.val := rfl

/-- The actual suffix simplex beginning at the selected vertex. -/
abbrev suffix {n : ℕ} (x : B _⦋n⦌) (a : Fin (n + 1)) : B _⦋n - a.val⦌ :=
  B.map (suffixInclusion a).op x

/-- A suffix at a first outside vertex starts outside the subcategory. -/
theorem IsFirstOutside.suffix_starts_outside {P : ObjectProperty B.HomotopyCategory}
    {n : ℕ} {x : B _⦋n⦌} {a : Fin (n + 1)} (ha : IsFirstOutside P x a) :
    ¬ P (vertexAt (suffix x a) 0) := by
  rw [vertexAt_map, show (suffixInclusion a).toOrderHom 0 = a from Fin.ext (Nat.add_zero _)]
  exact ha.1

theorem IsFirstOutside.le_image {P : ObjectProperty B.HomotopyCategory}
    {m n : ℕ} {x : B _⦋n⦌} {a : Fin (n + 1)} (ha : IsFirstOutside P x a)
    (f : ⦋m⦌ ⟶ ⦋n⦌) {b : Fin (m + 1)} (hb : IsFirstOutside P (B.map f.op x) b) :
    a ≤ f.toOrderHom b := by
  by_contra! h
  exact hb.1 (by simpa only [vertexAt_map] using ha.2 _ h)

/-- A simplex operator induces a map of final intervals whenever the first
selected vertex maps into the target interval. -/
@[expose]
def suffixOperator {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : Fin (n + 1)) (b : Fin (m + 1)) :
    ⦋m - b.val⦌ ⟶ ⦋n - a.val⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨(f.toOrderHom ((suffixInclusion b).toOrderHom j)).val - a.val, by
      change (f.toOrderHom ((suffixInclusion b).toOrderHom j)).val - a.val < n - a.val + 1
      have h : (f.toOrderHom ((suffixInclusion b).toOrderHom j)).val < n + 1 :=
        (f.toOrderHom ((suffixInclusion b).toOrderHom j)).isLt
      omega⟩,
      fun j k hj ↦ Nat.sub_le_sub_right
        (f.toOrderHom.monotone ((suffixInclusion b).toOrderHom.monotone hj)) _⟩

/-- Restricting a simplex and then taking the suffix uses the literal induced
operator on the original suffix. -/
theorem suffixInclusion_comp {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : Fin (n + 1)) (b : Fin (m + 1)) (h : a ≤ f.toOrderHom b) :
    suffixInclusion b ≫ f = suffixOperator f a b ≫ suffixInclusion a := by
  ext j : 3
  apply Fin.ext
  have hb : b ≤ (suffixInclusion b).toOrderHom j := Nat.le_add_right _ _
  have hle := h.trans (f.toOrderHom.monotone hb)
  change (f.toOrderHom ((suffixInclusion b).toOrderHom j)).val =
    a.val + ((f.toOrderHom ((suffixInclusion b).toOrderHom j)).val - a.val)
  exact (Nat.add_sub_of_le hle).symm

theorem suffix_map {m n : ℕ} (x : B _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : Fin (n + 1)) (b : Fin (m + 1)) (h : a ≤ f.toOrderHom b) :
    suffix (B.map f.op x) b = B.map (suffixOperator f a b).op (suffix x a) := by
  simp only [← Functor.map_comp_apply, ← op_comp, suffixInclusion_comp f a b h]

/-- A surjective operator sends the first outside vertex of the degenerate
simplex to the first outside vertex of the original simplex. -/
theorem IsFirstOutside.image_eq_of_surjective {P : ObjectProperty B.HomotopyCategory}
    {m n : ℕ} {x : B _⦋n⦌} {a : Fin (n + 1)} (ha : IsFirstOutside P x a)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : Function.Surjective f.toOrderHom)
    {b : Fin (m + 1)} (hb : IsFirstOutside P (B.map f.op x) b) :
    f.toOrderHom b = a := by
  obtain ⟨j, hj⟩ := hf a
  have hbj : b ≤ j := by
    by_contra! h
    exact ha.1 (by simpa only [vertexAt_map, hj] using hb.2 j h)
  exact le_antisymm (hj ▸ f.toOrderHom.monotone hbj) (ha.le_image f hb)

/-- A degeneracy induces a surjective operator on the actual suffixes. -/
theorem IsFirstOutside.suffixOperator_surjective {P : ObjectProperty B.HomotopyCategory}
    {m n : ℕ} {x : B _⦋n⦌} {a : Fin (n + 1)} (ha : IsFirstOutside P x a)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : Function.Surjective f.toOrderHom)
    {b : Fin (m + 1)} (hb : IsFirstOutside P (B.map f.op x) b) :
    Function.Surjective (suffixOperator f a b).toOrderHom := by
  intro j
  obtain ⟨r, hr⟩ := hf ((suffixInclusion a).toOrderHom j)
  have hba := ha.image_eq_of_surjective f hf hb
  have hbr : b ≤ r := by
    by_contra! h
    have hle : f.toOrderHom r ≤ a := hba ▸ f.toOrderHom.monotone (le_of_lt h)
    have hge : a ≤ f.toOrderHom r := by rw [hr]; exact Nat.le_add_right _ _
    have he := le_antisymm hle hge
    exact ha.1 (by simpa only [vertexAt_map, he] using hb.2 r h)
  let t : Fin (m - b.val + 1) := ⟨r.val - b.val, by have := r.isLt; omega⟩
  have ht : (suffixInclusion b).toOrderHom t = r := Fin.ext (Nat.add_sub_of_le hbr)
  refine ⟨t, Fin.ext ?_⟩
  change (f.toOrderHom ((suffixInclusion b).toOrderHom t)).val - a.val = j.val
  rw [ht, hr, suffixInclusion_apply_val, Nat.add_sub_cancel_left]

/-- Every degeneracy of an outside simplex has a first outside vertex. -/
theorem IsFirstOutside.exists_firstOutside_map_of_surjective
    {P : ObjectProperty B.HomotopyCategory}
    {m n : ℕ} {x : B _⦋n⦌} {a : Fin (n + 1)} (ha : IsFirstOutside P x a)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : Function.Surjective f.toOrderHom) :
    ∃! b, IsFirstOutside P (B.map f.op x) b := by
  apply existsUnique_firstOutside P
  rw [mem_fullSubcategory_iff_forall_vertexAt]
  obtain ⟨b, hb⟩ := hf a
  exact fun h ↦ ha.1 (by simpa only [vertexAt_map, hb] using h b)

/-- On a probe, the relative link classifies join maps with the stated
right restriction and the stated lift of their left restriction. -/
theorem existsUnique_linkProbe {A S T : SSet.{u}} (i : A ⟶ B) (σ : S ⟶ B)
    (p : T ⟶ A) (f : simplicialJoin T S ⟶ B)
    (hl : simplicialJoinInl T S ≫ f = p ≫ i)
    (hr : simplicialJoinInr T S ≫ f = σ) :
    ∃! x : T ⟶ relativeLink i σ, x ≫ linkProjection i σ = p ∧
      simplicialJoinBifunctor.map (x ×ₘ 𝟙 S) ≫ linkEvaluation i σ = f := by
  let y := (simplicialOvercategoryHomEquiv σ T).symm ⟨f, hr⟩
  have hc : y ≫ simplicialOvercategoryProjection σ = p ≫ i := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hl
  let x := pullback.lift y p hc
  refine ⟨x, ⟨pullback.lift_snd _ _ _, ?_⟩, fun z hz ↦ ?_⟩
  · rw [linkEvaluation_on_probe, pullback.lift_fst, Equiv.apply_symm_apply]
  · apply pullback.hom_ext
    · change z ≫ pullback.fst _ _ = x ≫ pullback.fst _ _
      rw [show x ≫ pullback.fst _ _ = y from pullback.lift_fst _ _ _]
      apply (simplicialOvercategoryHomEquiv σ T).injective
      apply Subtype.ext
      rw [← linkEvaluation_on_probe, hz.2, Equiv.apply_symm_apply]
    · exact hz.1.trans (pullback.lift_snd _ _ _).symm

open AugmentedSimplexCategory (inl' inr' inl'_eval inr'_eval)
open LeanFormalizations.Quasicategories
  (sameColor_induction splice splice_left splice_right color endpoint inr_color inl_color
   pre_endpoint block_cases)

private theorem exists_lift_of_mem_fullSubcategory (P : ObjectProperty B.HomotopyCategory)
    {n : ℕ} {x : B _⦋n⦌} (hx : x ∈ (fullSubcategory B P).obj (op ⦋n⦌)) :
    ∃ f : (Δ[n] : SSet.{u}) ⟶ (fullSubcategory B P : SSet.{u}),
      f ≫ (fullSubcategory B P).ι = SSet.yonedaEquiv.symm x := by
  refine ⟨SSet.yonedaEquiv.symm ⟨x, hx⟩, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The map from the second block of a partitioned simplex. -/
abbrev blockSuffix {p q : ℕ} (x : B _⦋p + q + 1⦌) : (Δ[q] : SSet.{u}) ⟶ B :=
  SSet.yonedaEquiv.symm (B.map (inr' ⦋p⦌ ⦋q⦌).op x)

/-- The selected cut of a simplex is represented by the actual relative link
of its right block. The link point and its lifted prefix are uniquely determined
by the joined simplex. -/
theorem existsUnique_mixedCellProbe (P : ObjectProperty B.HomotopyCategory)
    {p q : ℕ} (x : B _⦋p + q + 1⦌)
    (hpre : ∀ a : Fin (p + 1), P (vertexAt x ((inl' ⦋p⦌ ⦋q⦌).toOrderHom a))) :
    ∃! z : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι
        (blockSuffix x),
      simplicialJoinBifunctor.map (z ×ₘ 𝟙 (Δ[q] : SSet.{u})) ≫
          linkEvaluation (fullSubcategory B P).ι
            (blockSuffix x) =
        (simplicialJoinStdIso p q).hom ≫ SSet.yonedaEquiv.symm x := by
  let i := (fullSubcategory B P).ι
  let σ := blockSuffix x
  let f := (simplicialJoinStdIso p q).hom ≫ SSet.yonedaEquiv.symm x
  have hm : B.map (inl' ⦋p⦌ ⦋q⦌).op x ∈ (fullSubcategory B P).obj (op ⦋p⦌) := by
    rw [mem_fullSubcategory_iff_forall_vertexAt]
    simpa only [vertexAt_map] using hpre
  obtain ⟨a, ha⟩ := exists_lift_of_mem_fullSubcategory P hm
  have hl : simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ f = a ≫ i := by
    dsimp only [f, i]
    rw [← Category.assoc, simplicialJoinStdIso_inl, SSet.yonedaEquiv_symm_naturality_left, ha]
  have hr : simplicialJoinInr (Δ[p] : SSet.{u}) Δ[q] ≫ f = σ := by
    dsimp only [f, σ]
    rw [← Category.assoc, simplicialJoinStdIso_inr, SSet.yonedaEquiv_symm_naturality_left]
  have h : ∀ z : (Δ[p] : SSet.{u}) ⟶ relativeLink i σ,
      simplicialJoinBifunctor.map (z ×ₘ 𝟙 (Δ[q] : SSet.{u})) ≫ linkEvaluation i σ = f →
      z ≫ linkProjection i σ = a := by
    intro z hz
    apply (cancel_mono i).1
    have e := congrArg (simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ ·) hz
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl, hl] at e
    simpa only [Category.assoc] using e
  obtain ⟨z, hz, hu⟩ := existsUnique_linkProbe i σ a f hl hr
  exact ⟨z, hz.2, fun z' hz' ↦ hu z' ⟨h z' hz', hz'⟩⟩

/-- An outside-starting simplex is one of the suffixes indexing the
filtration. Degenerate simplices are included among the indices. -/
abbrev OutsideSimplex (P : ObjectProperty B.HomotopyCategory) :=
  Σ n : ℕ, { x : B _⦋n⦌ // ¬ P (vertexAt x 0) }

/-- The map from the cell of an outside-starting simplex to the ambient
simplicial set. -/
abbrev outsideCellEvaluation (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :
    simplicialJoin (relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)) Δ[s.1] ⟶ B :=
  linkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)

/-- The simplicial stage generated by the chosen suffix cells and the full
subcategory. With a dimension-compatible well-order, its initial segments
give increasing stages. -/
def suffixStage (P : ObjectProperty B.HomotopyCategory) (U : Set (OutsideSimplex P)) :
    B.Subcomplex :=
  fullSubcategory B P ⊔ ⨆ s : U, SSet.Subcomplex.range (outsideCellEvaluation P s.val)

theorem suffixStage_mono (P : ObjectProperty B.HomotopyCategory) :
    Monotone (suffixStage P) := by
  intro U V h
  unfold suffixStage
  refine sup_le_sup le_rfl (iSup_le fun s ↦ ?_)
  exact le_iSup_of_le ⟨s.val, h s.property⟩ le_rfl

@[simp]
theorem suffixStage_empty (P : ObjectProperty B.HomotopyCategory) :
    suffixStage P ∅ = fullSubcategory B P := by
  unfold suffixStage
  apply sup_eq_left.mpr
  exact iSup_le fun s ↦ s.property.elim

theorem range_outsideCellEvaluation_le (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : U) :
    SSet.Subcomplex.range (outsideCellEvaluation P s.val) ≤ suffixStage P U := by
  unfold suffixStage
  exact (le_iSup (fun t : U ↦ SSet.Subcomplex.range (outsideCellEvaluation P t.val)) s).trans
    le_sup_right

/-- Taking a nonempty union of suffix index sets takes the corresponding
union of simplicial stages. This applies to limit stages of a filtration. -/
theorem suffixStage_iUnion (P : ObjectProperty B.HomotopyCategory)
    {I : Type*} [Nonempty I] (U : I → Set (OutsideSimplex P)) :
    suffixStage P (⋃ i, U i) = ⨆ i, suffixStage P (U i) := by
  apply le_antisymm
  · unfold suffixStage
    apply sup_le
    · obtain ⟨i⟩ := ‹Nonempty I›
      exact le_sup_left.trans (le_iSup (fun i ↦ fullSubcategory B P ⊔
        ⨆ s : U i, SSet.Subcomplex.range (outsideCellEvaluation P s.val)) i)
    · apply iSup_le
      intro t
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp t.property
      exact (range_outsideCellEvaluation_le P ⟨t.val, hi⟩).trans (le_iSup (fun i ↦ suffixStage P (U i)) i)
  · exact iSup_le fun i ↦ suffixStage_mono P (Set.subset_iUnion U i)

theorem suffixStage_insert (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P)
    (U : Set (OutsideSimplex P)) :
    suffixStage P (insert s U) = suffixStage P U ⊔
      SSet.Subcomplex.range (outsideCellEvaluation P s) := by
  apply le_antisymm
  · unfold suffixStage
    apply sup_le
    · exact le_sup_left.trans le_sup_left
    · apply iSup_le
      intro t
      rcases (Set.mem_insert_iff.mp t.property) with h | h
      · change SSet.Subcomplex.range (outsideCellEvaluation P t.val) ≤ _
        rw [h]
        exact le_sup_right
      · exact (range_outsideCellEvaluation_le P ⟨t.val, h⟩).trans le_sup_left
  · apply sup_le
    · exact suffixStage_mono P (Set.subset_insert s U)
    · exact range_outsideCellEvaluation_le P ⟨s, Set.mem_insert s U⟩

/-- Every simplex whose first vertex lies outside lies in its own cell
through the literal inclusion of the cell's right block. -/
theorem mem_suffixStage_of_outside_zero (P : ObjectProperty B.HomotopyCategory)
    {n : ℕ} {x : B _⦋n⦌} (h : ¬ P (vertexAt x 0)) (U : Set (OutsideSimplex P))
    (hx : (⟨n, ⟨x, h⟩⟩ : OutsideSimplex P) ∈ U) :
    x ∈ (suffixStage P U).obj (op ⦋n⦌) := by
  apply range_outsideCellEvaluation_le P ⟨⟨n, ⟨x, h⟩⟩, hx⟩
  let σ : (Δ[n] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let y := simplicialJoinInr (relativeLink (fullSubcategory B P).ι σ) (Δ[n] : SSet.{u})
  refine ⟨SSet.yonedaEquiv y, ?_⟩
  change ((outsideCellEvaluation P ⟨n, ⟨x, h⟩⟩).app _ (SSet.yonedaEquiv y)) = x
  rw [← SSet.yonedaEquiv_comp, linkEvaluation_inr, Equiv.apply_symm_apply]

/-- A simplex with a nonempty initial block in the full subcategory belongs
to the cell of its right block when that block begins outside. -/
theorem mem_suffixStage_of_mixed (P : ObjectProperty B.HomotopyCategory)
    {p q : ℕ} (x : B _⦋p + q + 1⦌)
    (hpre : ∀ a : Fin (p + 1), P (vertexAt x ((inl' ⦋p⦌ ⦋q⦌).toOrderHom a)))
    (hout : ¬ P (vertexAt (B.map (inr' ⦋p⦌ ⦋q⦌).op x) 0))
    (U : Set (OutsideSimplex P)) (hs : (⟨q, ⟨B.map (inr' ⦋p⦌ ⦋q⦌).op x, hout⟩⟩ :
      OutsideSimplex P) ∈ U) : x ∈ (suffixStage P U).obj (op ⦋p + q + 1⦌) := by
  obtain ⟨z, hz, _⟩ := existsUnique_mixedCellProbe P x hpre
  let s : U := ⟨⟨q, ⟨B.map (inr' ⦋p⦌ ⦋q⦌).op x, hout⟩⟩, hs⟩
  apply range_outsideCellEvaluation_le P s
  let y := (simplicialJoinStdIso p q).inv ≫
    simplicialJoinBifunctor.map (z ×ₘ 𝟙 (Δ[q] : SSet.{u}))
  refine ⟨SSet.yonedaEquiv y, ?_⟩
  change ((outsideCellEvaluation P s.val).app _ (SSet.yonedaEquiv y)) = x
  rw [← SSet.yonedaEquiv_comp]
  dsimp only [y, s, outsideCellEvaluation]
  rw [Category.assoc, hz, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- Restriction along a split epi is monic on the actual links. This
will be used for repeated right vertices in a nondegenerate cell. -/
theorem mono_linkRestrict_of_isSplitEpi {A S T : SSet.{u}} (i : A ⟶ B)
    (σ : S ⟶ B) (k : T ⟶ S) [IsSplitEpi k] : Mono (linkRestrict i σ k) := by
  obtain ⟨⟨s, hs⟩⟩ := IsSplitEpi.exists_splitEpi (f := k)
  constructor
  intro W x y h
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv σ W).injective
    apply Subtype.ext
    let a := simplicialJoinBifunctor.map (𝟙 W ×ₘ k)
    have ha : simplicialJoinBifunctor.map (𝟙 W ×ₘ s) ≫ a =
        𝟙 (simplicialJoin W S) := by
      dsimp only [a]
      rw [← Functor.map_comp, prod_comp, Category.id_comp, hs, ← prod_id]
      exact simplicialJoinBifunctor.map_id (W, S)
    have : IsSplitEpi a := IsSplitEpi.mk' ⟨_, ha⟩
    apply (cancel_epi a).1
    have hx := congrArg (· ≫ pullback.fst (simplicialOvercategoryProjection (k ≫ σ)) i) h
    simp only [Category.assoc, linkRestrict_fst] at hx
    have he := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (k ≫ σ) W z).val) hx
    rw [← Category.assoc x, ← Category.assoc y, simplicialOvercategoryHomEquiv_restrict,
      simplicialOvercategoryHomEquiv_restrict] at he
    exact he
  · have hx := congrArg (· ≫ linkProjection i (k ≫ σ)) h
    simpa only [Category.assoc, linkRestrict_projection] using hx

/-- For an inclusion the joined evaluation determines the actual link probe. -/
theorem linkProbe_injective {A S T : SSet.{u}} (i : A ⟶ B) [Mono i] (σ : S ⟶ B) :
    Function.Injective (fun x : T ⟶ relativeLink i σ ↦
      simplicialJoinBifunctor.map (x ×ₘ 𝟙 S) ≫ linkEvaluation i σ) := by
  intro x y h
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv σ T).injective
    apply Subtype.ext
    simpa only [← linkEvaluation_on_probe] using h
  · apply (cancel_mono i).1
    have h' := congrArg (simplicialJoinInl T S ≫ ·) h
    have e (w : T ⟶ relativeLink i σ) :
        simplicialJoinInl T S ≫
            (simplicialJoinBifunctor.map (w ×ₘ 𝟙 S) ≫ linkEvaluation i σ) =
          (w ≫ linkProjection i σ) ≫ i := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl,
        Category.assoc]
    rw [e, e] at h'
    exact h'

/-- The mixed simplex of the actual cell determined by a link probe and a
simplex operator into the right factor. -/
def mixedCellMap (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val))
    (k : ⦋q⦌ ⟶ ⦋s.1⦌) : (Δ[p + q + 1] : SSet.{u}) ⟶ B :=
  let f : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin
      (relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)) Δ[s.1] :=
    splice z (SSet.stdSimplex.map k)
  f ≫ outsideCellEvaluation P s

theorem mixedCellMap_prefix (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P)
    {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val))
    (k : ⦋q⦌ ⟶ ⦋s.1⦌) :
    SSet.stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ mixedCellMap P s z k =
      z ≫ linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val) ≫
        (fullSubcategory B P).ι := by
  let L := relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)
  let t : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin L Δ[s.1] :=
    splice z (SSet.stdSimplex.map k)
  have ht : SSet.stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t =
      z ≫ simplicialJoinInl L Δ[s.1] := splice_left z (SSet.stdSimplex.map k)
  change SSet.stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ (t ≫ outsideCellEvaluation P s) = _
  rw [← Category.assoc, ht, Category.assoc, linkEvaluation_inl]

theorem mixedCellMap_suffix (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P)
    {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val))
    (k : ⦋q⦌ ⟶ ⦋s.1⦌) :
    SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ mixedCellMap P s z k =
      SSet.yonedaEquiv.symm (B.map k.op s.2.val) := by
  let L := relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)
  let t : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin L Δ[s.1] :=
    splice z (SSet.stdSimplex.map k)
  have ht : SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t =
      SSet.stdSimplex.map k ≫ simplicialJoinInr L Δ[s.1] := splice_right z (SSet.stdSimplex.map k)
  change SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ (t ≫ outsideCellEvaluation P s) = _
  rw [← Category.assoc, ht, Category.assoc, linkEvaluation_inr, SSet.yonedaEquiv_symm_naturality_left]

/-- The block partition of an interior mixed simplex is its first outside
cut. A surjective right operator keeps the first vertex of the attached
suffix, even when later vertices lie in the full subcategory again. -/
theorem isFirstOutside_mixedCellMap (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P)
    {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val))
    (k : ⦋q⦌ ⟶ ⦋s.1⦌) (hk : Function.Surjective k.toOrderHom) :
    IsFirstOutside P (SSet.yonedaEquiv (mixedCellMap P s z k))
      ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0) := by
  let x := SSet.yonedaEquiv (mixedCellMap P s z k)
  have hs : B.map (inr' ⦋p⦌ ⦋q⦌).op x = B.map k.op s.2.val := by
    dsimp only [x]
    rw [SSet.yonedaEquiv_naturality, mixedCellMap_suffix, Equiv.apply_symm_apply]
  have hl : B.map (inl' ⦋p⦌ ⦋q⦌).op x ∈ (fullSubcategory B P).obj (op ⦋p⦌) := by
    dsimp only [x]
    rw [SSet.yonedaEquiv_naturality, mixedCellMap_prefix, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (z ≫ linkProjection (fullSubcategory B P).ι
      (SSet.yonedaEquiv.symm s.2.val))).property
  obtain ⟨j, hj⟩ := hk 0
  have hzero : k.toOrderHom 0 = 0 :=
    le_antisymm (hj ▸ k.toOrderHom.monotone (Fin.zero_le j)) (Fin.zero_le _)
  refine ⟨?_, ?_⟩
  · rw [← vertexAt_map, hs, vertexAt_map, hzero]
    exact s.2.property
  · intro a ha
    have hp : a.val < p + 1 := by
      have h := Fin.lt_def.mp ha
      rwa [inr'_eval] at h
    let b : Fin (p + 1) := ⟨a.val, hp⟩
    have hba : (inl' ⦋p⦌ ⦋q⦌).toOrderHom b = a := Fin.ext (by rw [inl'_eval]; rfl)
    rw [← hba, ← vertexAt_map]
    exact (mem_fullSubcategory_iff_forall_vertexAt P _).1 hl b

/-- In a fixed mixed cut of a nondegenerate cell, the image determines both
the link probe and the surjective right operator. -/
theorem mixedCellMap_injective_of_epi (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) (hnd : s.2.val ∈ B.nonDegenerate s.1) {p q : ℕ}
    {z z' : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)}
    {k k' : ⦋q⦌ ⟶ ⦋s.1⦌} [Epi k] [Epi k']
    (h : mixedCellMap P s z k = mixedCellMap P s z' k') : z = z' ∧ k = k' := by
  have hs := congrArg (SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ ·) h
  rw [mixedCellMap_suffix, mixedCellMap_suffix] at hs
  have he := SSet.yonedaEquiv.symm.injective hs
  have hk : k = k' := SSet.unique_nonDegenerate_map (X := B) (B.map k.op s.2.val)
    k ⟨s.2.val, hnd⟩ rfl k' ⟨s.2.val, hnd⟩ he
  subst k'
  refine ⟨?_, rfl⟩
  let i := (fullSubcategory B P).ι
  let σ : (Δ[s.1] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm s.2.val
  let f := SSet.stdSimplex.{u}.map k
  have := isSplitEpi_of_epi k
  have : IsSplitEpi f := inferInstanceAs (IsSplitEpi (SSet.stdSimplex.{u}.map k))
  have := mono_linkRestrict_of_isSplitEpi i σ f
  apply (cancel_mono (linkRestrict i σ f)).1
  apply linkProbe_injective i (f ≫ σ)
  let e : simplicialJoin (Δ[p] : SSet.{u}) Δ[q] ≅ Δ[p + q + 1] :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso p q
  have hn (w : (Δ[p] : SSet.{u}) ⟶ relativeLink i σ) :
      e.hom ≫ mixedCellMap P s w k =
        simplicialJoinBifunctor.map ((w ≫ linkRestrict i σ f) ×ₘ 𝟙 (Δ[q] : SSet.{u})) ≫
          linkEvaluation i (f ≫ σ) := by
    let t : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin (relativeLink i σ) Δ[s.1] := splice w f
    have ht : e.hom ≫ t = simplicialJoinBifunctor.map (w ×ₘ f) := by
      change (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).hom ≫ splice w f =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (w ×ₘ f)
      rw [splice, Iso.hom_inv_id_assoc]
    change e.hom ≫ (t ≫ linkEvaluation i σ) = _
    rw [← Category.assoc, ht]
    calc
      _ = simplicialJoinBifunctor.map (w ×ₘ 𝟙 (Δ[q] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ f) ≫ linkEvaluation i σ := by
        simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id,
          Category.id_comp]
      _ = _ := by
        rw [linkEvaluation_restrict]
        simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  dsimp only
  rw [← hn, ← hn, h]

/-- For a mixed simplex whose first outside vertex lies inside the right
block, the actual suffix factors through the original right operator. -/
theorem exists_suffix_factor_mixedCellMap (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val))
    (k : ⦋q⦌ ⟶ ⦋s.1⦌) {a : Fin (p + q + 1 + 1)}
    (ha : IsFirstOutside P (SSet.yonedaEquiv (mixedCellMap P s z k)) a) :
    ∃ f : ⦋p + q + 1 - a.val⦌ ⟶ ⦋s.1⦌,
      suffix (SSet.yonedaEquiv (mixedCellMap P s z k)) a = B.map f.op s.2.val := by
  let x := SSet.yonedaEquiv (mixedCellMap P s z k)
  have hs : B.map (inr' ⦋p⦌ ⦋q⦌).op x = B.map k.op s.2.val := by
    dsimp only [x]
    rw [SSet.yonedaEquiv_naturality, mixedCellMap_suffix, Equiv.apply_symm_apply]
  have hl : B.map (inl' ⦋p⦌ ⦋q⦌).op x ∈ (fullSubcategory B P).obj (op ⦋p⦌) := by
    dsimp only [x]
    rw [SSet.yonedaEquiv_naturality, mixedCellMap_prefix, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (z ≫ linkProjection (fullSubcategory B P).ι
      (SSet.yonedaEquiv.symm s.2.val))).property
  have hpa : p + 1 ≤ a.val := by
    by_contra! h
    let b : Fin (p + 1) := ⟨a.val, h⟩
    have hba : (inl' ⦋p⦌ ⦋q⦌).toOrderHom b = a := Fin.ext (by rw [inl'_eval]; rfl)
    exact ha.1 (by rw [← hba, ← vertexAt_map]; exact
      (mem_fullSubcategory_iff_forall_vertexAt P _).1 hl b)
  let f : ⦋p + q + 1 - a.val⦌ ⟶ ⦋q⦌ := SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨a.val + j.val - (p + 1), by
      change a.val + j.val - (p + 1) < q + 1
      have hj : j.val < p + q + 1 - a.val + 1 := j.isLt
      have ha := a.isLt
      omega⟩, fun _ _ h ↦ Nat.sub_le_sub_right (Nat.add_le_add_left h _) _⟩
  have hf : f ≫ inr' ⦋p⦌ ⦋q⦌ = suffixInclusion a := by
    ext j : 3
    apply Fin.ext
    change ((inr' ⦋p⦌ ⦋q⦌).toOrderHom (f.toOrderHom j)).val = a.val + j.val
    rw [inr'_eval]
    simp only [Fin.val_cast, Fin.val_natAdd]
    change p + 1 + (a.val + j.val - (p + 1)) = a.val + j.val
    omega
  refine ⟨f ≫ k, ?_⟩
  change B.map (suffixInclusion a).op x = _
  rw [← hf, op_comp, Functor.map_comp_apply, hs, ← Functor.map_comp_apply, ← op_comp]

/-- The actual first-outside suffix of any simplex in the image of a cell is
an operator on that cell's indexed simplex. -/
theorem exists_suffix_factor_of_mem_cellRange (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ} {x : B _⦋m⦌} {a : Fin (m + 1)}
    (hx : x ∈ (SSet.Subcomplex.range (outsideCellEvaluation P s)).obj (op ⦋m⦌))
    (ha : IsFirstOutside P x a) :
    ∃ f : ⦋m - a.val⦌ ⟶ ⦋s.1⦌, suffix x a = B.map f.op s.2.val := by
  obtain ⟨t, rfl⟩ := hx
  let w := SSet.yonedaEquiv.symm t
  have hw : SSet.yonedaEquiv (w ≫ outsideCellEvaluation P s) =
      (outsideCellEvaluation P s).app (op ⦋m⦌) t := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← hw] at ha ⊢
  let claim := fun n (t _ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin
    (relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)) Δ[s.1]) ↦
    ∀ a : Fin (n + 1), IsFirstOutside P (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a →
      ∃ f : ⦋n - a.val⦌ ⟶ ⦋s.1⦌,
        suffix (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a = B.map f.op s.2.val
  apply sameColor_induction claim ?_ ?_ ?_ w w rfl a ha
  · intro n y _ j hj
    exfalso
    change IsFirstOutside P (SSet.yonedaEquiv ((y ≫ simplicialJoinInl _ _) ≫
      outsideCellEvaluation P s)) j at hj
    rw [Category.assoc, linkEvaluation_inl, SSet.yonedaEquiv_comp] at hj
    exact hj.1 ((mem_fullSubcategory_iff_forall_vertexAt P _).1
      (SSet.yonedaEquiv (y ≫ linkProjection (fullSubcategory B P).ι
        (SSet.yonedaEquiv.symm s.2.val))).property j)
  · intro n y _ j _
    let k := SSet.stdSimplex.preimage y
    refine ⟨suffixInclusion j ≫ k, ?_⟩
    change suffix (SSet.yonedaEquiv ((y ≫ simplicialJoinInr _ _) ≫
      outsideCellEvaluation P s)) j = _
    rw [Category.assoc, linkEvaluation_inr,
      ← SSet.stdSimplex.map_preimage y, SSet.yonedaEquiv_symm_naturality_left,
      Equiv.apply_symm_apply]
    change B.map (suffixInclusion j).op (B.map k.op s.2.val) = _
    rw [← Functor.map_comp_apply, ← op_comp]
  · intro p q z _ y _ j hj
    let k := SSet.stdSimplex.preimage y
    have h : splice z y ≫ outsideCellEvaluation P s = mixedCellMap P s z k := by
      rw [mixedCellMap, SSet.stdSimplex.map_preimage]
      rfl
    erw [h] at hj ⊢
    exact exists_suffix_factor_mixedCellMap P s z k hj

/-- In a stage the actual suffix of an outside simplex is an operator on
at least one of the stage's indexing simplices. -/
theorem exists_suffix_factor_of_mem_stage (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {m : ℕ} {x : B _⦋m⦌} {a : Fin (m + 1)}
    (hx : x ∈ (suffixStage P U).obj (op ⦋m⦌)) (ha : IsFirstOutside P x a) :
    ∃ (s : U) (f : ⦋m - a.val⦌ ⟶ ⦋s.val.1⦌), suffix x a = B.map f.op s.val.2.val := by
  change x ∈ (fullSubcategory B P).obj _ ∪
    (⨆ s : U, SSet.Subcomplex.range (outsideCellEvaluation P s.val)).obj _ at hx
  rcases hx with hx | hx
  · exact (ha.1 ((mem_fullSubcategory_iff_forall_vertexAt P x).1 hx a)).elim
  · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨s, hs⟩ := hx
    obtain ⟨f, hf⟩ := exists_suffix_factor_of_mem_cellRange P s.val hs ha
    exact ⟨s, f, hf⟩

/-- If the stage contains all lower-dimensional suffix indices, a simplex
whose first-outside suffix has smaller dimension already lies in it. -/
theorem mem_suffixStage_of_suffix_dimension (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {d : ℕ} (hU : ∀ s : OutsideSimplex P, s.1 < d → s ∈ U)
    {n : ℕ} {x : B _⦋n⦌} {a : Fin (n + 1)} (ha : IsFirstOutside P x a)
    (hd : n - a.val < d) : x ∈ (suffixStage P U).obj (op ⦋n⦌) := by
  by_cases hzero : a = 0
  · subst a
    exact mem_suffixStage_of_outside_zero P ha.1 U (hU _ (by simpa using hd))
  have hpos : a.val ≠ 0 := fun h ↦ hzero (Fin.ext h)
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hn : p + 1 ≤ n := by have := a.isLt; omega
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hn
  have e : n = p + q + 1 := by omega
  clear hq
  subst n
  have hpre : ∀ j : Fin (p + 1), P (vertexAt x ((inl' ⦋p⦌ ⦋q⦌).toOrderHom j)) := by
    intro j
    exact ha.2 _ (show ((inl' ⦋p⦌ ⦋q⦌).toOrderHom j).val < a.val from by
      rw [inl'_eval, hp]
      exact j.isLt)
  have hout : ¬ P (vertexAt (B.map (inr' ⦋p⦌ ⦋q⦌).op x) 0) := by
    rw [vertexAt_map, show (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0 = a from Fin.ext (by
      rw [inr'_eval, hp]
      rfl)]
    exact ha.1
  exact mem_suffixStage_of_mixed P x hpre hout U (hU _ (by change q < d; omega))

/-- The stage containing all suffix cells is the whole simplicial set. -/
@[simp]
theorem suffixStage_univ (P : ObjectProperty B.HomotopyCategory) :
    suffixStage P Set.univ = ⊤ := by
  apply top_unique
  rintro ⟨⟨n⟩⟩ x _
  by_cases hm : x ∈ (fullSubcategory B P).obj (op ⦋n⦌)
  · exact Or.inl hm
  obtain ⟨a, ha, _⟩ := existsUnique_firstOutside P hm
  exact mem_suffixStage_of_suffix_dimension P (d := n + 1) (fun _ _ ↦ trivial)
    ha (by omega)

/-- A surjective pullback of a new nondegenerate suffix cannot be represented
by a cell index of no greater dimension in the preceding stage. -/
theorem not_mem_suffixStage_of_surjective_suffix (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U) (hnd : s.2.val ∈ B.nonDegenerate s.1)
    {m : ℕ} {x : B _⦋m⦌} {a : Fin (m + 1)} (ha : IsFirstOutside P x a)
    (g : ⦋m - a.val⦌ ⟶ ⦋s.1⦌) [Epi g] (hg : suffix x a = B.map g.op s.2.val) :
    x ∉ (suffixStage P U).obj (op ⦋m⦌) := by
  intro hx
  obtain ⟨t, f, hf⟩ := exists_suffix_factor_of_mem_stage P hx ha
  obtain ⟨⟨e, he⟩⟩ := isSplitEpi_of_epi g
  let k := e ≫ f
  have hk : B.map k.op t.val.2.val = s.2.val := by
    dsimp only [k]
    rw [op_comp, Functor.map_comp_apply, ← hf, hg, ← Functor.map_comp_apply, ← op_comp,
      he, op_id, Functor.map_id_apply]
  have : IsIso (factorThruImage k) := by
    rw [← image.fac k, op_comp, Functor.map_comp_apply] at hk
    exact B.isIso_of_nonDegenerate ⟨s.2.val, hnd⟩ (factorThruImage k) _ hk
  have : Mono k := by rw [← image.fac k]; infer_instance
  have hdim : s.1 = t.val.1 :=
    le_antisymm (SimplexCategory.len_le_of_mono k) (hd t.val t.property)
  rcases s with ⟨n, s⟩
  obtain ⟨⟨l, t⟩, ht⟩ := t
  change n = l at hdim
  subst l
  rw [SimplexCategory.eq_id_of_mono k, op_id, Functor.map_id_apply] at hk
  have ht' : (⟨n, t⟩ : OutsideSimplex P) = ⟨n, s⟩ :=
    congrArg (Sigma.mk n) (Subtype.ext hk)
  exact hs (ht' ▸ ht)

/-- The map from the actual joined boundary into the indexed cell. -/
abbrev outsideCellBoundary (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :
    simplicialJoin (relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val))
      (∂Δ[s.1] : SSet.{u}) ⟶
      simplicialJoin (relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)) Δ[s.1] :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary s.1).ι)

private theorem mem_stage_of_small_rightBlock (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {d p q : ℕ}
    (hU : ∀ t : OutsideSimplex P, t.1 < d → t ∈ U) (hq : q < d)
    (x : B _⦋p + q + 1⦌)
    (hx : B.map (inl' ⦋p⦌ ⦋q⦌).op x ∈ (fullSubcategory B P).obj (op ⦋p⦌)) :
    x ∈ (suffixStage P U).obj (op ⦋p + q + 1⦌) := by
  by_cases hm : x ∈ (fullSubcategory B P).obj (op ⦋p + q + 1⦌)
  · exact Or.inl hm
  obtain ⟨a, ha, _⟩ := existsUnique_firstOutside P hm
  have hpa : p + 1 ≤ a.val := by
    by_contra! h
    let b : Fin (p + 1) := ⟨a.val, h⟩
    have hba : (inl' ⦋p⦌ ⦋q⦌).toOrderHom b = a := Fin.ext (by rw [inl'_eval]; rfl)
    exact ha.1 (by rw [← hba, ← vertexAt_map]; exact
      (mem_fullSubcategory_iff_forall_vertexAt P _).1 hx b)
  exact mem_suffixStage_of_suffix_dimension P hU ha (by omega)

/-- Restricting the right simplex in a join restricts the full simplex along the joined ordinal map. -/
theorem splice_comp_right {L Y : SSet.{u}} {p q r : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ L) (k : ⦋q⦌ ⟶ ⦋r⦌) (y : (Δ[r] : SSet.{u}) ⟶ Y) :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso p q).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (z ×ₘ (SSet.stdSimplex.map k ≫ y)) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋p⦌) k) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso p r).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (z ×ₘ y) := by
  have he := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (𝟙 ⦋p⦌) k
  rw [SSet.stdSimplex.{u}.map_id ⦋p⦌] at he
  have h := congrArg (fun f ↦
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} p q).inv ≫ f ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} p r).inv) he
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  rw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

/-- When the earlier stage contains all smaller suffix indices, the joined
boundary of a cell lands there. This uses actual smaller simplices of the
right boundary, including their degeneracies. -/
theorem range_outsideCellBoundary_le_stage (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U) :
    SSet.Subcomplex.range (outsideCellBoundary P s ≫ outsideCellEvaluation P s) ≤
      suffixStage P U := by
  let L := relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)
  let R := (∂Δ[s.1] : SSet.{u})
  let E := outsideCellBoundary P s ≫ outsideCellEvaluation P s
  let W := suffixStage P U
  rintro ⟨⟨m⟩⟩ _ ⟨t, rfl⟩
  let w := SSet.yonedaEquiv.symm t
  change E.app (op ⦋m⦌) t ∈ W.obj (op ⦋m⦌)
  rw [← show SSet.yonedaEquiv w = t from Equiv.apply_symm_apply _ _, ← SSet.yonedaEquiv_comp]
  let claim := fun n (t _ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin L R) ↦
    SSet.yonedaEquiv (t ≫ E) ∈ W.obj (op ⦋n⦌)
  apply sameColor_induction claim ?_ ?_ ?_ w w rfl
  · intro n y _
    change SSet.yonedaEquiv ((y ≫ simplicialJoinInl L R) ≫ E) ∈ W.obj (op ⦋n⦌)
    dsimp only [E, outsideCellBoundary]
    rw [Category.assoc, ← Category.assoc (simplicialJoinInl L R), simplicialJoinInl_naturality,
      Category.id_comp, linkEvaluation_inl, SSet.yonedaEquiv_comp]
    apply Or.inl
    exact (SSet.yonedaEquiv (y ≫ linkProjection (fullSubcategory B P).ι
      (SSet.yonedaEquiv.symm s.2.val))).property
  · intro n y _
    let b := SSet.yonedaEquiv y
    obtain ⟨r, k, _, y₀, hy₀⟩ := R.exists_nonDegenerate b
    have hr := R.dim_lt_of_nonDegenerate y₀ s.1
    let y₁ : (Δ[r] : SSet.{u}) ⟶ R := SSet.yonedaEquiv.symm y₀.val
    have hy : y = SSet.stdSimplex.map k ≫ y₁ := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact hy₀
    change SSet.yonedaEquiv ((y ≫ simplicialJoinInr L R) ≫ E) ∈ W.obj (op ⦋n⦌)
    rw [hy, Category.assoc, Category.assoc, ← SSet.yonedaEquiv_naturality]
    apply W.map k.op
    let x := SSet.yonedaEquiv ((y₁ ≫ simplicialJoinInr L R) ≫ E)
    by_cases hx : x ∈ (fullSubcategory B P).obj (op ⦋r⦌)
    · exact Or.inl hx
    obtain ⟨a, ha, _⟩ := existsUnique_firstOutside P hx
    exact mem_suffixStage_of_suffix_dimension P hU ha (by omega)
  · intro p q z _ y _
    let b := SSet.yonedaEquiv y
    obtain ⟨r, k, _, y₀, hy₀⟩ := R.exists_nonDegenerate b
    have hr := R.dim_lt_of_nonDegenerate y₀ s.1
    let y₁ : (Δ[r] : SSet.{u}) ⟶ R := SSet.yonedaEquiv.symm y₀.val
    have hy : y = SSet.stdSimplex.map k ≫ y₁ := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact hy₀
    let w₁ : (Δ[p + r + 1] : SSet.{u}) ⟶ simplicialJoin L R := splice z y₁
    let k₁ := AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋p⦌) k
    let t : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin L R := splice z y
    have ht : t = SSet.stdSimplex.map k₁ ≫ w₁ := by
      dsimp only [t, w₁, k₁]
      rw [hy]
      exact splice_comp_right z k y₁
    change SSet.yonedaEquiv (t ≫ E) ∈ W.obj (op ⦋p + q + 1⦌)
    rw [ht, Category.assoc, ← SSet.yonedaEquiv_naturality]
    apply W.map k₁.op
    let x := SSet.yonedaEquiv (w₁ ≫ E)
    have hl₁ : SSet.stdSimplex.map (inl' ⦋p⦌ ⦋r⦌) ≫ w₁ =
        z ≫ simplicialJoinInl L R := splice_left z y₁
    have hx : B.map (inl' ⦋p⦌ ⦋r⦌).op x ∈ (fullSubcategory B P).obj (op ⦋p⦌) := by
      dsimp only [x, E, outsideCellBoundary]
      rw [SSet.yonedaEquiv_naturality, ← Category.assoc, hl₁, Category.assoc,
        ← Category.assoc (simplicialJoinInl L R), simplicialJoinInl_naturality, Category.id_comp,
        linkEvaluation_inl, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (z ≫ linkProjection (fullSubcategory B P).ι
        (SSet.yonedaEquiv.symm s.2.val))).property
    exact mem_stage_of_small_rightBlock P hU hr x hx

private theorem exists_stdSimplex_boundary_lift_of_not_surjective {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom) :
    ∃ g : (Δ[m] : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}),
      g ≫ (SSet.boundary n).ι = SSet.stdSimplex.map f := by
  have hm : SSet.yonedaEquiv (SSet.stdSimplex.{u}.map f) ∈ (SSet.boundary n).obj (op ⦋m⦌) := by
    rw [SSet.yonedaEquiv_map]
    exact hf
  refine ⟨SSet.yonedaEquiv.symm ⟨_, hm⟩, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem splice_postcomp_right {X Y Z : SSet.{u}} {p q : ℕ}
    (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y) (f : Y ⟶ Z) :
    splice x y ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 X ×ₘ f) =
      splice x (y ≫ f) := by
  rw [splice, splice, Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]

/-- The actual relative link of an indexed suffix. -/
abbrev cellLink {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) := relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)

private def FactorsCellBoundary (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ}
    (t : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]) : Prop :=
  ∃ v, v ≫ outsideCellBoundary P s = t

private theorem pureLeft_factorsCellBoundary (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ} (y : (Δ[m] : SSet.{u}) ⟶ cellLink P s) :
    FactorsCellBoundary P s (y ≫ simplicialJoinInl _ _) := by
  refine ⟨y ≫ simplicialJoinInl _ _, ?_⟩
  rw [Category.assoc, outsideCellBoundary, simplicialJoinInl_naturality, Category.id_comp]

private theorem pureRight_epi_of_interior (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ} (y : (Δ[m] : SSet.{u}) ⟶ Δ[s.1])
    (hy : ¬ FactorsCellBoundary P s (y ≫ simplicialJoinInr _ _)) :
    Function.Surjective (SSet.stdSimplex.preimage y).toOrderHom := by
  by_contra h
  obtain ⟨g, hg⟩ := exists_stdSimplex_boundary_lift_of_not_surjective _ h
  apply hy
  refine ⟨g ≫ simplicialJoinInr _ _, ?_⟩
  rw [Category.assoc, outsideCellBoundary, simplicialJoinInr_naturality,
    ← Category.assoc, hg, SSet.stdSimplex.map_preimage]

private theorem mixed_epi_of_interior (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s) (y : (Δ[q] : SSet.{u}) ⟶ Δ[s.1])
    (hy : ¬ FactorsCellBoundary P s (splice z y)) :
    Function.Surjective (SSet.stdSimplex.preimage y).toOrderHom := by
  by_contra h
  obtain ⟨g, hg⟩ := exists_stdSimplex_boundary_lift_of_not_surjective _ h
  apply hy
  let w : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) (∂Δ[s.1] : SSet.{u}) :=
    splice z g
  refine ⟨w, ?_⟩
  have hw : w ≫ outsideCellBoundary P s = splice z (g ≫ (SSet.boundary s.1).ι) :=
    splice_postcomp_right z g (SSet.boundary s.1).ι
  rw [hw, hg, SSet.stdSimplex.map_preimage]

private abbrev vertexMap {n : ℕ} (j : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)

private theorem vertexMap_comp {m n : ℕ} (j : Fin (m + 1)) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    vertexMap.{u} j ≫ SSet.stdSimplex.map f = vertexMap (f.toOrderHom j) := by
  rw [← Functor.map_comp]
  exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)

private theorem suffixInclusion_at_zero {n : ℕ} :
    suffixInclusion (0 : Fin (n + 1)) = 𝟙 ⦋n⦌ := by
  ext j : 3
  apply Fin.ext
  exact Nat.zero_add j.val

private theorem eqToHom_val {m n : ℕ} (h : m = n) (j : Fin (m + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom j).val = j.val := by
  subst n
  rfl

private theorem splice_firstOutside_suffix_epi (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s) (y : (Δ[q] : SSet.{u}) ⟶ Δ[s.1])
    (hy : ¬ FactorsCellBoundary P s (splice z y)) :
    let a := (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0
    let x := SSet.yonedaEquiv (splice z y ≫ outsideCellEvaluation P s)
    IsFirstOutside P x a ∧
      ∃ g : ⦋p + q + 1 - a.val⦌ ⟶ ⦋s.1⦌, Epi g ∧ suffix x a = B.map g.op s.2.val := by
  let k := SSet.stdSimplex.preimage y
  have hk := mixed_epi_of_interior P s z y hy
  let a := (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0
  let t : (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1] := splice z y
  have ht : t ≫ outsideCellEvaluation P s = mixedCellMap P s z k := by
    rw [mixedCellMap, SSet.stdSimplex.map_preimage]
  change IsFirstOutside P (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a ∧
    ∃ g : ⦋p + q + 1 - a.val⦌ ⟶ ⦋s.1⦌, Epi g ∧
      suffix (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a = B.map g.op s.2.val
  rw [ht]
  refine ⟨isFirstOutside_mixedCellMap P s z k hk, ?_⟩
  have hval : a.val = p + 1 := by dsimp only [a]; rw [inr'_eval]; rfl
  have hdim : p + q + 1 - a.val = q := by omega
  let e := eqToHom (congrArg SimplexCategory.mk hdim)
  have h : suffixInclusion a = e ≫ inr' ⦋p⦌ ⦋q⦌ := by
    ext j : 3
    apply Fin.ext
    change a.val + j.val = ((inr' ⦋p⦌ ⦋q⦌).toOrderHom (e.toOrderHom j)).val
    rw [inr'_eval]
    simp only [Fin.val_cast, Fin.val_natAdd, hval]
    rw [show (e.toOrderHom j).val = j.val from eqToHom_val hdim j]
  have : Epi k := SimplexCategory.epi_iff_surjective.2 hk
  refine ⟨e ≫ k, inferInstance, ?_⟩
  change B.map (suffixInclusion a).op (SSet.yonedaEquiv (mixedCellMap P s z k)) = _
  rw [h, op_comp, Functor.map_comp_apply, SSet.yonedaEquiv_naturality, mixedCellMap_suffix,
    Equiv.apply_symm_apply, ← Functor.map_comp_apply, ← op_comp]

private theorem pureRight_firstOutside_suffix_epi (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ} (y : (Δ[m] : SSet.{u}) ⟶ Δ[s.1])
    (hy : ¬ FactorsCellBoundary P s (y ≫ simplicialJoinInr _ _)) :
    let x := SSet.yonedaEquiv ((y ≫ simplicialJoinInr _ _) ≫ outsideCellEvaluation P s)
    IsFirstOutside P x 0 ∧
      ∃ g : ⦋m⦌ ⟶ ⦋s.1⦌, Epi g ∧ suffix x 0 = B.map g.op s.2.val := by
  let k := SSet.stdSimplex.preimage y
  have hk := pureRight_epi_of_interior P s y hy
  obtain ⟨j, hj⟩ := hk 0
  have hzero : k.toOrderHom 0 = 0 :=
    le_antisymm (hj ▸ k.toOrderHom.monotone (Fin.zero_le j)) (Fin.zero_le _)
  have hx :
      SSet.yonedaEquiv ((y ≫ simplicialJoinInr _ _) ≫ outsideCellEvaluation P s) =
        B.map k.op s.2.val := by
    rw [Category.assoc, linkEvaluation_inr, ← SSet.stdSimplex.map_preimage y,
      SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
  dsimp only
  rw [hx]
  have : Epi k := SimplexCategory.epi_iff_surjective.2 hk
  refine ⟨⟨?_, fun b hb ↦ (Fin.not_lt_zero b hb).elim⟩, k, inferInstance, ?_⟩
  · rw [vertexAt_map, hzero]
    exact s.2.property
  · change B.map (suffixInclusion (0 : Fin (m + 1))).op (B.map k.op s.2.val) = _
    rw [suffixInclusion_at_zero]
    change B.map (𝟙 (op ⦋m⦌)) (B.map k.op s.2.val) = _
    exact Functor.map_id_apply B _ _

private theorem splice_color_at (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s) (y : (Δ[q] : SSet.{u}) ⟶ Δ[s.1])
    (j : Fin (p + q + 1 + 1)) :
    vertexMap.{u} j ≫ (splice z y ≫ color (cellLink P s) Δ[s.1]) =
      endpoint (Δ[0] : SSet.{u}) (if j < (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0 then 0 else 1) := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := block_cases ⦋p⦌ ⦋q⦌ j
  · have hi : (inl' ⦋p⦌ ⦋q⦌).toOrderHom i < (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0 := by
      rw [Fin.lt_def, inl'_eval, inr'_eval]
      simpa using i.isLt
    have hl : SSet.stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ (splice z y ≫ color (cellLink P s) Δ[s.1]) =
        endpoint (Δ[p] : SSet.{u}) 0 := by
      rw [← Category.assoc, splice_left, Category.assoc, inl_color, pre_endpoint]
    rw [ite_eq_left hi, ← vertexMap_comp i (inl' ⦋p⦌ ⦋q⦌),
      Category.assoc (vertexMap.{u} i) (SSet.stdSimplex.map (inl' ⦋p⦌ ⦋q⦌)), hl, pre_endpoint]
  · have hi : ¬ (inr' ⦋p⦌ ⦋q⦌).toOrderHom i < (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0 :=
      not_lt_of_ge ((inr' ⦋p⦌ ⦋q⦌).toOrderHom.monotone (Fin.zero_le i))
    have hr : SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ (splice z y ≫ color (cellLink P s) Δ[s.1]) =
        endpoint (Δ[q] : SSet.{u}) 1 := by
      rw [← Category.assoc, splice_right, Category.assoc, inr_color, pre_endpoint]
    rw [ite_eq_right hi, ← vertexMap_comp i (inr' ⦋p⦌ ⦋q⦌),
      Category.assoc (vertexMap.{u} i) (SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌)), hr, pre_endpoint]

/-- An interior simplex of a cell has the actual first-outside cut of its
image. Its suffix is a surjective restriction of the indexed simplex,
and this cut determines the color of every source vertex. -/
private theorem interior_cell_cut (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ}
    (t : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1])
    (ht : ¬ FactorsCellBoundary P s t) :
    ∃ a : Fin (m + 1),
      IsFirstOutside P (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a ∧
      (∀ j, vertexMap.{u} j ≫ (t ≫ color (cellLink P s) Δ[s.1]) =
        endpoint (Δ[0] : SSet.{u}) (if j < a then 0 else 1)) ∧
      ∃ g : ⦋m - a.val⦌ ⟶ ⦋s.1⦌, Epi g ∧
        suffix (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a = B.map g.op s.2.val := by
  let L := cellLink P s
  let Q := (Δ[s.1] : SSet.{u})
  let c : simplicialJoin L Q ⟶ (Δ[1] : SSet.{u}) := color L Q
  let claim := fun n (t _ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin L Q) ↦
    ¬ FactorsCellBoundary P s t →
      ∃ a : Fin (n + 1),
        IsFirstOutside P (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a ∧
        (∀ j, vertexMap.{u} j ≫ (t ≫ c) =
          endpoint (Δ[0] : SSet.{u}) (if j < a then 0 else 1)) ∧
        ∃ g : ⦋n - a.val⦌ ⟶ ⦋s.1⦌, Epi g ∧
          suffix (SSet.yonedaEquiv (t ≫ outsideCellEvaluation P s)) a = B.map g.op s.2.val
  apply sameColor_induction claim ?_ ?_ ?_ t t rfl ht
  · intro n y _ hy
    exact (hy (pureLeft_factorsCellBoundary P s y)).elim
  · intro n y _ hy
    obtain ⟨ha, h⟩ := pureRight_firstOutside_suffix_epi P s y hy
    refine ⟨0, ha, fun j ↦ ?_, h⟩
    change vertexMap.{u} j ≫ ((y ≫ simplicialJoinInr L Q) ≫ c) = _
    rw [Category.assoc y, show simplicialJoinInr L Q ≫ c = endpoint Q 1 from inr_color L Q,
      pre_endpoint, pre_endpoint, ite_eq_right (Fin.not_lt_zero j)]
  · intro p q z _ y _ hy
    obtain ⟨ha, h⟩ := splice_firstOutside_suffix_epi P s z y hy
    exact ⟨_, ha, splice_color_at P s z y, h⟩

private theorem stdSimplex_map_ext_by_vertices {m n : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    (h : ∀ j : Fin (m + 1), vertexMap.{u} j ≫ f = vertexMap.{u} j ≫ g) : f = g := by
  let a := SSet.stdSimplex.preimage f
  let b := SSet.stdSimplex.preimage g
  have hab : a = b := by
    ext j : 3
    have h' := h j
    rw [← SSet.stdSimplex.map_preimage f, ← SSet.stdSimplex.map_preimage g,
      vertexMap_comp, vertexMap_comp] at h'
    exact congrArg (fun k : ⦋0⦌ ⟶ ⦋n⦌ ↦ k.toOrderHom 0)
      (SSet.stdSimplex.map_injective h')
  exact (SSet.stdSimplex.map_preimage f).symm.trans
    ((congrArg SSet.stdSimplex.map hab).trans (SSet.stdSimplex.map_preimage g))

private theorem outsideCell_injective_on_interior (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) (hnd : s.2.val ∈ B.nonDegenerate s.1) {m : ℕ}
    {x y : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]}
    (hx : ¬ FactorsCellBoundary P s x) (hy : ¬ FactorsCellBoundary P s y)
    (h : x ≫ outsideCellEvaluation P s = y ≫ outsideCellEvaluation P s) : x = y := by
  obtain ⟨a, ha, hxa, _⟩ := interior_cell_cut P s x hx
  obtain ⟨b, hb, hyb, _⟩ := interior_cell_cut P s y hy
  rw [h] at ha
  have hab := ha.unique hb
  subst b
  have hc : x ≫ color (cellLink P s) Δ[s.1] = y ≫ color (cellLink P s) Δ[s.1] :=
    stdSimplex_map_ext_by_vertices fun j ↦ (hxa j).trans (hyb j).symm
  let L := cellLink P s
  let Q := (Δ[s.1] : SSet.{u})
  let claim := fun n (x y : (Δ[n] : SSet.{u}) ⟶ simplicialJoin L Q) ↦
    ¬ FactorsCellBoundary P s x → ¬ FactorsCellBoundary P s y →
    x ≫ outsideCellEvaluation P s = y ≫ outsideCellEvaluation P s → x = y
  apply sameColor_induction claim ?_ ?_ ?_ x y hc hx hy h
  · intro n z _ hz _ _
    exact (hz (pureLeft_factorsCellBoundary P s z)).elim
  · intro n z z' hz hz' he
    let k := SSet.stdSimplex.preimage z
    let k' := SSet.stdSimplex.preimage z'
    have : Epi k := SimplexCategory.epi_iff_surjective.2 (pureRight_epi_of_interior P s z hz)
    have : Epi k' := SimplexCategory.epi_iff_surjective.2 (pureRight_epi_of_interior P s z' hz')
    change (z ≫ simplicialJoinInr L Q) ≫ outsideCellEvaluation P s =
      (z' ≫ simplicialJoinInr L Q) ≫ outsideCellEvaluation P s at he
    rw [Category.assoc z, Category.assoc z', linkEvaluation_inr,
      ← SSet.stdSimplex.map_preimage z, ← SSet.stdSimplex.map_preimage z',
      SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left] at he
    have he' := SSet.yonedaEquiv.symm.injective he
    have hk : k = k' := SSet.unique_nonDegenerate_map (X := B) (B.map k.op s.2.val)
      k ⟨s.2.val, hnd⟩ rfl k' ⟨s.2.val, hnd⟩ he'
    have hz' : z = z' := (SSet.stdSimplex.map_preimage z).symm.trans
      ((congrArg SSet.stdSimplex.map hk).trans (SSet.stdSimplex.map_preimage z'))
    rw [hz']
  · intro p q z z' y y' hx hy he
    let k := SSet.stdSimplex.preimage y
    let k' := SSet.stdSimplex.preimage y'
    have : Epi k := SimplexCategory.epi_iff_surjective.2 (mixed_epi_of_interior P s z y hx)
    have : Epi k' := SimplexCategory.epi_iff_surjective.2 (mixed_epi_of_interior P s z' y' hy)
    have hw (v : (Δ[p] : SSet.{u}) ⟶ L) (w : (Δ[q] : SSet.{u}) ⟶ Q) :
        splice v w ≫ outsideCellEvaluation P s = mixedCellMap P s v (SSet.stdSimplex.preimage w) := by
      rw [mixedCellMap, SSet.stdSimplex.map_preimage]
      rfl
    erw [hw, hw] at he
    obtain ⟨rfl, hk⟩ := mixedCellMap_injective_of_epi P s hnd (k := k) (k' := k') he
    have hy' : y = y' := (SSet.stdSimplex.map_preimage y).symm.trans
      ((congrArg SSet.stdSimplex.map hk).trans (SSet.stdSimplex.map_preimage y'))
    rw [hy']

/-- The boundary attaching map into a stage that contains the smaller suffixes. -/
def outsideCellBoundaryLift (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U) :
    simplicialJoin (cellLink P s) (∂Δ[s.1] : SSet.{u}) ⟶
      (suffixStage P U : SSet.{u}) :=
  SSet.Subcomplex.lift (outsideCellBoundary P s ≫ outsideCellEvaluation P s)
    (range_outsideCellBoundary_le_stage P s hU)

/-- The cell map into the stage obtained by adjoining its index. -/
def outsideCellLift (P : ObjectProperty B.HomotopyCategory)
    (U : Set (OutsideSimplex P)) (s : OutsideSimplex P) :
    simplicialJoin (cellLink P s) Δ[s.1] ⟶ (suffixStage P (insert s U) : SSet.{u}) :=
  SSet.Subcomplex.lift (outsideCellEvaluation P s)
    (range_outsideCellEvaluation_le P ⟨s, Set.mem_insert s U⟩)

private theorem not_factorsCellBoundary_of_not_mem_range (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ}
    {y : (simplicialJoin (cellLink P s) Δ[s.1]) _⦋m⦌}
    (hy : y ∉ Set.range ((outsideCellBoundary P s).app (op ⦋m⦌))) :
    ¬ FactorsCellBoundary P s (SSet.yonedaEquiv.symm y) := by
  rintro ⟨v, hv⟩
  apply hy
  refine ⟨SSet.yonedaEquiv v, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply]

private theorem not_mem_old_of_interior (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P) (hd : ∀ t ∈ U, t.1 ≤ s.1)
    (hs : s ∉ U) (hnd : s.2.val ∈ B.nonDegenerate s.1) {m : ℕ}
    {y : (simplicialJoin (cellLink P s) Δ[s.1]) _⦋m⦌}
    (hy : y ∉ Set.range ((outsideCellBoundary P s).app (op ⦋m⦌))) :
    (outsideCellEvaluation P s).app (op ⦋m⦌) y ∉ (suffixStage P U).obj (op ⦋m⦌) := by
  obtain ⟨a, ha, _, g, hg, he⟩ := interior_cell_cut P s (SSet.yonedaEquiv.symm y)
    (not_factorsCellBoundary_of_not_mem_range P s hy)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at ha he
  have : Epi g := hg
  exact not_mem_suffixStage_of_surjective_suffix P s hd hs hnd ha g he

/-- **Nondegenerate successor step of HTT 4.3.2.7 and 4.3.2.13.**
At a new nondegenerate index, a stage containing every lower-dimensional
index and only indices of at most the current dimension is extended by the
pushout of the actual joined boundary along its attaching map. -/
theorem isPushout_outsideCell_successor (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U)
    (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U) (hnd : s.2.val ∈ B.nonDegenerate s.1) :
    IsPushout (outsideCellBoundaryLift P s hU) (outsideCellBoundary P s)
      (SSet.Subcomplex.homOfLE (suffixStage_mono P (Set.subset_insert s U)))
      (outsideCellLift P U s) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    have : Mono (outsideCellBoundary P s) :=
      simplicialJoin_map_mono (𝟙 _) (SSet.boundary s.1).ι
    have : Mono ((outsideCellBoundary P s).app (op ⦋m⦌)) :=
      (NatTrans.mono_iff_mono_app _).1 inferInstance _
    refine Types.isPushout_of_isPullback_of_mono
      (r' := (suffixStage P U).ι.app (op ⦋m⦌))
      (b' := (outsideCellEvaluation P s).app (op ⦋m⦌))
      (k := (suffixStage P (insert s U)).ι.app (op ⦋m⦌)) ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ (CategoryTheory.mono_iff_injective _).1 inferInstance h,
        fun x y h ↦ ?_⟩
      have h' : x.val = (outsideCellEvaluation P s).app (op ⦋m⦌) y := h
      have hy : y ∈ Set.range ((outsideCellBoundary P s).app (op ⦋m⦌)) := by
        by_contra hn
        exact not_mem_old_of_interior P s hd hs hnd hn (h' ▸ x.property)
      obtain ⟨z, rfl⟩ := hy
      exact ⟨z, Subtype.ext h'.symm, rfl⟩
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := x
      rw [suffixStage_insert] at hx
      rcases hx with hx | ⟨y, hy⟩
      · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext rfl⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    · intro x y hx hy h
      have e : (SSet.yonedaEquiv.symm x : (Δ[m] : SSet.{u}) ⟶
          simplicialJoin (cellLink P s) Δ[s.1]) = SSet.yonedaEquiv.symm y := by
        apply outsideCell_injective_on_interior P s hnd
          (not_factorsCellBoundary_of_not_mem_range P s hx)
          (not_factorsCellBoundary_of_not_mem_range P s hy)
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
      exact SSet.yonedaEquiv.symm.injective e)⟩


end

end HigherToposTheory.PointwiseKanExtension
