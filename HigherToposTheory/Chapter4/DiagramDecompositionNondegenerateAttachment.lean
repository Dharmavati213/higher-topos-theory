module

public import HigherToposTheory.Chapter4.DiagramDecompositionMixedDegeneracy
public import HigherToposTheory.Chapter4.DiagramDecompositionPrefixFiltration
public import HigherToposTheory.Chapter4.DiagramDecompositionSimplexLiftJoin
public import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import all HigherToposTheory.Chapter4.DiagramDecompositionPrefixFiltration
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Attaching a nondegenerate base simplex

The nondegenerate successor of the prefix filtration in the proof of
[HTT Proposition 4.2.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270)
(April 2017, printed p. 252, PDF p. 270) is a pushout of the boundary
of the base simplex joined with the nerve of its ordinary lift category.
-/

public section

open CategoryTheory Limits Opposite SimplexCategory
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (UniqueMixedSimplices)
open HigherToposTheory.DiagramDecompositionRetraction.Assembly
  (Shape BlockOperator reindex)

universe u

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
variable {n : ℕ} (σ : K _⦋n⦌)

/-- Enlarge a prefix family by one specified simplex in its degree. -/
@[expose]
def insertPrefix (L : ∀ d, Set (K _⦋d⦌)) (d : ℕ) : Set (K _⦋d⦌) :=
  L d ∪ { x | (⟨d, x⟩ : Σ j : ℕ, K _⦋j⦌) = ⟨n, σ⟩ }

theorem subset_insertPrefix (L : ∀ d, Set (K _⦋d⦌)) (d : ℕ) :
    L d ⊆ insertPrefix σ L d :=
  Set.subset_union_left

theorem mem_insertPrefix_self (L : ∀ d, Set (K _⦋d⦌)) : σ ∈ insertPrefix σ L n :=
  Or.inr rfl

/-- If all proper faces of the new prefix are present, adjoining the
prefix preserves face closure. -/
theorem prefixFaceClosed_insertPrefix {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) :
    PrefixFaceClosed (insertPrefix σ L) := by
  intro a b f hf x hx
  rcases hx with hx | hx
  · exact Or.inl (hL f hx)
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
    cases eq_of_heq hx
    obtain hlt | he := (SimplexCategory.len_le_of_mono f).lt_or_eq
    · exact Or.inl (hσ f hlt)
    · change a = _ at he
      subst a
      rw [SimplexCategory.eq_id_of_mono f, op_id, Functor.map_id_apply]
      exact Or.inr rfl

/-- For a face-closed family, an admitted prefix suffices for membership
also on a degenerate simplex. A section of the degeneracy recovers its
nondegenerate generator by a face restriction. -/
theorem mem_prefixFiltration_of_prefixAdmitted {L : ∀ d, Set (K _⦋d⦌)}
    (hL : PrefixFaceClosed L) {m : ℕ} (x : (decompositionSSet F) _⦋m⦌)
    (hx : PrefixAdmitted F L x.shape x.data) :
    x ∈ (prefixFiltration F L).obj (op ⦋m⦌) := by
  obtain ⟨d, f, _, y, hy⟩ := (decompositionSSet F).exists_nonDegenerate x
  let := isSplitEpi_of_epi f
  let e := CategoryTheory.section_ f
  have : Mono e := mono_of_mono_fac (IsSplitEpi.id f)
  have he : (decompositionSSet F).map e.op x = y.val := by
    rw [hy, ← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id f, op_id, Functor.map_id_apply]
  have ha := prefixAdmitted_map_face F hL e x hx
  rw [he] at ha
  have hm := (nonDegenerate_mem_prefixFiltration_iff F hL y).2 ha
  rw [hy]
  exact (prefixFiltration F L).map f.op hm

variable {X X' Y : SSet.{u}}

/-- Change the left factor of the concrete join, keeping the right chain
and the cut itself. -/
private def concreteJoinMapLeft (a : X ⟶ X') : concreteJoin X Y ⟶ concreteJoin X' Y :=
  CutFamily.Hom.toSSetHom (D := joinFamily X Y) (E := joinFamily X' Y)
    { app s := match s with
        | .leftOnly _ => fun x ↦ a.app _ x
        | .rightOnly _ => fun y ↦ y
        | .mixed _ _ => fun x ↦ (a.app _ x.1, x.2)
      comm {p q} f x := by
        cases p <;> cases q
        all_goals
          first
          | exact Fin.elim0 (f.front 0)
          | exact Fin.elim0 (f.back 0)
          | rfl
          | exact NatTrans.naturality_apply a _ _
          | exact Prod.ext (NatTrans.naturality_apply a _ _) rfl }

private theorem concreteJoinComparison_naturality_left (a : X ⟶ X') :
    simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫ concreteJoinComparison X' Y =
      concreteJoinComparison X Y ≫ concreteJoinMapLeft a := by
  have hl : simplicialJoinInl X Y ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫
      concreteJoinComparison X' Y = a ≫ concreteJoinInl := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_concreteJoinComparison]
  have hr : simplicialJoinInr X Y ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫
      concreteJoinComparison X' Y = concreteJoinInr := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinInr_concreteJoinComparison]
  have hl' : simplicialJoinInl X Y ≫ concreteJoinComparison X Y ≫ concreteJoinMapLeft a =
      a ≫ concreteJoinInl := by
    rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison]
    rfl
  have hr' : simplicialJoinInr X Y ≫ concreteJoinComparison X Y ≫ concreteJoinMapLeft a =
      concreteJoinInr := by
    rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison]
    rfl
  have h : UniqueMixedSimplices (a ≫ concreteJoinInl (L := X') (Y := Y))
      (concreteJoinInr (L := X') (Y := Y)) := fun _ _ x y ↦ by
    simpa only [Category.assoc] using uniqueMixedSimplices_concreteJoin (x ≫ a) y
  exact h.existsUnique.unique ⟨hl, hr⟩ ⟨hl', hr'⟩

/-- The literal joined boundary in the single-prefix attachment. -/
abbrev prefixAttachmentBoundary (F : I ⥤ Over K) {n : ℕ} (σ : K _⦋n⦌) :
    simplicialJoin (∂Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ)) ⟶
      simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ)) :=
  simplicialJoinBifunctor.map ((SSet.boundary n).ι ×ₘ 𝟙 _)

private abbrev LiftNerve := nerve (SimplexLiftCategory F σ)
private abbrev ConcreteCell := concreteJoin (Δ[n] : SSet.{u}) (LiftNerve F σ)

private abbrev concreteCellMap : ConcreteCell F σ ⟶ decompositionSSet F :=
  (simplexLiftJoinCutHom F σ).toSSetHom

/-- Whether the left block of a concrete attachment simplex is in the boundary. -/
@[expose]
def PrefixAttachmentBoundaryCut (s : Shape) (d : JoinData (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ)) s) : Prop :=
  match s, d with
  | .leftOnly _, y => ¬ Function.Surjective (SSet.stdSimplex.objEquiv.{u} y).toOrderHom
  | .rightOnly _, _ => True
  | .mixed _ _, y => ¬ Function.Surjective (SSet.stdSimplex.objEquiv.{u} y.1).toOrderHom

private theorem boundaryCut_iff_exists {m : ℕ} (x : (ConcreteCell F σ) _⦋m⦌) :
    PrefixAttachmentBoundaryCut F σ x.shape x.data ↔
      ∃ y, (concreteJoinMapLeft (Y := LiftNerve F σ) (SSet.boundary n).ι).app (op ⦋m⦌) y = x := by
  constructor
  · obtain ⟨s, hs, d⟩ := x
    cases s with
    | leftOnly _ => exact fun h ↦ ⟨⟨_, hs, ⟨d, h⟩⟩, rfl⟩
    | rightOnly _ => exact fun _ ↦ ⟨⟨_, hs, d⟩, rfl⟩
    | mixed _ _ => exact fun h ↦ ⟨⟨_, hs, (⟨d.1, h⟩, d.2)⟩, rfl⟩
  · rintro ⟨⟨s, hs, d⟩, rfl⟩
    cases s with
    | leftOnly _ => exact d.property
    | rightOnly _ => trivial
    | mixed _ _ => exact d.1.property

/-- Degreewise criterion for the range of the actual joined boundary. -/
theorem mem_range_prefixAttachmentBoundary_iff {m : ℕ}
    (x : (simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))) _⦋m⦌) :
    x ∈ Set.range ((prefixAttachmentBoundary F σ).app (op ⦋m⦌)) ↔
      let y := (concreteJoinComparison Δ[n] (nerve (SimplexLiftCategory F σ))).app (op ⦋m⦌) x
      PrefixAttachmentBoundaryCut F σ y.shape y.data := by
  let e := concreteJoinComparison (Δ[n] : SSet.{u}) (LiftNerve F σ)
  let e' := concreteJoinComparison (∂Δ[n] : SSet.{u}) (LiftNerve F σ)
  let f := concreteJoinMapLeft (Y := LiftNerve F σ) (SSet.boundary n).ι
  have hnat : prefixAttachmentBoundary F σ ≫ e = e' ≫ f :=
    concreteJoinComparison_naturality_left _
  rw [boundaryCut_iff_exists]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e'.app _ y, (congrArg (fun a ↦ a.app (op ⦋m⦌) y) hnat).symm⟩
  · rintro ⟨y, hy⟩
    let w := (inv e').app (op ⦋m⦌) y
    refine ⟨w, ?_⟩
    apply (CategoryTheory.mono_iff_injective (e.app (op ⦋m⦌))).1 inferInstance
    have hw : e'.app (op ⦋m⦌) w = y := by
      have h := congrArg (fun a ↦ a.app (op ⦋m⦌) y) (IsIso.inv_hom_id e')
      exact h
    exact (congrArg (fun a ↦ a.app (op ⦋m⦌) w) hnat).trans (hw ▸ hy)

private theorem factor_through_admitted_prefix {L : ∀ d, Set (K _⦋d⦌)} {p : ℕ}
    (hL : PrefixFaceClosed L) (a : ⦋p⦌ ⟶ ⦋n⦌)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d)
    (hfull : Function.Surjective a.toOrderHom → σ ∈ L n) :
    ∃ (d : ℕ) (e : ⦋p⦌ ⟶ ⦋d⦌) (f : ⦋d⦌ ⟶ ⦋n⦌),
      e ≫ f = a ∧ K.map f.op σ ∈ L d := by
  let d := (image a).len
  let e : ⦋p⦌ ⟶ ⦋d⦌ := factorThruImage a
  let f : ⦋d⦌ ⟶ ⦋n⦌ := image.ι a
  let : Epi e := inferInstanceAs (Epi (factorThruImage a))
  let : Mono f := inferInstanceAs (Mono (image.ι a))
  have h : e ≫ f = a := image.fac a
  refine ⟨d, e, f, h, ?_⟩
  have hd : d ≤ n := SimplexCategory.len_le_of_mono f
  obtain hlt | he := hd.lt_or_eq
  · exact hσ f hlt
  · let : IsIso f := (SimplexCategory.isIso_iff_of_mono f).2 he
    have : Epi a := by rw [← h]; infer_instance
    exact hL f (hfull (SimplexCategory.epi_iff_surjective.1 inferInstance))

private theorem map_mixed_restrict {k l p q : ℕ} (x : MixedData F k l)
    (a : Fin (p + 1) →o Fin (k + 1)) (b : Fin (q + 1) →o Fin (l + 1)) :
    (decompositionSSet F).map ((⟨a, b⟩ :
      BlockOperator (.mixed p q) (.mixed k l)).simplexHom).op x.simplex =
        (x.restrict a b).simplex := by
  let o : BlockOperator (.mixed p q) (.mixed k l) := ⟨a, b⟩
  exact CutFamily.Simplex.restrict_of_operator x.simplex o rfl o.simplexHom.toOrderHom
    (fun _ ↦ rfl)

private theorem concreteCellMap_left {p : ℕ} (a : ⦋p⦌ ⟶ ⦋n⦌) :
    (concreteCellMap F σ).app (op ⦋p⦌) ⟨.leftOnly p, rfl, SSet.stdSimplex.objEquiv.{u}.symm a⟩ =
      ⟨.leftOnly p, rfl, K.map a.op σ⟩ := by
  change (⟨.leftOnly p, rfl, (SSet.yonedaEquiv.symm σ).app _ (SSet.stdSimplex.objEquiv.{u}.symm a)⟩ :
    (decompositionSSet F) _⦋p⦌) = _
  rw [SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply]

private theorem concreteCellMap_mixed {p q : ℕ} (a : ⦋p⦌ ⟶ ⦋n⦌)
    (c : ComposableArrows (SimplexLiftCategory F σ) q) :
    (concreteCellMap F σ).app (op ⦋p + 1 + q⦌)
      ⟨.mixed p q, rfl, (SSet.stdSimplex.objEquiv.{u}.symm a, c)⟩ =
        (((simplexLiftChainEquiv F σ q c).val).restrict a.toOrderHom OrderHom.id).simplex := by
  change (⟨.mixed p q, rfl, (simplexLiftChainEquiv F σ q c).val.restrict
    (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm a)).toOrderHom OrderHom.id⟩ :
    (decompositionSSet F) _⦋p + 1 + q⦌) = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem left_mem_stage_of_factor {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    {p d : ℕ} (e : ⦋p⦌ ⟶ ⦋d⦌) (f : ⦋d⦌ ⟶ ⦋n⦌) (hf : K.map f.op σ ∈ L d) :
    (⟨.leftOnly p, rfl, K.map (e ≫ f).op σ⟩ : (decompositionSSet F) _⦋p⦌) ∈
      (prefixFiltration F L).obj (op ⦋p⦌) := by
  let x : (decompositionSSet F) _⦋d⦌ := ⟨.leftOnly d, rfl, K.map f.op σ⟩
  have hx := mem_prefixFiltration_of_prefixAdmitted F hL x hf
  have hm := (prefixFiltration F L).map e.op hx
  have h := CutFamily.Simplex.restrict_leftOnly (D := cutFamily F) (K.map f.op σ) e.toOrderHom
  change (decompositionSSet F).map e.op x =
    ⟨.leftOnly p, rfl, K.map e.op (K.map f.op σ)⟩ at h
  change (decompositionSSet F).map e.op x ∈ (prefixFiltration F L).obj (op ⦋p⦌) at hm
  rw [h, ← Functor.map_comp_apply, ← op_comp] at hm
  exact hm

private theorem mixed_mem_stage_of_factor {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    {p d q : ℕ} (e : ⦋p⦌ ⟶ ⦋d⦌) (f : ⦋d⦌ ⟶ ⦋n⦌)
    (x : MixedData F n q) (hx : x.base = σ) (hf : K.map f.op σ ∈ L d) :
    (x.restrict (e ≫ f).toOrderHom OrderHom.id).simplex ∈
      (prefixFiltration F L).obj (op ⦋p + 1 + q⦌) := by
  let y := x.restrict f.toOrderHom OrderHom.id
  have hy : PrefixAdmitted F L (.mixed d q) y := by
    change (x.restrict f.toOrderHom OrderHom.id).base ∈ L d
    rw [MixedData.base_restrict, hx]
    exact hf
  have hmem := mem_prefixFiltration_of_prefixAdmitted F hL y.simplex hy
  let o : BlockOperator (.mixed p q) (.mixed d q) := ⟨e.toOrderHom, OrderHom.id⟩
  have he : (decompositionSSet F).map o.simplexHom.op y.simplex =
      (y.restrict e.toOrderHom OrderHom.id).simplex := map_mixed_restrict F y _ _
  have hm := (prefixFiltration F L).map o.simplexHom.op hmem
  change (decompositionSSet F).map o.simplexHom.op y.simplex ∈ (prefixFiltration F L).obj (op ⦋p + 1 + q⦌) at hm
  rw [he] at hm
  dsimp only [y] at hm
  rw [MixedData.restrict_restrict, OrderHom.id_comp, ← SimplexCategory.comp_toOrderHom] at hm
  exact hm

private theorem concreteCellMap_mem_stage {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d)
    {m : ℕ} (x : (ConcreteCell F σ) _⦋m⦌)
    (hx : PrefixAttachmentBoundaryCut F σ x.shape x.data ∨ σ ∈ L n) :
    (concreteCellMap F σ).app (op ⦋m⦌) x ∈ (prefixFiltration F L).obj (op ⦋m⦌) := by
  obtain ⟨s, hs, data⟩ := x
  cases s with
  | leftOnly p =>
    have he : p = m := Nat.succ.inj ((Shape.total_dim (.leftOnly p)).symm.trans hs)
    subst m
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective data
    rw [concreteCellMap_left]
    obtain ⟨d, e, f, rfl, hf⟩ := factor_through_admitted_prefix σ hL a hσ fun h ↦ by
      apply hx.resolve_left
      intro hn
      exact hn (by simpa only [Equiv.apply_symm_apply] using h)
    exact left_mem_stage_of_factor F σ hL e f hf
  | rightOnly q =>
    have he : q = m := Nat.succ.inj ((Shape.total_dim (.rightOnly q)).symm.trans hs)
    subst m
    apply mem_prefixFiltration_of_prefixAdmitted F hL
    trivial
  | mixed p q =>
    have he : p + 1 + q = m := Nat.succ.inj ((Shape.total_dim (.mixed p q)).symm.trans hs)
    subst m
    obtain ⟨y, c⟩ := data
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective y
    erw [concreteCellMap_mixed]
    obtain ⟨d, e, f, rfl, hf⟩ := factor_through_admitted_prefix σ hL a hσ fun h ↦ by
      apply hx.resolve_left
      intro hn
      exact hn (by simpa only [Equiv.apply_symm_apply] using h)
    exact mixed_mem_stage_of_factor F σ hL e f (simplexLiftChainEquiv F σ q c).val
      (simplexLiftChainEquiv F σ q c).property hf

/-- The actual boundary of a prefix attachment lands in the preceding stage. -/
theorem range_prefixAttachmentBoundary_le_stage {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) :
    SSet.Subcomplex.range (prefixAttachmentBoundary F σ ≫ simplexLiftJoinMap F σ) ≤
      prefixFiltration F L := by
  rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
  let x := (prefixAttachmentBoundary F σ).app (op ⦋m⦌) y
  let z := (concreteJoinComparison Δ[n] (LiftNerve F σ)).app (op ⦋m⦌) x
  have hz := (mem_range_prefixAttachmentBoundary_iff F σ x).1 ⟨y, rfl⟩
  exact concreteCellMap_mem_stage F σ hL hσ z (Or.inl hz)

/-- The whole joined cell lands in the stage with its prefix adjoined. -/
theorem range_simplexLiftJoinMap_le_insertPrefix {L : ∀ d, Set (K _⦋d⦌)}
    (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) :
    SSet.Subcomplex.range (simplexLiftJoinMap F σ) ≤ prefixFiltration F (insertPrefix σ L) := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  exact concreteCellMap_mem_stage F σ (prefixFaceClosed_insertPrefix σ hL hσ)
    (by intro d f _ h; exact Or.inl (hσ f h))
    ((concreteJoinComparison Δ[n] (LiftNerve F σ)).app (op ⦋m⦌) x)
    (Or.inr (mem_insertPrefix_self σ L))

private theorem concreteCellMap_mem_range {m : ℕ} (z : (ConcreteCell F σ) _⦋m⦌) :
    (concreteCellMap F σ).app (op ⦋m⦌) z ∈ (SSet.Subcomplex.range (simplexLiftJoinMap F σ)).obj
      (op ⦋m⦌) := by
  let e := concreteJoinComparison (Δ[n] : SSet.{u}) (LiftNerve F σ)
  obtain ⟨x, rfl⟩ := (CategoryTheory.epi_iff_surjective (e.app (op ⦋m⦌))).1 inferInstance z
  exact ⟨x, rfl⟩

/-- On full-prefix mixed simplices, the actual attachment map retains the
entire chain of lifts. This holds for every base simplex. -/
theorem simplexLiftJoinMap_fullPrefix_mixed_injective (q : ℕ) :
    Function.Injective (fun c : ComposableArrows (SimplexLiftCategory F σ) q ↦
      ((concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))).inv ≫
        simplexLiftJoinMap F σ).app (op ⦋n + 1 + q⦌)
          ⟨.mixed n q, rfl, (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌), c)⟩) := by
  intro c d h
  have h' := (simplexLiftJoinMap_mixed_fullPrefix F σ c).symm.trans
    (h.trans (simplexLiftJoinMap_mixed_fullPrefix F σ d))
  exact (simplexLiftChainEquiv F σ q).injective
    (Subtype.ext (eq_of_heq (CutFamily.Simplex.mk.inj h').2))

/-- The enlarged prefix stage is the union of the preceding stage and the
range of the actual joined cell. The proof selects a cell presentation
for each new nondegenerate generator, then uses subcomplex closure. -/
theorem prefixFiltration_insert_eq_sup_range {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) :
    prefixFiltration F (insertPrefix σ L) =
      prefixFiltration F L ⊔ SSet.Subcomplex.range (simplexLiftJoinMap F σ) := by
  apply le_antisymm
  · apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).2
    intro m x hx
    have hpre := (nonDegenerate_mem_prefixFiltration_iff F
      (prefixFaceClosed_insertPrefix σ hL hσ) x).1 hx
    obtain ⟨⟨s, hs, data⟩, _⟩ := x
    cases s with
    | rightOnly q =>
      exact Or.inl (mem_prefixFiltration_of_prefixAdmitted F hL _ trivial)
    | leftOnly p =>
      change data ∈ insertPrefix σ L p at hpre
      rcases hpre with hx | hx
      · exact Or.inl (mem_prefixFiltration_of_prefixAdmitted F hL _ hx)
      · obtain ⟨hdim, hσeq⟩ := Sigma.mk.inj hx
        subst p
        have he : n = m := Nat.succ.inj (by simpa using hs)
        subst m
        have hd : data = σ := eq_of_heq hσeq
        subst data
        apply Or.inr
        have h := concreteCellMap_mem_range F σ
          ⟨.leftOnly n, rfl, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌)⟩
        rw [concreteCellMap_left, op_id, Functor.map_id_apply] at h
        exact h
    | mixed p q =>
      change (data : MixedData F p q).base ∈ insertPrefix σ L p at hpre
      rcases hpre with hx | hx
      · exact Or.inl (mem_prefixFiltration_of_prefixAdmitted F hL _ hx)
      · obtain ⟨hdim, hσeq⟩ := Sigma.mk.inj hx
        subst p
        have he : n + 1 + q = m := Nat.succ.inj
          ((Shape.total_dim (.mixed n q)).symm.trans hs)
        subst m
        let c := (simplexLiftChainEquiv F σ q).symm ⟨data, eq_of_heq hσeq⟩
        have hc : (simplexLiftChainEquiv F σ q c).val = data :=
          congrArg Subtype.val ((simplexLiftChainEquiv F σ q).apply_symm_apply _)
        apply Or.inr
        have h := concreteCellMap_mem_range F σ (m := n + 1 + q)
          ⟨.mixed n q, rfl, (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌), c)⟩
        erw [concreteCellMap_mixed] at h
        rw [hc] at h
        change ((data : MixedData F n q).restrict OrderHom.id OrderHom.id).simplex ∈
          (SSet.Subcomplex.range (simplexLiftJoinMap F σ)).obj (op ⦋n + 1 + q⦌) at h
        erw [MixedData.restrict_id] at h
        exact h
  · exact sup_le (prefixFiltration_mono F (subset_insertPrefix σ L))
      (range_simplexLiftJoinMap_le_insertPrefix F σ hL hσ)

private theorem nondegenerate_first_lift {l : ℕ} (x : MixedData F n l) (hx : x.base = σ)
    (hσ : σ ∈ K.nonDegenerate n) :
    x.lift ∈ (F.obj (x.chain.obj 0)).left.nonDegenerate n := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  intro h
  exact hσ (hx ▸ SSet.degenerate_app_apply h (F.obj (x.chain.obj 0)).hom)

private theorem section_front_eq_id {p : ℕ} (a : ⦋p⦌ ⟶ ⦋n⦌) [IsSplitEpi a] :
    a.toOrderHom.comp (CategoryTheory.section_ a).toOrderHom = OrderHom.id :=
  congrArg SimplexCategory.Hom.toOrderHom (IsSplitEpi.id a)

private theorem not_mem_stage_left_surjection {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : σ ∈ K.nonDegenerate n) (hfresh : σ ∉ L n)
    {p : ℕ} (a : ⦋p⦌ ⟶ ⦋n⦌) (ha : Function.Surjective a.toOrderHom) :
    (⟨.leftOnly p, rfl, K.map a.op σ⟩ : (decompositionSSet F) _⦋p⦌) ∉
      (prefixFiltration F L).obj (op ⦋p⦌) := by
  intro h
  let : Epi a := SimplexCategory.epi_iff_surjective.2 ha
  let := isSplitEpi_of_epi a
  let e := CategoryTheory.section_ a
  have hbase : K.map e.op (K.map a.op σ) = σ := by
    rw [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id a, op_id, Functor.map_id_apply]
  have hm := (prefixFiltration F L).map e.op h
  have he := CutFamily.Simplex.restrict_leftOnly (D := cutFamily F) (K.map a.op σ) e.toOrderHom
  change (decompositionSSet F).map e.op ⟨.leftOnly p, rfl, K.map a.op σ⟩ =
    ⟨.leftOnly n, rfl, K.map e.op (K.map a.op σ)⟩ at he
  change (decompositionSSet F).map e.op ⟨.leftOnly p, rfl, K.map a.op σ⟩ ∈
    (prefixFiltration F L).obj (op ⦋n⦌) at hm
  rw [he, hbase] at hm
  let x : (decompositionSSet F).nonDegenerate n :=
    ⟨(prefixInclusion F).app (op ⦋n⦌) σ, (SSet.nonDegenerate_iff_of_mono _ σ).2 hσ⟩
  exact hfresh ((nonDegenerate_mem_prefixFiltration_iff F hL x).1 hm)

private theorem not_mem_stage_mixed_surjection {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : σ ∈ K.nonDegenerate n) (hfresh : σ ∉ L n)
    {p q : ℕ} (a : ⦋p⦌ ⟶ ⦋n⦌) (ha : Function.Surjective a.toOrderHom)
    (c : ComposableArrows (SimplexLiftCategory F σ) q) :
    ((simplexLiftChainEquiv F σ q c).val.restrict a.toOrderHom OrderHom.id).simplex ∉
      (prefixFiltration F L).obj (op ⦋p + 1 + q⦌) := by
  intro hm
  let : Epi a := SimplexCategory.epi_iff_surjective.2 ha
  let := isSplitEpi_of_epi a
  let e := CategoryTheory.section_ a
  let b := OrderHom.const (Fin 1) (0 : Fin (q + 1))
  let o : BlockOperator (.mixed n 0) (.mixed p q) := ⟨e.toOrderHom, b⟩
  let x := (simplexLiftChainEquiv F σ q c).val
  let y := x.restrict OrderHom.id b
  have hybase : y.base = σ := by
    rw [MixedData.base_restrict, (simplexLiftChainEquiv F σ q c).property]
    change K.map (𝟙 ⦋n⦌).op σ = σ
    rw [op_id, Functor.map_id_apply]
  have hy : y.simplex ∈ (decompositionSSet F).nonDegenerate (n + 1 + 0) :=
    y.simplex_mem_nonDegenerate_iff.2 ⟨nondegenerate_first_lift F σ y hybase hσ,
      by rw [SSet.nonDegenerate_zero]; trivial⟩
  have h := (prefixFiltration F L).map o.simplexHom.op hm
  change (decompositionSSet F).map o.simplexHom.op
    (x.restrict a.toOrderHom OrderHom.id).simplex ∈
    (prefixFiltration F L).obj (op ⦋n + 1 + 0⦌) at h
  rw [map_mixed_restrict F (x.restrict a.toOrderHom OrderHom.id) e.toOrderHom b,
    MixedData.restrict_restrict] at h
  change (x.restrict (a.toOrderHom.comp e.toOrderHom) (OrderHom.id.comp b)).simplex ∈ _ at h
  rw [section_front_eq_id, OrderHom.id_comp] at h
  have hb := (nonDegenerate_mem_prefixFiltration_iff F hL ⟨y.simplex, hy⟩).1 h
  change y.base ∈ L n at hb
  exact hfresh (hybase ▸ hb)

private theorem concreteCellMap_not_mem_old {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : σ ∈ K.nonDegenerate n) (hfresh : σ ∉ L n)
    {m : ℕ} (x : (ConcreteCell F σ) _⦋m⦌)
    (hx : ¬ PrefixAttachmentBoundaryCut F σ x.shape x.data) :
    (concreteCellMap F σ).app (op ⦋m⦌) x ∉ (prefixFiltration F L).obj (op ⦋m⦌) := by
  classical
  obtain ⟨s, hs, data⟩ := x
  cases s with
  | leftOnly p =>
    have he : p = m := Nat.succ.inj ((Shape.total_dim (.leftOnly p)).symm.trans hs)
    subst m
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective data
    have ha : Function.Surjective a.toOrderHom := not_not.1 fun h ↦
      hx (by simpa only [PrefixAttachmentBoundaryCut, Equiv.apply_symm_apply] using h)
    rw [concreteCellMap_left]
    exact not_mem_stage_left_surjection F σ hL hσ hfresh a ha
  | rightOnly _ => exact (hx trivial).elim
  | mixed p q =>
    have he : p + 1 + q = m := Nat.succ.inj ((Shape.total_dim (.mixed p q)).symm.trans hs)
    subst m
    obtain ⟨y, c⟩ := data
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective y
    have ha : Function.Surjective a.toOrderHom := not_not.1 fun h ↦
      hx (by simpa only [PrefixAttachmentBoundaryCut, Equiv.apply_symm_apply] using h)
    erw [concreteCellMap_mixed]
    exact not_mem_stage_mixed_surjection F σ hL hσ hfresh a ha c

private theorem eq_of_eq_base_surjective {p : ℕ} (a b : ⦋p⦌ ⟶ ⦋n⦌)
    (ha : Function.Surjective a.toOrderHom) (hb : Function.Surjective b.toOrderHom)
    (hσ : σ ∈ K.nonDegenerate n) (h : K.map a.op σ = K.map b.op σ) : a = b := by
  let : Epi a := SimplexCategory.epi_iff_surjective.2 ha
  let : Epi b := SimplexCategory.epi_iff_surjective.2 hb
  exact K.unique_nonDegenerate_map _ a ⟨σ, hσ⟩ rfl b ⟨σ, hσ⟩ h

private theorem concreteCellMap_injective_on_interior (hσ : σ ∈ K.nonDegenerate n)
    {m : ℕ} (x y : (ConcreteCell F σ) _⦋m⦌)
    (hx : ¬ PrefixAttachmentBoundaryCut F σ x.shape x.data)
    (hy : ¬ PrefixAttachmentBoundaryCut F σ y.shape y.data)
    (h : (concreteCellMap F σ).app (op ⦋m⦌) x = (concreteCellMap F σ).app (op ⦋m⦌) y) :
    x = y := by
  classical
  obtain ⟨s, hs, x⟩ := x
  obtain ⟨t, ht, y⟩ := y
  have e : s = t := congrArg CutFamily.Simplex.shape h
  subst t
  cases s with
  | leftOnly p =>
    have he : p = m := Nat.succ.inj ((Shape.total_dim (.leftOnly p)).symm.trans hs)
    subst m
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective x
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective y
    rw [concreteCellMap_left, concreteCellMap_left] at h
    have ha : Function.Surjective a.toOrderHom := not_not.1 fun h ↦
      hx (by simpa only [PrefixAttachmentBoundaryCut, Equiv.apply_symm_apply] using h)
    have hb : Function.Surjective b.toOrderHom := not_not.1 fun h ↦
      hy (by simpa only [PrefixAttachmentBoundaryCut, Equiv.apply_symm_apply] using h)
    have hab := eq_of_eq_base_surjective σ a b ha hb hσ (eq_of_heq (CutFamily.Simplex.mk.inj h).2)
    subst b
    rfl
  | rightOnly _ => exact (hx trivial).elim
  | mixed p q =>
    have he : p + 1 + q = m := Nat.succ.inj ((Shape.total_dim (.mixed p q)).symm.trans hs)
    subst m
    obtain ⟨x, c⟩ := x
    obtain ⟨y, d⟩ := y
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective x
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.{u}.symm.surjective y
    erw [concreteCellMap_mixed, concreteCellMap_mixed] at h
    have ha : Function.Surjective a.toOrderHom := not_not.1 fun h ↦
      hx (by simpa only [PrefixAttachmentBoundaryCut, Equiv.apply_symm_apply] using h)
    have hb : Function.Surjective b.toOrderHom := not_not.1 fun h ↦
      hy (by simpa only [PrefixAttachmentBoundaryCut, Equiv.apply_symm_apply] using h)
    let z := (simplexLiftChainEquiv F σ q c).val
    let z' := (simplexLiftChainEquiv F σ q d).val
    have he' : z.restrict a.toOrderHom OrderHom.id = z'.restrict b.toOrderHom OrderHom.id :=
      eq_of_heq (CutFamily.Simplex.mk.inj h).2
    have hbase := congrArg MixedData.base he'
    rw [MixedData.base_restrict, MixedData.base_restrict, (simplexLiftChainEquiv F σ q c).property,
      (simplexLiftChainEquiv F σ q d).property] at hbase
    have hab := eq_of_eq_base_surjective σ a b ha hb hσ hbase
    subst b
    let : Epi a := SimplexCategory.epi_iff_surjective.2 ha
    let := isSplitEpi_of_epi a
    let e := CategoryTheory.section_ a
    have hfull := congrArg (fun z : MixedData F p q ↦ z.restrict e.toOrderHom OrderHom.id) he'
    rw [MixedData.restrict_restrict, MixedData.restrict_restrict, section_front_eq_id,
      OrderHom.id_comp, MixedData.restrict_id, MixedData.restrict_id] at hfull
    have hc : c = d := (simplexLiftChainEquiv F σ q).injective (Subtype.ext hfull)
    subst d
    rfl

/-- Evaluate the actual joined boundary in the preceding stage. -/
def prefixAttachmentBoundaryLift {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) :
    simplicialJoin (∂Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ)) ⟶
      (prefixFiltration F L).toSSet :=
  SSet.Subcomplex.lift (prefixAttachmentBoundary F σ ≫ simplexLiftJoinMap F σ)
    (range_prefixAttachmentBoundary_le_stage F σ hL hσ)

/-- Evaluate the actual joined cell in the successor stage. -/
def prefixAttachmentLift {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hσ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d) :
    simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ)) ⟶
      (prefixFiltration F (insertPrefix σ L)).toSSet :=
  SSet.Subcomplex.lift (simplexLiftJoinMap F σ)
    (range_simplexLiftJoinMap_le_insertPrefix F σ hL hσ)

/-- For a fresh nondegenerate prefix, evaluation of a cell simplex belongs
to the old stage exactly along the actual joined boundary. -/
theorem mem_prefixFiltration_evaluation_iff_boundary {L : ∀ d, Set (K _⦋d⦌)}
    (hL : PrefixFaceClosed L) (hface : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f],
      d < n → K.map f.op σ ∈ L d)
    (hσ : σ ∈ K.nonDegenerate n) (hfresh : σ ∉ L n) {m : ℕ}
    (x : (simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))) _⦋m⦌) :
    (simplexLiftJoinMap F σ).app (op ⦋m⦌) x ∈ (prefixFiltration F L).obj (op ⦋m⦌) ↔
      x ∈ Set.range ((prefixAttachmentBoundary F σ).app (op ⦋m⦌)) := by
  constructor
  · intro hx
    by_contra h
    let y := (concreteJoinComparison Δ[n] (LiftNerve F σ)).app (op ⦋m⦌) x
    exact concreteCellMap_not_mem_old F σ hL hσ hfresh y
      (fun hy ↦ h ((mem_range_prefixAttachmentBoundary_iff F σ x).2 hy)) hx
  · rintro ⟨y, rfl⟩
    exact range_prefixAttachmentBoundary_le_stage F σ hL hface _ ⟨y, rfl⟩

/-- Attaching a fresh nondegenerate prefix gives the literal pushout of its
joined boundary, as in the nondegenerate case of HTT Proposition 4.2.3.8. -/
theorem isPushout_prefixAttachment_nondegenerate {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hface : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d)
    (hσ : σ ∈ K.nonDegenerate n) (hfresh : σ ∉ L n) :
    IsPushout (prefixAttachmentBoundaryLift F σ hL hface) (prefixAttachmentBoundary F σ)
      (SSet.Subcomplex.homOfLE (prefixFiltration_mono F (subset_insertPrefix σ L)))
      (prefixAttachmentLift F σ hL hface) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    have : Mono (prefixAttachmentBoundary F σ) :=
      simplicialJoin_map_mono (SSet.boundary n).ι (𝟙 (LiftNerve F σ))
    have : Mono ((prefixAttachmentBoundary F σ).app (op ⦋m⦌)) :=
      (NatTrans.mono_iff_mono_app _).1 inferInstance _
    refine Types.isPushout_of_isPullback_of_mono
      (r' := (prefixFiltration F L).ι.app (op ⦋m⦌))
      (b' := (simplexLiftJoinMap F σ).app (op ⦋m⦌))
      (k := (prefixFiltration F (insertPrefix σ L)).ι.app (op ⦋m⦌)) ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ (CategoryTheory.mono_iff_injective _).1 inferInstance h,
        fun x y h ↦ ?_⟩
      have h' : x.val = (simplexLiftJoinMap F σ).app (op ⦋m⦌) y := h
      obtain ⟨z, rfl⟩ :=
        (mem_prefixFiltration_evaluation_iff_boundary F σ hL hface hσ hfresh y).1
          (h' ▸ x.property)
      exact ⟨z, Subtype.ext h'.symm, rfl⟩
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := x
      rw [prefixFiltration_insert_eq_sup_range F σ hL hface] at hx
      rcases hx with hx | ⟨y, hy⟩
      · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext rfl⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    · intro x y hx hy h
      let e := concreteJoinComparison (Δ[n] : SSet.{u}) (LiftNerve F σ)
      apply (CategoryTheory.mono_iff_injective (e.app (op ⦋m⦌))).1 inferInstance
      exact concreteCellMap_injective_on_interior F σ hσ _ _
        (fun e ↦ hx ((mem_range_prefixAttachmentBoundary_iff F σ x).2 e))
        (fun e ↦ hy ((mem_range_prefixAttachmentBoundary_iff F σ y).2 e)) h)⟩

/-- With the weakly contractible lift nerve required by HTT 4.2.3.8, the
inclusion of the actual preceding stage into this successor is right anodyne. -/
theorem isRightAnodyne_prefixFiltration_insert_nondegenerate
    {L : ∀ d, Set (K _⦋d⦌)} (hL : PrefixFaceClosed L)
    (hface : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d)
    (hσ : σ ∈ K.nonDegenerate n) (hfresh : σ ∉ L n)
    (hlifts : IsWeaklyContractible (nerve (SimplexLiftCategory F σ))) :
    IsRightAnodyne (SSet.Subcomplex.homOfLE
      (prefixFiltration_mono F (subset_insertPrefix σ L))) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  have h := isPushout_prefixAttachment_nondegenerate F σ hL hface hσ hfresh
  exact MorphismProperty.of_isPushout h
    ((isRightAnodyne_iff_rightAnodyneExtensions (prefixAttachmentBoundary F σ)).1
      (isRightAnodyne_simplicialJoin_map_of_weaklyContractible (SSet.boundary n).ι hlifts))

end

end HigherToposTheory.DiagramDecomposition
