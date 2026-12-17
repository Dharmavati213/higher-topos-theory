module

public import HigherToposTheory.Chapter4.ConcreteJoin
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Extending a diagram over the decomposition simplicial set

[HTT Proposition 4.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=267), printed
pp. 249–250 (April 9, 2017, PDF pp. 267–268). Let `p : K → C` be a diagram, `F : I ⥤ Over K`
a diagram of simplicial sets over `K` and, for each object `I`, `q_I : K_I^▷ → C` a colimit
diagram extending `p ∘ π_I`. The first assertion of the proposition gives `q : K_F → C` with
`q|_K = p` and `q ∘ π'_I = q_I` for every `I`. This module proves that assertion
(`exists_decomposition_extension`), for every simplicial set `C` when the `q_I` are colimit
diagrams in the Book's sense (`IsColimitDiagram`), and for an ∞-category `C` with colimits in
the printed sense of Definition 1.2.13.4 (initial in the sense of Remark 1.2.12.6)
(`exists_decomposition_extension_of_isHInitial`). The second assertion, that `C_{q/} → C_{p/}`
is a trivial Kan fibration, is not proved. The modules
`HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin` and
`HigherToposTheory.Chapter4.DiagramDecompositionSimplexJoin` prepare it.

## The proof

We follow the source and adjoin the nondegenerate simplices of `N(I)` one at a time.

* For `X ⊆ N(I)`, `decompositionSubcomplex F X` is the simplicial subset `K_X` of `K_F` whose
  simplices have their chain in `X`. It contains `K`, `K_∅ = K` (`decompositionSubcomplex_bot`)
  and `K_{N(I)} = K_F` (`decompositionSubcomplex_top`).
* A chain `σ = (I₀ → ⋯ → I_n)` gives a cell `cellMap F σ : K_{I₀} ⋆ Δ[n] → K_F`, from the join
  with explicit simplices of `HigherToposTheory.Chapter4.ConcreteJoin`. For a vertex `σ = I` this
  is `π'_I` (`concreteJoinComparison_cellMap`).
* If `σ ∉ X` is nondegenerate and its faces lie in `X`, then `K_X ⊆ K_{X ∪ σ}` is a pushout of
  `K_{I₀} ⋆ ∂Δ[n] ⊆ K_{I₀} ⋆ Δ[n]` (`isPushout_cell`). This is the identification asserted in
  the source.
* For `n = 0` the map on the new cell is `q_I`. For `n > 0` the map on `K_{I₀} ⋆ ∂Δ[n]` is a map
  `∂Δ[n] → C_{p_{I₀}/}` whose vertex `0` is `q_{I₀}`. Since `q_{I₀}` is initial there, it extends
  over `Δ[n]` (`exists_concreteJoin_extension`).
* The source runs a transfinite sequence. We use Zorn's lemma instead: the stages
  (`PartialExtension`) are ordered by extension, a chain of stages glues along the union of
  its `K_X` (`exists_iSup_desc`), and a maximal stage is defined on all of `K_F`
  (`PartialExtension.X_eq_top`). If it were not, a simplex of `N(I)` outside its `X` of least
  dimension would be nondegenerate with its faces in `X`, and adjoining it would give a larger
  stage (`PartialExtension.exists_le_mem`).

The stages start from an arbitrary `X₀ ⊆ N(I)` and map `g₀ : K_{X₀} → C`
(`exists_decompositionSubcomplex_extension`). Colimit diagrams are needed only at the first
vertices of the nondegenerate simplices of positive dimension outside `X₀`. The first assertion
is the case `X₀ = ∅`, where `g₀` is `p`. When `X₀` contains every vertex the `q_I` are the
restrictions of `g₀` (`exists_decompositionSubcomplex_extension_of_vertices`). This is the case
used for the second assertion.

The proof of `isPushout_cell` follows the proof of `SSet.relativeCellComplexOfMono.isPushout` in
Mathlib.
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory Limits
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator reindex)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices isInitial_iff_boundary
  boundaryFirstVertex)

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

/-! ### The simplicial subsets `K_X` and the cells of `K_F` -/

section Cells

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- A simplex of `K_F` lies over `X ⊆ N(I)` when its chain, if any, is a simplex of `X`. -/
def SuffixIn (X : (nerve I).Subcomplex) (s : Shape) (x : CutData F s) : Prop :=
  match s, x with
  | .leftOnly _, _ => True
  | .rightOnly l, c => c ∈ X.obj (op ⦋l⦌)
  | .mixed _ l, x => x.chain ∈ X.obj (op ⦋l⦌)

theorem suffixIn_cutAct (X : (nerve I).Subcomplex) {new old : Shape}
    (f : BlockOperator new old) (x : CutData F old) (hx : SuffixIn F X old x) :
    SuffixIn F X new (cutAct f x) := by
  cases new <;> cases old
  all_goals
    first
    | trivial
    | exact Fin.elim0 (f.front 0)
    | exact Fin.elim0 (f.back 0)
    | exact X.map (mkHom f.back).op hx

/-- The simplicial subset `K_X ⊆ K_F` of the proof of HTT Proposition 4.2.3.4: the simplices
whose part in `N(I)` lies in `X`. -/
def decompositionSubcomplex (X : (nerve I).Subcomplex) : (decompositionSSet F).Subcomplex where
  obj _ := {x | SuffixIn F X x.shape x.data}
  map _ x hx := suffixIn_cutAct F X _ x.data hx

variable {F} in
theorem decompositionSubcomplex_mono {X X' : (nerve I).Subcomplex} (h : X ≤ X') :
    decompositionSubcomplex F X ≤ decompositionSubcomplex F X' := by
  rintro _ ⟨s, hs, d⟩ hx
  cases s with
  | leftOnly _ => trivial
  | rightOnly l => exact h (op ⦋l⦌) (show (d : ComposableArrows I l) ∈ X.obj (op ⦋l⦌) from hx)
  | mixed k l => exact h (op ⦋l⦌) (show (d : MixedData F k l).chain ∈ X.obj (op ⦋l⦌) from hx)

theorem decompositionSubcomplex_top : decompositionSubcomplex F ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  rintro n ⟨s, hs, d⟩ -
  cases s <;> trivial

theorem range_prefixInclusion_le (X : (nerve I).Subcomplex) :
    SSet.Subcomplex.range (prefixInclusion F) ≤ decompositionSubcomplex F X := by
  rintro n _ ⟨x, rfl⟩
  trivial

/-- `K_∅ = K`. -/
theorem decompositionSubcomplex_bot :
    decompositionSubcomplex F ⊥ = SSet.Subcomplex.range (prefixInclusion F) := by
  refine le_antisymm ?_ (range_prefixInclusion_le F ⊥)
  rintro n ⟨s, hs, d⟩ hx
  cases s with
  | leftOnly a =>
    have ha : a = n.unop.len := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs
      omega
    subst ha
    exact ⟨d, rfl⟩
  | rightOnly _ => exact (hx : False).elim
  | mixed _ _ => exact (hx : False).elim

/-- The cell `K_{I₀} ⋆ Δ[n] → K_F` of a chain `σ = (I₀ → ⋯ → I_n)`, on simplices. -/
def cellHom {n : ℕ} (σ : ComposableArrows I n) :
    (joinFamily (F.obj (σ.obj 0)).left (Δ[n] : SSet.{u})).Hom (cutFamily F) where
  app s := match s with
    | .leftOnly _ => fun x ↦ (F.obj (σ.obj 0)).hom.app _ x
    | .rightOnly _ => fun y ↦ reindex σ (SSet.stdSimplex.asOrderHom y)
    | .mixed _ _ => fun x ↦ ⟨reindex σ (SSet.stdSimplex.asOrderHom x.2),
        (chainMap F σ (Fin.zero_le _)).app _ x.1⟩
  comm {a b} f x := by
    cases a <;> cases b
    all_goals
      try first
      | exact Fin.elim0 (f.front 0)
      | exact Fin.elim0 (f.back 0)
      | rfl
      | exact NatTrans.naturality_apply (F.obj (σ.obj 0)).hom _ x
    · change (F.obj (σ.obj 0)).hom.app _ (_ : (F.obj (σ.obj 0)).left.obj _) =
        K.map _ ((F.obj (σ.obj _)).hom.app _ ((chainMap F σ _).app _ x.1))
      rw [chainMap_hom_app]
      exact NatTrans.naturality_apply (F.obj (σ.obj 0)).hom _ x.1
    · refine congrArg (MixedData.mk _) ?_
      change (chainMap F σ _).app _ ((F.obj (σ.obj 0)).left.map _ x.1) =
        (chainMap F σ _).app _ ((F.obj (σ.obj _)).left.map _ ((chainMap F σ _).app _ x.1))
      rw [← NatTrans.naturality_apply]
      exact (chainMap_app_comp σ _ _ _).symm

/-- The cell `K_{I₀} ⋆ Δ[n] → K_F` of a chain, from the concrete join. -/
def cellMap {n : ℕ} (σ : ComposableArrows I n) :
    concreteJoin (F.obj (σ.obj 0)).left Δ[n] ⟶ decompositionSSet F :=
  (cellHom F σ).toSSetHom

theorem concreteJoinInl_cellMap {n : ℕ} (σ : ComposableArrows I n) :
    concreteJoinInl ≫ cellMap F σ = (F.obj (σ.obj 0)).hom ≫ prefixInclusion F :=
  rfl

/-- A cell lies over the simplicial subset of `N(I)` generated by its chain. -/
theorem range_cellMap_le {n : ℕ} {σ : ComposableArrows I n} {X : (nerve I).Subcomplex}
    (hσ : σ ∈ X.obj (op ⦋n⦌)) :
    SSet.Subcomplex.range (cellMap F σ) ≤ decompositionSubcomplex F X := by
  rintro m _ ⟨⟨s, hs, d⟩, rfl⟩
  cases s with
  | leftOnly _ => trivial
  | rightOnly _ => exact X.map (SSet.stdSimplex.objEquiv d).op hσ
  | mixed _ _ => exact X.map (SSet.stdSimplex.objEquiv d.2).op hσ

/-- Two mixed simplices agree when their chains and their first lifts agree. -/
theorem MixedData.ext_of_heq {k l : ℕ} {x y : MixedData F k l} (hc : x.chain = y.chain)
    (he : HEq x.lift y.lift) : x = y := by
  obtain ⟨c, e⟩ := x
  obtain ⟨c', e'⟩ := y
  change c = c' at hc
  subst hc
  exact congrArg (MixedData.mk c) (eq_of_heq he)

/-- The chain at the first vertex of `σ`, reindexed along a simplex of `Δ⁰`. -/
private theorem reindex_vertexZero {n l : ℕ} (σ : ComposableArrows I n)
    (d : (Δ[0] : SSet.{u}) _⦋l⦌) :
    reindex σ (SSet.stdSimplex.asOrderHom
        ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).app _ d)) =
      reindex (ComposableArrows.mk₀ (σ.obj 0)) (SSet.stdSimplex.asOrderHom d) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change σ.map (𝟙 _) = eqToHom rfl ≫ 𝟙 (σ.obj 0) ≫ eqToHom rfl
    simp

/-- Restricted to the vertex `0` of `Δ[n]`, the cell of `σ` is the cell of the object `σ(0)`. -/
theorem concreteJoinMapRight_vertexZero_cellMap {n : ℕ} (σ : ComposableArrows I n) :
    concreteJoinMapRight (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫
      cellMap F σ = cellMap F (ComposableArrows.mk₀ (σ.obj 0)) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  cases s with
  | leftOnly _ => rfl
  | rightOnly _ =>
    exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs) (reindex_vertexZero σ d)
  | mixed _ _ =>
    refine congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs)
      (MixedData.ext_of_heq F (reindex_vertexZero σ d.2) (heq_of_eq ?_))
    change (chainMap F σ (le_refl 0)).app _ d.1 = ((F.map (𝟙 (σ.obj 0))).left).app _ d.1
    rw [chainMap_self, F.map_id]
    rfl

/-- The cell of an object `i` is the map `π'_I : K_I^▷ → K_F` of HTT §4.2.3. -/
theorem concreteJoinComparison_cellMap (i : I) :
    concreteJoinComparison (F.obj i).left Δ[0] ≫ cellMap F (ComposableArrows.mk₀ i) =
      coneMap F i := by
  let L := (F.obj i).left
  have h₁ : cellMap F (ComposableArrows.mk₀ i) =
      cellMap (pointDiagram L) (ComposableArrows.mk₀ ⟨⟨⟩⟩) ≫ (pointHom F i).map := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly _ => rfl
    | rightOnly _ => rfl
    | mixed _ _ =>
      refine congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs)
        (MixedData.ext_of_heq F rfl (heq_of_eq ?_))
      change ((F.map (𝟙 i)).left).app _ d.1 = d.1
      rw [F.map_id]
      rfl
  have h₂ : concreteJoinComparison L Δ[0] ≫
      cellMap (pointDiagram L) (ComposableArrows.mk₀ ⟨⟨⟩⟩) = coneComparison L := by
    refine uniqueMixedSimplices_pointDiagram.existsUnique.unique ⟨?_, ?_⟩
      ⟨simplicialJoinInl_coneComparison L, simplicialJoinInr_coneComparison L⟩
    · change simplicialJoinInl L Δ[0] ≫ concreteJoinComparison L Δ[0] ≫ _ = _
      rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison]
      exact (concreteJoinInl_cellMap (pointDiagram L) _).trans (Category.id_comp _)
    · change simplicialJoinInr L Δ[0] ≫ concreteJoinComparison L Δ[0] ≫ _ = _
      rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison]
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro y
      exact pointDiagram_eq_of_rightOnly _ _ rfl
        (congrArg CutFamily.Simplex.shape (vertex_restrict (pointDiagram L) ⟨⟨⟩⟩ _))
  rw [h₁, ← Category.assoc, h₂]
  rfl

end Cells

/-! ### Adjoining one simplex of `N(I)` -/

section Pushout

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- A surjective simplex operator out of a chain can be undone, so a subcomplex containing the
operator applied to `σ` contains `σ`. -/
private theorem mem_of_map_epi {X : (nerve I).Subcomplex} {m n : ℕ} {σ : ComposableArrows I n}
    (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] (h : (nerve I).map f.op σ ∈ X.obj (op ⦋m⦌)) :
    σ ∈ X.obj (op ⦋n⦌) := by
  obtain ⟨⟨hf⟩⟩ := isSplitEpi_of_epi f
  have h' : (nerve I).map hf.section_.op ((nerve I).map f.op σ) ∈ X.obj _ :=
    X.map hf.section_.op h
  have e : (nerve I).map hf.section_.op ((nerve I).map f.op σ) = σ := by
    change reindex σ (hf.section_ ≫ f).toOrderHom = σ
    rw [hf.id]
    rfl
  rwa [e] at h'

/-- A surjective monotone map of ordinals sends `0` to `0`. -/
private theorem apply_zero_of_surjective {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (hf : Function.Surjective f) : f 0 = 0 := by
  obtain ⟨j, hj⟩ := hf 0
  exact le_antisymm (hj ▸ f.monotone (Fin.zero_le j)) (Fin.zero_le _)

/-- Transport along a chain to a vertex equal to `0` is a bijection. -/
private theorem chainMap_app_bijective {l : ℕ} (c : ComposableArrows I l) {j : Fin (l + 1)}
    (hj : j = 0) (h : 0 ≤ j) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((chainMap F c h).app d) := by
  subst hj
  rw [chainMap_self]
  exact Function.bijective_id

variable {F} {X : (nerve I).Subcomplex} {n : ℕ} (σ : ComposableArrows I n)

/-- Every proper face of the chain `σ`, and every degeneracy of one, lies in `X`. -/
abbrev FacesIn (X : (nerve I).Subcomplex) (σ : ComposableArrows I n) : Prop :=
  ∀ ⦃m : ℕ⦄ (f : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Surjective f.toOrderHom →
    (nerve I).map f.op σ ∈ X.obj (op ⦋m⦌)

variable (F) in
/-- The boundary `K_{I₀} ⋆ ∂Δ[n]` of the cell of `σ` maps to `K_X`. -/
def cellBoundaryLift (hf : FacesIn X σ) :
    concreteJoin (F.obj (σ.obj 0)).left (∂Δ[n] : SSet.{u}) ⟶
      (decompositionSubcomplex F X : SSet.{u}) :=
  SSet.Subcomplex.lift (concreteJoinMapRight (SSet.boundary n).ι ≫ cellMap F σ) (by
    rintro m _ ⟨⟨s, hs, d⟩, rfl⟩
    cases s with
    | leftOnly _ => trivial
    | rightOnly _ => exact hf _ d.2
    | mixed _ _ => exact hf _ d.2.2)

variable (F) in
/-- The cell of `σ` maps to `K_{X ∪ σ}`. -/
def cellLift :
    concreteJoin (F.obj (σ.obj 0)).left Δ[n] ⟶
      (decompositionSubcomplex F (X ⊔ SSet.Subcomplex.ofSimplex σ) : SSet.{u}) :=
  SSet.Subcomplex.lift (cellMap F σ) (range_cellMap_le F
    (Or.inr (SSet.Subcomplex.mem_ofSimplex_obj (X := nerve I) σ)))

/-- The source's identification: if `σ ∉ X` is nondegenerate and its faces lie in `X`, then
`K_X ⊆ K_{X ∪ σ}` is a pushout of `K_{I₀} ⋆ ∂Δ[n] ⊆ K_{I₀} ⋆ Δ[n]`. -/
theorem isPushout_cell (hσ : σ ∉ X.obj (op ⦋n⦌)) (hnd : σ ∈ (nerve I).nonDegenerate n)
    (hf : FacesIn X σ) :
    IsPushout (cellBoundaryLift F σ hf) (concreteJoinMapRight (SSet.boundary n).ι)
      (SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono (F := F) le_sup_left))
      (cellLift F σ) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    -- simplices of the cell whose image lies in `K_X` lie over the boundary
    have hbd : ∀ x : (concreteJoin (F.obj (σ.obj 0)).left Δ[n]) _⦋m⦌,
        (cellMap F σ).app _ x ∈ (decompositionSubcomplex F X).obj _ →
          RightIn (SSet.boundary n) x.shape x.data := by
      rintro ⟨s, hs, d⟩ hx
      have key : ∀ {l} (y : (Δ[n] : SSet.{u}) _⦋l⦌),
          reindex σ (SSet.stdSimplex.asOrderHom y) ∈ X.obj (op ⦋l⦌) → y ∈ (∂Δ[n]).obj _ :=
        fun y hy hsurj ↦ hσ (@mem_of_map_epi _ _ _ _ _ _ (SSet.stdSimplex.objEquiv y)
          (SimplexCategory.epi_iff_surjective.2 hsurj) hy)
      cases s with
      | leftOnly _ => trivial
      | rightOnly _ => exact key d hx
      | mixed _ _ => exact key d.2 hx
    refine Types.isPushout_of_isPullback_of_mono
      (r' := (decompositionSubcomplex F X).ι.app (op ⦋m⦌))
      (b' := (cellMap F σ).app (op ⦋m⦌))
      (k := (decompositionSubcomplex F (X ⊔ SSet.Subcomplex.ofSimplex σ)).ι.app (op ⦋m⦌))
      ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun x₁ y₁ ⟨_, h⟩ ↦ (CategoryTheory.mono_iff_injective _).1
        (inferInstance : Mono ((concreteJoinMapRight (L := (F.obj (σ.obj 0)).left)
          (SSet.boundary n).ι).app (op ⦋m⦌))) h, fun x₂ x₃ h ↦ ?_⟩
      obtain ⟨x₁, rfl⟩ := exists_concreteJoinMapRight_eq x₃
        (hbd x₃ (by rw [← show x₂.val = _ from h]; exact x₂.property))
      exact ⟨x₁, Subtype.ext h.symm, rfl⟩
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      by_cases hX : x ∈ (decompositionSubcomplex F X).obj _
      · exact Or.inl ⟨⟨x, hX⟩, rfl⟩
      · refine Or.inr ?_
        obtain ⟨s, hs, d⟩ := x
        cases s with
        | leftOnly _ => exact (hX trivial).elim
        | rightOnly l =>
          obtain hc | hc := hx
          · exact (hX hc).elim
          obtain ⟨f, hf'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hc
          exact ⟨⟨.rightOnly l, hs, SSet.stdSimplex.objEquiv.symm f⟩,
            Subtype.ext (congrArg (CutFamily.Simplex.mk (D := cutFamily F) (.rightOnly l) hs) hf')⟩
        | mixed k l =>
          obtain ⟨c, e⟩ := d
          obtain hc | hc := hx
          · exact (hX hc).elim
          obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hc
          have hsurj : Function.Surjective f.toOrderHom := by
            by_contra hn
            exact hX (show ((nerve I).map f.op σ : ComposableArrows I l) ∈ X.obj _ from hf f hn)
          obtain ⟨e', rfl⟩ := (chainMap_app_bijective F σ
            (apply_zero_of_surjective _ hsurj) (Fin.zero_le _) _).2 e
          exact ⟨⟨.mixed k l, hs, (e', SSet.stdSimplex.objEquiv.symm f)⟩, rfl⟩
    · rintro ⟨s, hs, d⟩ ⟨s', hs', d'⟩ hx hy h
      have hx' : ¬ RightIn (SSet.boundary n) s d := fun h ↦
        hx (exists_concreteJoinMapRight_eq (Y' := SSet.boundary n) ⟨s, hs, d⟩ h)
      have hy' : ¬ RightIn (SSet.boundary n) s' d' := fun h ↦
        hy (exists_concreteJoinMapRight_eq (Y' := SSet.boundary n) ⟨s', hs', d'⟩ h)
      obtain ⟨rfl, hd⟩ := CutFamily.Simplex.mk.inj h
      have hd := eq_of_heq hd
      -- a surjective operator on the nondegenerate `σ` is determined by its value
      have key : ∀ {l} (y y' : (Δ[n] : SSet.{u}) _⦋l⦌), y ∉ (∂Δ[n]).obj _ →
          y' ∉ (∂Δ[n]).obj _ → reindex σ (SSet.stdSimplex.asOrderHom y) =
            reindex σ (SSet.stdSimplex.asOrderHom y') → y = y' := by
        intro l y y' hy hy' hyy'
        have : Epi (SSet.stdSimplex.objEquiv y) :=
          SimplexCategory.epi_iff_surjective.2 (not_not.1 hy)
        have : Epi (SSet.stdSimplex.objEquiv y') :=
          SimplexCategory.epi_iff_surjective.2 (not_not.1 hy')
        exact SSet.stdSimplex.objEquiv.injective (SSet.unique_nonDegenerate_map (X := nerve I)
          ((nerve I).map (SSet.stdSimplex.objEquiv y).op σ) (SSet.stdSimplex.objEquiv y)
          ⟨σ, hnd⟩ rfl (SSet.stdSimplex.objEquiv y') ⟨σ, hnd⟩ hyy')
      refine congrArg (CutFamily.Simplex.mk (D := joinFamily _ _) s hs) ?_
      cases s with
      | leftOnly _ => exact (hx' trivial).elim
      | rightOnly _ => exact key d d' hx' hy' hd
      | mixed k l =>
        obtain ⟨e, y⟩ := d
        obtain ⟨e', y'⟩ := d'
        obtain ⟨hc, he⟩ := MixedData.mk.inj hd
        obtain rfl := key y y' hx' hy' hc
        refine Prod.ext ((chainMap_app_bijective F σ (apply_zero_of_surjective _
          (not_not.1 hx')) (Fin.zero_le _) _).1 (eq_of_heq he)) rfl)⟩

end Pushout

/-! ### Extending over one cell -/

section CellExtension

variable {L C : SSet.{u}}

/-- The vertex `0` of `∂Δ[m + 1]`, as a map from `Δ[0]`. -/
abbrev boundaryVertexZero (m : ℕ) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (boundaryFirstVertex m)

theorem boundaryVertexZero_ι (m : ℕ) :
    boundaryVertexZero.{u} m ≫ (SSet.boundary (m + 1)).ι =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
  exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl

/-- A cell of dimension `0`: a map on `L ⋆ ∂Δ[0] = L` that agrees there with a diagram
`c : L ⋆ Δ⁰ → C` extends over `L ⋆ Δ[0]` by `c` itself. -/
theorem exists_concreteJoin_extension_zero (c : simplicialJoin L Δ[0] ⟶ C)
    (b : concreteJoin L (∂Δ[0] : SSet.{u}) ⟶ C)
    (hl : concreteJoinInl ≫ b = simplicialJoinInl L Δ[0] ≫ c) :
    ∃ h : concreteJoin L Δ[0] ⟶ C, concreteJoinMapRight (SSet.boundary 0).ι ≫ h = b ∧
      concreteJoinComparison L Δ[0] ≫ h = c := by
  have : Epi (concreteJoinInl (L := L) (Y := (∂Δ[0] : SSet.{u}))) := by
    refine (NatTrans.epi_iff_epi_app _).2 fun m ↦ (CategoryTheory.epi_iff_surjective _).2 ?_
    have empty : ∀ {k} (y : (∂Δ[0] : SSet.{u}) _⦋k⦌), False := fun y ↦
      y.2 fun _ ↦ ⟨0, @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _⟩
    rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly a =>
      have ha : a = m.unop.len := by
        simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs
        omega
      subst ha
      exact ⟨d, rfl⟩
    | rightOnly _ => exact (empty d).elim
    | mixed _ _ => exact (empty d.2).elim
  refine ⟨inv (concreteJoinComparison L Δ[0]) ≫ c, ?_, IsIso.hom_inv_id_assoc _ _⟩
  rw [← cancel_epi concreteJoinInl, ← Category.assoc, concreteJoinInl_mapRight,
    ← Category.assoc, concreteJoinInl_comp_inv, hl]

/-- A cell of positive dimension: a map on `L ⋆ ∂Δ[m + 1]` whose vertex `0` is a colimit diagram
`c` extends over `L ⋆ Δ[m + 1]`. This is where the colimit hypothesis of Proposition 4.2.3.4
enters. -/
theorem exists_concreteJoin_extension (m : ℕ) (c : simplicialJoin L Δ[0] ⟶ C)
    (hc : IsColimitDiagram c) (b : concreteJoin L (∂Δ[m + 1] : SSet.{u}) ⟶ C)
    (hl : concreteJoinInl ≫ b = simplicialJoinInl L Δ[0] ≫ c)
    (hv : concreteJoinComparison L Δ[0] ≫ concreteJoinMapRight (boundaryVertexZero m) ≫ b = c) :
    ∃ h : concreteJoin L Δ[m + 1] ⟶ C, concreteJoinMapRight (SSet.boundary (m + 1)).ι ≫ h = b := by
  let p := simplicialJoinInl L Δ[0] ≫ c
  let e := simplicialUndercategoryHomEquiv p (∂Δ[m + 1] : SSet.{u})
  let β := e.symm ⟨concreteJoinComparison L _ ≫ b, by
    rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison, hl]⟩
  have hβ : (e β).val = concreteJoinComparison L _ ≫ b := by
    simp only [β, Equiv.apply_symm_apply]
  have hv' : β.app (op ⦋0⦌) (boundaryFirstVertex m) =
      (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩ := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← Equiv.symm_apply_eq,
      ← SSet.yonedaEquiv_symm_comp, Equiv.eq_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hβ, ← Category.assoc,
      concreteJoinComparison_naturality, Category.assoc, hv]
  obtain ⟨γ, hγ⟩ := isInitial_iff_boundary.1 hc m β hv'
  refine ⟨inv (concreteJoinComparison L Δ[m + 1]) ≫ (simplicialUndercategoryHomEquiv p _ γ).val,
    ?_⟩
  have hn : concreteJoinMapRight (SSet.boundary (m + 1)).ι ≫
      inv (concreteJoinComparison L Δ[m + 1]) = inv (concreteJoinComparison L _) ≫
        simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary (m + 1)).ι) := by
    rw [IsIso.comp_inv_eq, Category.assoc, concreteJoinComparison_naturality,
      IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, hn, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, hγ,
    hβ, IsIso.inv_hom_id_assoc]

end CellExtension

/-! ### Gluing maps along a directed union of simplicial subsets -/

/-- Maps out of a directed family of simplicial subsets that agree on overlaps glue to a map out
of their union. -/
theorem exists_iSup_desc {Z W : SSet.{u}} {ι : Type*} (A : ι → Z.Subcomplex)
    (f : ∀ i, (A i : SSet.{u}) ⟶ W)
    (hdir : ∀ i j, ∃ k, ∃ (hi : A i ≤ A k) (hj : A j ≤ A k),
      SSet.Subcomplex.homOfLE hi ≫ f k = f i ∧ SSet.Subcomplex.homOfLE hj ≫ f k = f j) :
    ∃ g : ((⨆ i, A i : Z.Subcomplex) : SSet.{u}) ⟶ W,
      ∀ i, SSet.Subcomplex.homOfLE (le_iSup A i) ≫ g = f i := by
  have mem : ∀ n (x : (⨆ i, A i : Z.Subcomplex).obj n), ∃ i, x.val ∈ (A i).obj n :=
    fun n x ↦ by simpa using x.2
  have agree : ∀ n (z : Z.obj n) i j (hi : z ∈ (A i).obj n) (hj : z ∈ (A j).obj n),
      (f i).app n ⟨z, hi⟩ = (f j).app n ⟨z, hj⟩ := by
    intro n z i j hi hj
    obtain ⟨k, hik, hjk, h₁, h₂⟩ := hdir i j
    rw [← h₁, ← h₂]
    rfl
  refine ⟨{ app n := TypeCat.ofHom fun x ↦
      (f (mem n x).choose).app n ⟨x.val, (mem n x).choose_spec⟩
            naturality n n' α := ?_ }, fun i ↦ ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change (f _).app n' ⟨Z.map α x.val, _⟩ = W.map α ((f _).app n ⟨x.val, _⟩)
    rw [agree n' _ _ (mem n x).choose _ ((A _).map α (mem n x).choose_spec)]
    exact NatTrans.naturality_apply (f _) α ⟨x.val, _⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact agree _ _ _ _ _ _

/-! ### Proposition 4.2.3.4, the extension -/

section Assembly

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] {F : I ⥤ Over K} {C : SSet.{u}}

variable (F) in
/-- The restriction of a map `g : K_X → C` along `π'_I : K_I^▷ → K_F`, for an object `I` with
`X_I ∈ X`. -/
def vertexDiagram {X : (nerve I).Subcomplex} (g : (decompositionSubcomplex F X : SSet.{u}) ⟶ C)
    (i : I) (hi : ComposableArrows.mk₀ i ∈ X.obj (op ⦋0⦌)) :
    simplicialRightCone (F.obj i).left ⟶ C :=
  concreteJoinComparison (F.obj i).left Δ[0] ≫
    SSet.Subcomplex.lift (cellMap F (ComposableArrows.mk₀ i)) (range_cellMap_le F hi) ≫ g

/-- Extending `g` to a larger `K_{X'}` keeps its restriction along `π'_I`. -/
theorem vertexDiagram_homOfLE {X X' : (nerve I).Subcomplex} (h : X ≤ X')
    {g : (decompositionSubcomplex F X : SSet.{u}) ⟶ C}
    {g' : (decompositionSubcomplex F X' : SSet.{u}) ⟶ C}
    (hg : SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono h) ≫ g' = g) (i : I)
    (hi : ComposableArrows.mk₀ i ∈ X.obj (op ⦋0⦌)) :
    vertexDiagram F g' i (h _ hi) = vertexDiagram F g i hi := by
  rw [← hg]
  rfl

variable {X₀ : (nerve I).Subcomplex} {g₀ : (decompositionSubcomplex F X₀ : SSet.{u}) ⟶ C}
  {q : ∀ i, simplicialRightCone (F.obj i).left ⟶ C}

variable (F X₀ g₀ q) in
/-- A stage of the source's construction, started from a map `g₀ : K_{X₀} → C`: a map
`q_X : K_X → C` for some `X ⊇ X₀`, restricting to `g₀` on `K_{X₀}` and to `q_I` on `K_I^▷` for
each object `I` with `X_I ∈ X`. The source starts from `X₀ = ∅`, where `g₀` is `p`. -/
structure PartialExtension where
  /-- The simplicial subset `X ⊆ N(I)`. -/
  X : (nerve I).Subcomplex
  le_X : X₀ ≤ X
  /-- The map `q_X : K_X → C`. -/
  g : (decompositionSubcomplex F X : SSet.{u}) ⟶ C
  restrict_g : SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono le_X) ≫ g = g₀
  vertex_g : ∀ i hi, vertexDiagram F g i hi = q i

namespace PartialExtension

/-- On `K` every stage is the restriction of `g₀`. -/
theorem prefix_g (E : PartialExtension F X₀ g₀ q) :
    SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F E.X) ≫ E.g =
      SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F X₀) ≫ g₀ :=
  congrArg (SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F X₀) ≫ ·)
    E.restrict_g

/-- Stages are ordered by extension. -/
instance : Preorder (PartialExtension F X₀ g₀ q) where
  le E E' := ∃ h : E.X ≤ E'.X,
    SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono (F := F) h) ≫ E'.g = E.g
  le_refl E := ⟨le_rfl, Category.id_comp _⟩
  le_trans E E' E'' := fun ⟨h, hg⟩ ⟨h', hg'⟩ ↦ ⟨h.trans h', by
    rw [← hg, ← hg', ← Category.assoc, SSet.Subcomplex.homOfLE_comp]⟩

/-- A larger stage, given a map on a larger `K_{X'}` that agrees with `q_I` on the new objects. -/
def extend (E : PartialExtension F X₀ g₀ q) {X' : (nerve I).Subcomplex} (hX : E.X ≤ X')
    (g' : (decompositionSubcomplex F X' : SSet.{u}) ⟶ C)
    (hg' : SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono (F := F) hX) ≫ g' = E.g)
    (hv : ∀ i hi, ComposableArrows.mk₀ i ∉ E.X.obj (op ⦋0⦌) → vertexDiagram F g' i hi = q i) :
    PartialExtension F X₀ g₀ q where
  X := X'
  le_X := E.le_X.trans hX
  g := g'
  restrict_g := (congrArg (SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono E.le_X) ≫ ·)
    hg').trans E.restrict_g
  vertex_g i hi := by
    by_cases hiX : ComposableArrows.mk₀ i ∈ E.X.obj (op ⦋0⦌)
    · exact (vertexDiagram_homOfLE hX hg' i hiX).trans (E.vertex_g i hiX)
    · exact hv i hi hiX

theorem le_extend (E : PartialExtension F X₀ g₀ q) {X' : (nerve I).Subcomplex} (hX : E.X ≤ X')
    (g' : (decompositionSubcomplex F X' : SSet.{u}) ⟶ C) (hg') (hv) :
    E ≤ E.extend hX g' hg' hv :=
  ⟨hX, hg'⟩

/-- A nonempty chain of stages has an upper bound: glue along the union. -/
theorem bddAbove (c : Set (PartialExtension F X₀ g₀ q)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : BddAbove c := by
  obtain ⟨E₀, hE₀⟩ := hne
  have hdir : ∀ E E' : c, ∃ E'' : c, ∃ (h : decompositionSubcomplex F E.1.X ≤
      decompositionSubcomplex F E''.1.X) (h' : decompositionSubcomplex F E'.1.X ≤
        decompositionSubcomplex F E''.1.X),
      SSet.Subcomplex.homOfLE h ≫ E''.1.g = E.1.g ∧
        SSet.Subcomplex.homOfLE h' ≫ E''.1.g = E'.1.g := by
    intro E E'
    by_cases hEE : E = E'
    · subst hEE
      exact ⟨E, le_rfl, le_rfl, Category.id_comp _, Category.id_comp _⟩
    obtain ⟨h, hg⟩ | ⟨h, hg⟩ := hc E.2 E'.2 (fun e ↦ hEE (Subtype.ext e))
    · exact ⟨E', decompositionSubcomplex_mono h, le_rfl, hg, Category.id_comp _⟩
    · exact ⟨E, le_rfl, decompositionSubcomplex_mono h, Category.id_comp _, hg⟩
  obtain ⟨g, hg⟩ := exists_iSup_desc (fun E : c ↦ decompositionSubcomplex F E.1.X)
    (fun E ↦ E.1.g) hdir
  let X' : (nerve I).Subcomplex := ⨆ E : c, E.1.X
  have hle : decompositionSubcomplex F X' ≤ ⨆ E : c, decompositionSubcomplex F E.1.X := by
    rintro n ⟨s, hs, d⟩ hx
    rw [Subfunctor.iSup_obj]
    cases s with
    | leftOnly _ => exact Set.mem_iUnion.2 ⟨⟨E₀, hE₀⟩, trivial⟩
    | rightOnly l =>
      have hx' : (d : ComposableArrows I l) ∈ X'.obj (op ⦋l⦌) := hx
      rw [Subfunctor.iSup_obj] at hx'
      obtain ⟨E, hE⟩ := Set.mem_iUnion.1 hx'
      exact Set.mem_iUnion.2 ⟨E, hE⟩
    | mixed k l =>
      have hx' : (d : MixedData F k l).chain ∈ X'.obj (op ⦋l⦌) := hx
      rw [Subfunctor.iSup_obj] at hx'
      obtain ⟨E, hE⟩ := Set.mem_iUnion.1 hx'
      exact Set.mem_iUnion.2 ⟨E, hE⟩
  have hle' : ∀ E : c, decompositionSubcomplex F E.1.X ≤ decompositionSubcomplex F X' :=
    fun E ↦ decompositionSubcomplex_mono (le_iSup (fun E : c ↦ E.1.X) E)
  have hcomp : ∀ E : c, SSet.Subcomplex.homOfLE (hle' E) ≫ SSet.Subcomplex.homOfLE hle ≫ g =
      E.1.g := fun E ↦ by
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_comp]
    exact hg E
  let E' : PartialExtension F X₀ g₀ q :=
    { X := X'
      le_X := E₀.le_X.trans (le_iSup (fun E : c ↦ E.1.X) ⟨E₀, hE₀⟩)
      g := SSet.Subcomplex.homOfLE hle ≫ g
      restrict_g := by
        refine Eq.trans ?_ E₀.restrict_g
        rw [← hcomp ⟨E₀, hE₀⟩]
        rfl
      vertex_g := fun i hi ↦ by
        have hi' : ComposableArrows.mk₀ i ∈ X'.obj (op ⦋0⦌) := hi
        rw [Subfunctor.iSup_obj] at hi'
        obtain ⟨E, hE⟩ := Set.mem_iUnion.1 hi'
        refine Eq.trans ?_ (E.1.vertex_g i hE)
        rw [← hcomp E]
        rfl }
  exact ⟨E', fun E hE ↦ ⟨le_iSup (fun E : c ↦ E.1.X) ⟨E, hE⟩, hcomp ⟨E, hE⟩⟩⟩

variable (q) in
/-- The first stage: `K_{X₀}` with the map `g₀`. -/
def initial (h₀ : ∀ i hi, vertexDiagram F g₀ i hi = q i) : PartialExtension F X₀ g₀ q where
  X := X₀
  le_X := le_rfl
  g := g₀
  restrict_g := Category.id_comp g₀
  vertex_g := h₀

/-- The successor step of the source's construction: adjoin a nondegenerate simplex `σ ∉ X` of
`N(I)` whose faces lie in `X`. For a vertex the new map is `q_I`; otherwise the colimit `q_{I₀}`
extends the map on the boundary of the cell. Colimits are needed only at the first vertices of
the simplices of positive dimension outside `X₀`. -/
theorem exists_le_mem (E : PartialExtension F X₀ g₀ q)
    (hq : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ q i = (F.obj i).hom ≫
      SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F X₀) ≫ g₀)
    (hc : ∀ {n} (σ : ComposableArrows I (n + 1)), σ ∉ X₀.obj (op ⦋n + 1⦌) →
      σ ∈ (nerve I).nonDegenerate (n + 1) → IsColimitDiagram (q (σ.obj 0)))
    {n : ℕ} (σ : ComposableArrows I n) (hσ : σ ∉ E.X.obj (op ⦋n⦌))
    (hnd : σ ∈ (nerve I).nonDegenerate n) (hf : FacesIn E.X σ) :
    ∃ E' : PartialExtension F X₀ g₀ q, E ≤ E' ∧ σ ∈ E'.X.obj (op ⦋n⦌) := by
  let b := cellBoundaryLift F σ hf ≫ E.g
  have hl : concreteJoinInl ≫ b = simplicialJoinInl _ Δ[0] ≫ q (σ.obj 0) := by
    have h : concreteJoinInl ≫ cellBoundaryLift F σ hf = (F.obj (σ.obj 0)).hom ≫
        SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F E.X) := rfl
    rw [← Category.assoc, h, Category.assoc, E.prefix_g]
    exact (hq _).symm
  obtain ⟨h, hh, hv⟩ : ∃ h : concreteJoin (F.obj (σ.obj 0)).left Δ[n] ⟶ C,
      concreteJoinMapRight (SSet.boundary n).ι ≫ h = b ∧
      ∀ i (hi : ComposableArrows.mk₀ i ∈ (E.X ⊔ SSet.Subcomplex.ofSimplex σ).obj (op ⦋0⦌)),
        ComposableArrows.mk₀ i ∉ E.X.obj (op ⦋0⦌) →
        ∀ g' : (decompositionSubcomplex F (E.X ⊔ SSet.Subcomplex.ofSimplex σ) : SSet.{u}) ⟶ C,
          cellLift F σ ≫ g' = h → vertexDiagram F g' i hi = q i := by
    cases n with
    | zero =>
      obtain ⟨h, hh, hhc⟩ := exists_concreteJoin_extension_zero (q (σ.obj 0)) b hl
      refine ⟨h, hh, fun i hi hiX g' hg' ↦ ?_⟩
      have hσi : σ = ComposableArrows.mk₀ i := by
        obtain hi | hi := hi
        · exact (hiX hi).elim
        obtain ⟨f, hf'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
        refine ComposableArrows.ext₀ ?_
        have h0 : f.toOrderHom 0 = 0 :=
          @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _
        have h' := congrArg (fun c : ComposableArrows I 0 ↦ c.obj 0) hf'
        change σ.obj (f.toOrderHom 0) = i at h'
        rw [h0] at h'
        exact h'
      subst hσi
      change concreteJoinComparison _ Δ[0] ≫ cellLift F (ComposableArrows.mk₀ i) ≫ g' = q i
      rw [hg']
      exact hhc
    | succ m =>
      have hns : ∀ f : ⦋0⦌ ⟶ ⦋m + 1⦌, ¬ Function.Surjective f.toOrderHom := fun f hs ↦ by
        obtain ⟨a, ha⟩ := hs 0
        obtain ⟨b, hb⟩ := hs 1
        obtain rfl : a = b := @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _
        rw [ha] at hb
        exact absurd (congrArg Fin.val hb) (by simp)
      have h0 : ComposableArrows.mk₀ (σ.obj 0) ∈ E.X.obj (op ⦋0⦌) := by
        have h' := hf (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) (hns _)
        rwa [show (nerve I).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op σ =
          ComposableArrows.mk₀ (σ.obj 0) from ComposableArrows.ext₀ rfl] at h'
      have hb0 : concreteJoinMapRight (boundaryVertexZero m) ≫ cellBoundaryLift F σ hf =
          SSet.Subcomplex.lift (cellMap F (ComposableArrows.mk₀ (σ.obj 0)))
            (range_cellMap_le F h0) := by
        apply (cancel_mono (decompositionSubcomplex F E.X).ι).1
        change concreteJoinMapRight (boundaryVertexZero m) ≫
          concreteJoinMapRight (SSet.boundary (m + 1)).ι ≫ cellMap F σ = _
        rw [← Category.assoc, ← concreteJoinMapRight_comp, boundaryVertexZero_ι,
          concreteJoinMapRight_vertexZero_cellMap]
        rfl
      obtain ⟨h, hh⟩ := exists_concreteJoin_extension m (q (σ.obj 0))
          (hc σ (fun h ↦ hσ (E.le_X _ h)) hnd) b hl (by
        rw [← Category.assoc (concreteJoinMapRight _), hb0]
        exact E.vertex_g _ h0)
      refine ⟨h, hh, fun i hi hiX _ _ ↦ ?_⟩
      obtain hi | hi := hi
      · exact (hiX hi).elim
      obtain ⟨f, hf'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
      exact (hiX (hf' ▸ hf f (hns f))).elim
  obtain ⟨g', hg'₁, hg'₂⟩ := (isPushout_cell σ hσ hnd hf).exists_desc E.g h hh.symm
  exact ⟨E.extend le_sup_left g' hg'₁ fun i hi hiX ↦ hv i hi hiX g' hg'₂,
    E.le_extend _ _ _ _, Or.inr (SSet.Subcomplex.mem_ofSimplex_obj (X := nerve I) σ)⟩

/-- A maximal stage is defined on all of `K_F`. -/
theorem X_eq_top (E : PartialExtension F X₀ g₀ q) (hE : IsMax E)
    (hq : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ q i = (F.obj i).hom ≫
      SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F X₀) ≫ g₀)
    (hc : ∀ {n} (σ : ComposableArrows I (n + 1)), σ ∉ X₀.obj (op ⦋n + 1⦌) →
      σ ∈ (nerve I).nonDegenerate (n + 1) → IsColimitDiagram (q (σ.obj 0))) : E.X = ⊤ := by
  classical
  by_contra hne
  have hex : ∃ n, ∃ σ : ComposableArrows I n, σ ∉ E.X.obj (op ⦋n⦌) := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hne (le_antisymm le_top ?_)
    rintro ⟨⟨n⟩⟩ σ -
    exact hall n σ
  obtain ⟨n, ⟨σ, hσ⟩, hmin⟩ : ∃ n, (∃ σ : ComposableArrows I n, σ ∉ E.X.obj (op ⦋n⦌)) ∧
      ∀ m < n, ∀ τ : ComposableArrows I m, τ ∈ E.X.obj (op ⦋m⦌) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm τ ↦ by
      by_contra hτ
      exact Nat.find_min hex hm ⟨τ, hτ⟩⟩
  have hf : FacesIn E.X σ := by
    intro m f hfs
    cases n with
    | zero => exact (hfs fun _ ↦ ⟨0, @Subsingleton.elim _
        (inferInstanceAs (Subsingleton (Fin 1))) _ _⟩).elim
    | succ n =>
      obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hfs
      exact E.X.map θ.op (hmin n (Nat.lt_succ_self n) ((nerve I).map (SimplexCategory.δ i).op σ))
  have hnd : σ ∈ (nerve I).nonDegenerate n := by
    rintro ⟨m, hm, f, τ, rfl⟩
    exact hσ (E.X.map f.op (hmin m hm τ))
  obtain ⟨E', hEE', hσ'⟩ := E.exists_le_mem hq hc σ hσ hnd hf
  obtain ⟨hX, -⟩ := hE hEE'
  exact hσ (hX _ hσ')

end PartialExtension

variable (F) in
/-- The construction of HTT Proposition 4.2.3.4 started from a map `g₀ : K_{X₀} → C`. Suppose
that `q_I : K_I^▷ → C` extends `p_I = g₀|_K ∘ π_I` for every object `I`, that `g₀` restricts to
`q_I` along `π'_I` when `X_I ∈ X₀`, and that `q_{I₀}` is a colimit diagram for the first vertex
`I₀` of every nondegenerate simplex of positive dimension outside `X₀`. Then `g₀` extends to some
`q : K_F → C` with `q ∘ π'_I = q_I` for every `I`. -/
theorem exists_decompositionSubcomplex_extension (X₀ : (nerve I).Subcomplex)
    (g₀ : (decompositionSubcomplex F X₀ : SSet.{u}) ⟶ C)
    (q : ∀ i, simplicialRightCone (F.obj i).left ⟶ C)
    (h₀ : ∀ i hi, vertexDiagram F g₀ i hi = q i)
    (hq : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ q i = (F.obj i).hom ≫
      SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F X₀) ≫ g₀)
    (hc : ∀ {n} (σ : ComposableArrows I (n + 1)), σ ∉ X₀.obj (op ⦋n + 1⦌) →
      σ ∈ (nerve I).nonDegenerate (n + 1) → IsColimitDiagram (q (σ.obj 0))) :
    ∃ r : decompositionSSet F ⟶ C, (decompositionSubcomplex F X₀).ι ≫ r = g₀ ∧
      ∀ i, coneMap F i ≫ r = q i := by
  have : Nonempty (PartialExtension F X₀ g₀ q) := ⟨PartialExtension.initial q h₀⟩
  obtain ⟨E, hE⟩ := zorn_le_nonempty (α := PartialExtension F X₀ g₀ q) fun c hc hne ↦
    PartialExtension.bddAbove c hc hne
  have hX := E.X_eq_top hE hq hc
  have hle : SSet.Subcomplex.range (𝟙 (decompositionSSet F)) ≤
      decompositionSubcomplex F E.X := by
    rw [hX, decompositionSubcomplex_top]
    exact le_top
  refine ⟨SSet.Subcomplex.lift (𝟙 _) hle ≫ E.g, E.restrict_g, fun i ↦ ?_⟩
  rw [← concreteJoinComparison_cellMap]
  exact E.vertex_g i (by rw [hX]; trivial)

variable (F) in
/-- When `X₀` contains every vertex, the maps `q_I` are those of `g₀`, and `g₀` extends over `K_F`
as soon as it restricts to a colimit diagram at the first vertex `I₀` of every nondegenerate
simplex of positive dimension outside `X₀`. -/
theorem exists_decompositionSubcomplex_extension_of_vertices (X₀ : (nerve I).Subcomplex)
    (g₀ : (decompositionSubcomplex F X₀ : SSet.{u}) ⟶ C)
    (hX₀ : ∀ i, ComposableArrows.mk₀ i ∈ X₀.obj (op ⦋0⦌))
    (hc : ∀ {n} (σ : ComposableArrows I (n + 1)), σ ∉ X₀.obj (op ⦋n + 1⦌) →
      σ ∈ (nerve I).nonDegenerate (n + 1) →
        IsColimitDiagram (vertexDiagram F g₀ _ (hX₀ (σ.obj 0)))) :
    ∃ r : decompositionSSet F ⟶ C, (decompositionSubcomplex F X₀).ι ≫ r = g₀ := by
  obtain ⟨r, hr, -⟩ := exists_decompositionSubcomplex_extension F X₀ g₀
    (fun i ↦ vertexDiagram F g₀ i (hX₀ i)) (fun _ _ ↦ rfl) (fun i ↦ by
      change simplicialJoinInl _ Δ[0] ≫ concreteJoinComparison _ Δ[0] ≫ _ ≫ g₀ = _
      rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison]
      rfl) hc
  exact ⟨r, hr⟩

variable (F) in
/-- **HTT Proposition 4.2.3.4**, first assertion. Let `p : K → C` be a diagram, `F` a diagram
of simplicial sets over `K` indexed by `I`, and `q_I : K_I^▷ → C` a colimit diagram extending
`p ∘ π_I` for each object `I`. Then some `q : K_F → C` extends `p` and restricts to `q_I` along
each `π'_I : K_I^▷ → K_F`. -/
theorem exists_decomposition_extension (p : K ⟶ C)
    (q : ∀ i, simplicialRightCone (F.obj i).left ⟶ C)
    (hq : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ q i = (F.obj i).hom ≫ p)
    (hc : ∀ i, IsColimitDiagram (q i)) :
    ∃ r : decompositionSSet F ⟶ C, prefixInclusion F ≫ r = p ∧ ∀ i, coneMap F i ≫ r = q i := by
  let g₀ : (decompositionSubcomplex F ⊥ : SSet.{u}) ⟶ C :=
    SSet.Subcomplex.homOfLE (decompositionSubcomplex_bot F).le ≫
      inv (SSet.Subcomplex.toRange (prefixInclusion F)) ≫ p
  have hp : SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F ⊥) ≫ g₀ = p :=
    IsIso.hom_inv_id_assoc (SSet.Subcomplex.toRange (prefixInclusion F)) p
  obtain ⟨r, hr, hrq⟩ := exists_decompositionSubcomplex_extension F ⊥ g₀ q
    (fun _ hi ↦ (hi : False).elim) (fun i ↦ (hq i).trans (by rw [hp])) (fun σ _ _ ↦ hc _)
  exact ⟨r, (congrArg (SSet.Subcomplex.lift (prefixInclusion F) (range_prefixInclusion_le F ⊥) ≫ ·)
    hr).trans hp, hrq⟩

variable (F) in
/-- **HTT Proposition 4.2.3.4**, first assertion, with colimits in the printed sense of
Definition 1.2.13.4: `C` is an ∞-category and each `q_I` is initial in `C_{p_I/}` in the sense of
Remark 1.2.12.6. -/
theorem exists_decomposition_extension_of_isHInitial [C.Quasicategory] (p : K ⟶ C)
    (q : ∀ i, simplicialRightCone (F.obj i).left ⟶ C)
    (hq : ∀ i, simplicialRightConeDiagram.app (F.obj i).left ≫ q i = (F.obj i).hom ≫ p)
    (hc : ∀ i, SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl (F.obj i).left Δ[0] ≫ q i)).symm
        ⟨q i, rfl⟩)) :
    ∃ r : decompositionSSet F ⟶ C, prefixInclusion F ≫ r = p ∧ ∀ i, coneMap F i ≫ r = q i :=
  exists_decomposition_extension F p q hq fun i ↦ (isColimitDiagram_iff_isHInitial _).2 (hc i)

end Assembly

end

end HigherToposTheory.DiagramDecomposition
