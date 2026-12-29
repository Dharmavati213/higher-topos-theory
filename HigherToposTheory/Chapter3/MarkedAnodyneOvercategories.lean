/-
The joined lifting problems of squares against relative overcategory and undercategory
comparisons follow the proofs of `hasLiftingProperty_relativeOvercategory_of_join` in
HigherToposTheory/Chapter2/RelativeOvercategoryRightFibration.lean and of
`hasLiftingProperty_join_iff_relativeUndercategory` in
HigherToposTheory/Chapter2/RelativeUndercategoryLifting.lean. Those adapt the lifting argument of
`hasLiftingProperty_of_joinExtensionsRelativeComparison` in
LeanFormalizations/Quasicategories/UndercategoryRelativeLifting.lean. The last outer horn case
`JoinLiftingProblem.hasLift_of_isCartesianEdge` follows the proof of
`rlp_monomorphisms_leftJoinExtensionsRelativeComparison_horn` in
LeanFormalizations/Quasicategories/LeftHornRelativeOvercategoryLifting.lean. Both shared files are
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter2.RelativeOvercategories
import LeanFormalizations.Quasicategories.StandardBoundaryHornJoinPushout
import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Marked anodyne maps and overcategories

HTT Remark 3.1.1.10 and Proposition 3.1.1.11 (April 9, 2017, printed p. 151,
[PDF p. 169](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=169)).

## Remark 3.1.1.10

Over a base `S♯` every edge is marked, so the conditions of Proposition 3.1.1.6 for a map
`(Y, E) ⟶ S♯` say that `Y ⟶ S` is an inner fibration with enough Cartesian lifts and that `E` is
the set of Cartesian edges. This is `rlp_markedAnodyne_toSharp_iff`, and
`rlp_markedAnodyne_toSharp_iff_eq_natural` states it as `(Y, E) = Y♮` (Definition 3.1.1.8).

## Joined lifting problems

Let `j : K ⟶ L` and `k : A ⟶ B` be maps and `p : X ⟶ S`. A `JoinLiftingProblem j k p` consists of
maps `K ⋆ B ⟶ X` and `L ⋆ A ⟶ X` that agree on `K ⋆ A`, and a map `L ⋆ B ⟶ S` under both. It is a
lifting problem for the map from the pushout of the two joins to `L ⋆ B`, without choosing that
pushout. Both kinds of slice lifting problems are of this form:

* a square of `j` against the relative overcategory comparison
  `X/q ⟶ X/(k ≫ q) ×_{S/(k ≫ q ≫ p)} S/(q ≫ p)` of Proposition 2.1.2.1 (`ofOvercategory`);
* a square of `k` against the relative undercategory comparison
  `X_{σ/} ⟶ X_{(j ≫ σ)/} ×_{S_{(j ≫ σ ≫ p)/}} S_{(σ ≫ p)/}` (`ofUndercategory`).

A solution of the joined problem solves the square (`hasLift_of_ofOvercategory`,
`hasLift_of_ofUndercategory`). Conversely a joined problem comes from the undercategory square
`underCommSq` for its restriction `leftVertex` to `L`, and a lift there solves it
(`hasLift_of_underCommSq`). In both directions the restriction to the right factor
`B ⊆ K ⋆ B` is the map `B ⟶ X` of the overcategory, or the image of the bottom map of the
undercategory square.

For `j = (∂Δᵐ ⊆ Δᵐ)` and `k = (Λⁿ⁺¹ₙ₊₁ ⊆ Δⁿ⁺¹)` the pushout is the last outer horn of
`Δᵐ ⋆ Δⁿ⁺¹ ≅ Δᵐ⁺ⁿ⁺²`, and the final edge of `Δⁿ⁺¹` becomes the final edge of the horn. The shared
boundary–horn join pushouts make this identification, and the criterion of Remark 2.4.1.4 solves
the problem when that edge goes to a `p`-Cartesian edge (`hasLift_of_isCartesianEdge`).

## Proposition 3.1.1.11

The source shows that the maps `f` with the stated property form a weakly saturated class and
checks the generators. We obtain weak saturation from a lifting property in `Set⁺_Δ`. For an inner
fibration `p`, a simplex `σ : Δᵐ ⟶ X` and a map `g : N ⟶ X_{∂σ/} ×_{S_{∂(pσ)/}} S_{pσ/}` from a
marked simplicial set whose marked edges go to edges with `p`-Cartesian image in `X`, the class
`cartesianUndercategoryMaps` contains the base change of the relative undercategory comparison
along `g`, marked by pulling back the marking of `N`. Maps with the left lifting property against
this class form a weakly saturated class (`isWeaklySaturated_llp`), and it contains the generators
of Definition 3.1.1.1:

* (1) the underlying map is an inner horn, and the relative undercategory comparison is a left
  fibration (Proposition 2.1.2.1);
* (2) the underlying lifting problem is the last outer horn problem above, whose final edge is the
  image of the marked final edge of `Δⁿ⁺¹`;
* (3) and (4) the underlying map is an identity, and the marking of the source of a test map is
  pulled back from its target.

So every marked anodyne map lifts against this class
(`markedAnodyne_le_llp_cartesianUndercategoryMaps`). Given `q : B ⟶ X` as in the proposition, a
square of `∂Δᵐ ⊆ Δᵐ` against `X/q ⟶ X/q₀ ×_{S/pq₀} S/pq` gives a joined problem and then an
undercategory square. Taking `N = B` and `g` the bottom map of that square, whose image in `X` is
`q`, the lift of `f` against the test map solves the square
(`trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne`).

The source notes that the conclusion holds whenever the underlying map of `f` is left anodyne.
Here generator (1) uses that inner horn inclusions are left horn inclusions, and the identities in
(3) and (4) need no lifting at all. We pull the marking back from `N` instead of marking `X` by its
`p`-Cartesian edges: a marked simplicial set must mark its degenerate edges, and the Book does not
yet prove that degenerate edges are Cartesian for every inner fibration. So far it proves this only
when the base is an ∞-category (Corollary 2.4.1.6) or `p` is a Cartesian fibration.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Joined lifting problems -/

/-- A lifting problem for the map `(K ⋆ B) ⊔_{K ⋆ A} (L ⋆ A) ⟶ L ⋆ B` induced by `j : K ⟶ L`
and `k : A ⟶ B` against `p : X ⟶ S`, given by the restrictions to the two joins and the image of
`L ⋆ B` in `S`. -/
structure JoinLiftingProblem {K L A B X S : SSet.{u}} (j : K ⟶ L) (k : A ⟶ B) (p : X ⟶ S) where
  /-- The restriction to `K ⋆ B`. -/
  left : simplicialJoin K B ⟶ X
  /-- The restriction to `L ⋆ A`. -/
  right : simplicialJoin L A ⟶ X
  /-- The prescribed image of `L ⋆ B`. -/
  base : simplicialJoin L B ⟶ S
  /-- The two restrictions agree on `K ⋆ A`. -/
  w : simplicialJoinBifunctor.map (j ×ₘ 𝟙 A) ≫ right =
    simplicialJoinBifunctor.map (𝟙 K ×ₘ k) ≫ left
  /-- The restriction to `K ⋆ B` lies over `base`. -/
  w_left : simplicialJoinBifunctor.map (j ×ₘ 𝟙 B) ≫ base = left ≫ p
  /-- The restriction to `L ⋆ A` lies over `base`. -/
  w_right : simplicialJoinBifunctor.map (𝟙 L ×ₘ k) ≫ base = right ≫ p

namespace JoinLiftingProblem

variable {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {p : X ⟶ S}

/-- A solution of a joined lifting problem: a map `L ⋆ B ⟶ X` over `base` with the given
restrictions. -/
def HasLift (P : JoinLiftingProblem j k p) : Prop :=
  ∃ l : simplicialJoin L B ⟶ X, simplicialJoinBifunctor.map (j ×ₘ 𝟙 B) ≫ l = P.left ∧
    simplicialJoinBifunctor.map (𝟙 L ×ₘ k) ≫ l = P.right ∧ l ≫ p = P.base

/-! #### Squares against relative overcategories -/

section Overcategory

variable {q : B ⟶ X} {x : K ⟶ simplicialOvercategory q}
  {y : L ⟶ relativeSimplicialOvercategory k q p}

/-- The joined lifting problem of a square of `j` against the relative overcategory comparison
`X/q ⟶ X/(k ≫ q) ×_{S/(k ≫ q ≫ p)} S/(q ≫ p)`. -/
def ofOvercategory (sq : CommSq x j (simplicialOvercategoryRelativeComparison k q p) y) :
    JoinLiftingProblem j k p where
  left := (simplicialOvercategoryHomEquiv q K x).val
  right := (simplicialOvercategoryHomEquiv (k ≫ q) L (y ≫ pullback.fst _ _)).val
  base := (simplicialOvercategoryHomEquiv (q ≫ p) L (y ≫ pullback.snd _ _)).val
  w := by
    have h : x ≫ simplicialOvercategoryRestrict (p := q) (r := k ≫ q) k rfl =
        j ≫ (y ≫ pullback.fst _ _) := by
      rw [← simplicialOvercategoryRelativeComparison_fst (q := p), ← Category.assoc, sq.w,
        Category.assoc]
    have h' := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (k ≫ q) K z).val) h
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality] at h'
    exact h'.symm
  w_left := by
    have h : x ≫ simplicialOvercategoryPostcomp q p = j ≫ (y ≫ pullback.snd _ _) := by
      rw [← simplicialOvercategoryRelativeComparison_snd (k := k), ← Category.assoc, sq.w,
        Category.assoc]
    have h' := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (q ≫ p) K z).val) h
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality] at h'
    exact h'.symm
  w_right := by
    have h : (y ≫ pullback.fst _ _) ≫
          simplicialOvercategoryChange (r := k ≫ q ≫ p) (k ≫ q) (𝟙 A) p (by
            rw [Category.id_comp, Category.assoc]) =
        (y ≫ pullback.snd _ _) ≫
          simplicialOvercategoryRestrict (p := q ≫ p) (r := k ≫ q ≫ p) k rfl := by
      simp only [Category.assoc, pullback.condition]
    have h' := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (k ≫ q ≫ p) L z).val) h
    simpa only [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] using h'.symm

/-- The restriction to `K ⋆ B` of the joined lifting problem of an overcategory square restricts
to the diagram `q` on `B`. -/
theorem inr_ofOvercategory_left
    (sq : CommSq x j (simplicialOvercategoryRelativeComparison k q p) y) :
    simplicialJoinInr K B ≫ (ofOvercategory sq).left = q :=
  (simplicialOvercategoryHomEquiv q K x).property

/-- A solution of the joined lifting problem solves the overcategory square. -/
theorem hasLift_of_ofOvercategory
    (sq : CommSq x j (simplicialOvercategoryRelativeComparison k q p) y)
    (h : (ofOvercategory sq).HasLift) : sq.HasLift := by
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := h
  have hq : simplicialJoinInr L B ≫ l = q := by
    have hincl := simplicialJoinInr_naturality j (𝟙 B)
    rw [Category.id_comp] at hincl
    rw [← hincl, Category.assoc, hl₁]
    exact inr_ofOvercategory_left sq
  let m := (simplicialOvercategoryHomEquiv q L).symm ⟨l, hq⟩
  have hm : (simplicialOvercategoryHomEquiv q L m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv q K).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hm]
    exact hl₁
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst]
      apply (simplicialOvercategoryHomEquiv (k ≫ q) L).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, hm]
      exact hl₂
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd]
      apply (simplicialOvercategoryHomEquiv (q ≫ p) L).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, hm]
      exact hl₃

end Overcategory

/-! #### Squares against relative undercategories -/

section Undercategory

variable {σ : L ⟶ X} {t : A ⟶ simplicialUndercategory σ}
  {b : B ⟶ relativeSimplicialUndercategory j σ p}

/-- The joined lifting problem of a square of `k` against the relative undercategory comparison
`X_{σ/} ⟶ X_{(j ≫ σ)/} ×_{S_{(j ≫ σ ≫ p)/}} S_{(σ ≫ p)/}`. -/
def ofUndercategory (sq : CommSq t k (simplicialUndercategoryRelativeComparison j σ p) b) :
    JoinLiftingProblem j k p where
  left := (simplicialUndercategoryHomEquiv (j ≫ σ) B (b ≫ pullback.fst _ _)).val
  right := (simplicialUndercategoryHomEquiv σ A t).val
  base := (simplicialUndercategoryHomEquiv (σ ≫ p) B (b ≫ pullback.snd _ _)).val
  w := by
    have h : t ≫ simplicialUndercategoryChange (r := j ≫ σ) σ j (𝟙 X) (by simp) =
        k ≫ (b ≫ pullback.fst _ _) := by
      rw [← simplicialUndercategoryRelativeComparison_fst (q := p), ← Category.assoc, sq.w,
        Category.assoc]
    have h' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (j ≫ σ) A z).val) h
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
      Category.comp_id] at h'
    exact h'
  w_left := by
    have h : (b ≫ pullback.fst _ _) ≫
          simplicialUndercategoryChange (r := j ≫ σ ≫ p) (j ≫ σ) (𝟙 K) p (by simp) =
        (b ≫ pullback.snd _ _) ≫
          simplicialUndercategoryChange (r := j ≫ σ ≫ p) (σ ≫ p) j (𝟙 S) (by simp) := by
      rw [Category.assoc b, Category.assoc b]
      exact congrArg (b ≫ ·) pullback.condition
    have h' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (j ≫ σ ≫ p) B z).val) h
    simpa only [simplicialUndercategoryHomEquiv_change, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using h'.symm
  w_right := by
    have h : t ≫ simplicialUndercategoryChange (r := σ ≫ p) σ (𝟙 L) p (by simp) =
        k ≫ (b ≫ pullback.snd _ _) := by
      rw [← simplicialUndercategoryRelativeComparison_snd (i := j), ← Category.assoc, sq.w,
        Category.assoc]
    have h' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (σ ≫ p) A z).val) h
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h'
    exact h'.symm

/-- The restriction of the joined lifting problem of an undercategory square to the right factor
`B ⊆ K ⋆ B` is the image of `b` in `X`. -/
theorem inr_ofUndercategory_left
    (sq : CommSq t k (simplicialUndercategoryRelativeComparison j σ p) b) :
    simplicialJoinInr K B ≫ (ofUndercategory sq).left =
      b ≫ pullback.fst _ _ ≫ simplicialUndercategoryProjection (j ≫ σ) := by
  rw [← Category.assoc, simplicialUndercategoryProjection_homEquiv]
  rfl

/-- A solution of the joined lifting problem solves the undercategory square. -/
theorem hasLift_of_ofUndercategory
    (sq : CommSq t k (simplicialUndercategoryRelativeComparison j σ p) b)
    (h : (ofUndercategory sq).HasLift) : sq.HasLift := by
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := h
  have hσ : simplicialJoinInl L B ≫ l = σ := by
    have hincl := simplicialJoinInl_naturality (𝟙 L) k
    rw [Category.id_comp] at hincl
    rw [← hincl, Category.assoc, hl₂]
    exact (simplicialUndercategoryHomEquiv σ A t).property
  let m := (simplicialUndercategoryHomEquiv σ B).symm ⟨l, hσ⟩
  have hm : (simplicialUndercategoryHomEquiv σ B m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv σ A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hm]
    exact hl₂
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst]
      apply (simplicialUndercategoryHomEquiv (j ≫ σ) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, hm, Category.comp_id]
      exact hl₁
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd]
      apply (simplicialUndercategoryHomEquiv (σ ≫ p) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, hm, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      exact hl₃

end Undercategory

/-! #### From a joined lifting problem to an undercategory square -/

section ToUndercategory

variable (P : JoinLiftingProblem j k p)

/-- The restriction `L ⟶ X` of a joined lifting problem to its left factor. -/
def leftVertex : L ⟶ X :=
  simplicialJoinInl L A ≫ P.right

/-- The left factor of the restriction to `K ⋆ B` is `j ≫ P.leftVertex`. -/
theorem inl_left : simplicialJoinInl K B ≫ P.left = j ≫ P.leftVertex := by
  calc simplicialJoinInl K B ≫ P.left
      = simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ k) ≫ P.left := by
        rw [← Category.assoc (simplicialJoinInl K A), simplicialJoinInl_naturality,
          Category.id_comp]
    _ = simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 A) ≫ P.right := by
        rw [P.w]
    _ = j ≫ P.leftVertex := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
        rfl

/-- The left factor of `base` is the image of `P.leftVertex`. -/
theorem inl_base : simplicialJoinInl L B ≫ P.base = P.leftVertex ≫ p := by
  calc simplicialJoinInl L B ≫ P.base
      = simplicialJoinInl L A ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ k) ≫ P.base := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    _ = P.leftVertex ≫ p := by
        rw [P.w_right, ← Category.assoc]
        rfl

/-- The top map of the undercategory square of a joined lifting problem. -/
def underTop : A ⟶ simplicialUndercategory P.leftVertex :=
  (simplicialUndercategoryHomEquiv P.leftVertex A).symm ⟨P.right, rfl⟩

/-- The first component of the bottom map of the undercategory square. -/
def underBottomLeft : B ⟶ simplicialUndercategory (j ≫ P.leftVertex) :=
  (simplicialUndercategoryHomEquiv (j ≫ P.leftVertex) B).symm ⟨P.left, P.inl_left⟩

/-- The second component of the bottom map of the undercategory square. -/
def underBottomBase : B ⟶ simplicialUndercategory (P.leftVertex ≫ p) :=
  (simplicialUndercategoryHomEquiv (P.leftVertex ≫ p) B).symm ⟨P.base, P.inl_base⟩

/-- The bottom map of the undercategory square of a joined lifting problem. -/
def underBottom : B ⟶ relativeSimplicialUndercategory j P.leftVertex p :=
  pullback.lift P.underBottomLeft P.underBottomBase (by
    apply (simplicialUndercategoryHomEquiv (j ≫ P.leftVertex ≫ p) B).injective
    apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_change, underBottomLeft, underBottomBase,
      Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
    exact P.w_left.symm)

/-- The undercategory square of a joined lifting problem. -/
theorem underCommSq :
    CommSq P.underTop k (simplicialUndercategoryRelativeComparison j P.leftVertex p)
      P.underBottom := by
  constructor
  apply pullback.hom_ext
  · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst, Category.assoc,
      underBottom, pullback.lift_fst]
    apply (simplicialUndercategoryHomEquiv (j ≫ P.leftVertex) A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality]
    simp only [underTop, underBottomLeft, Equiv.apply_symm_apply, Category.comp_id]
    exact P.w
  · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd, Category.assoc,
      underBottom, pullback.lift_snd]
    apply (simplicialUndercategoryHomEquiv (P.leftVertex ≫ p) A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality]
    simp only [underTop, underBottomBase, Equiv.apply_symm_apply, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact P.w_right.symm

/-- The image in `X` of the bottom map of the undercategory square is the restriction of the
joined lifting problem to the right factor `B ⊆ K ⋆ B`. -/
theorem underBottom_fst_projection :
    P.underBottom ≫ pullback.fst _ _ ≫ simplicialUndercategoryProjection (j ≫ P.leftVertex) =
      simplicialJoinInr K B ≫ P.left := by
  rw [underBottom, pullback.lift_fst_assoc, simplicialUndercategoryProjection_homEquiv]
  simp only [underBottomLeft, Equiv.apply_symm_apply]

/-- A lift in the undercategory square of a joined lifting problem solves the problem. -/
theorem hasLift_of_underCommSq (h : P.underCommSq.HasLift) : P.HasLift := by
  obtain ⟨⟨m⟩⟩ := h
  refine ⟨(simplicialUndercategoryHomEquiv P.leftVertex B m.l).val, ?_, ?_, ?_⟩
  · have h' := congrArg (· ≫ pullback.fst _ _) m.fac_right
    simp only [Category.assoc, simplicialUndercategoryRelativeComparison_fst, underBottom,
      pullback.lift_fst] at h'
    have h'' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (j ≫ P.leftVertex) B z).val)
      h'
    simp only [simplicialUndercategoryHomEquiv_change, underBottomLeft, Equiv.apply_symm_apply,
      Category.comp_id] at h''
    exact h''
  · have h' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv P.leftVertex A z).val)
      m.fac_left
    simp only [simplicialUndercategoryHomEquiv_naturality, underTop, Equiv.apply_symm_apply] at h'
    exact h'
  · have h' := congrArg (· ≫ pullback.snd _ _) m.fac_right
    simp only [Category.assoc, simplicialUndercategoryRelativeComparison_snd, underBottom,
      pullback.lift_snd] at h'
    have h'' := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (P.leftVertex ≫ p) B z).val)
      h'
    simp only [simplicialUndercategoryHomEquiv_change, underBottomBase, Equiv.apply_symm_apply,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h''
    exact h''

end ToUndercategory

end JoinLiftingProblem

/-! #### The last outer horn -/

section LastHorn

/-- The Cartesian criterion for last outer horns (Remark 2.4.1.4), for a horn of dimension
`D ≥ 2` whose index has value `D` and an edge `a` of the horn onto its last two vertices. -/
private theorem hasLift_horn_of_isCartesianEdge {X S : SSet.{u}} (p : X ⟶ S) {D : ℕ}
    (hD : 2 ≤ D) (i : Fin (D + 1)) (hi : i.val = D) {d : (Λ[D, i] : SSet.{u}) ⟶ X}
    {c : Δ[D] ⟶ S} (sq : CommSq d (horn D i).ι p c) (a : (Δ[1] : SSet.{u}) ⟶ Λ[D, i])
    (f : ⦋1⦌ ⟶ ⦋D⦌) (ha : a ≫ (horn D i).ι = SSet.stdSimplex.map f)
    (hf : ∀ v : Fin 2, (f.toOrderHom v).val + 1 = D + v.val) (hc : IsCartesianEdge p (a ≫ d)) :
    sq.HasLift := by
  obtain ⟨N, rfl⟩ : ∃ N, D = 0 + N + 2 := ⟨D - 2, by omega⟩
  obtain rfl : i = Fin.last _ := Fin.ext hi
  have hae : a = LeanFormalizations.Quasicategories.lastOuterHornFinalEdge N := by
    apply (cancel_mono (horn (0 + N + 2) (Fin.last (0 + N + 2))).ι).1
    rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion, ha]
    apply congrArg SSet.stdSimplex.map
    ext v : 3
    apply Fin.ext
    fin_cases v
    · have := hf 0
      change (f.toOrderHom 0).val = 0 + N + 1
      simp only [Fin.val_zero] at this
      omega
    · have := hf 1
      change (f.toOrderHom 1).val = 0 + N + 2
      simp only [Fin.val_one] at this
      omega
  exact (isCartesianEdge_iff_hasLift_lastOuterHorn p (a ≫ d)).1 hc N sq (by rw [hae])

end LastHorn

namespace JoinLiftingProblem

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The case `m = 0` of `hasLift_of_isCartesianEdge`: `∂Δ⁰` is empty and the joined pushout is the
last outer horn of `Δ⁰ ⋆ Δⁿ⁺¹ ≅ Δⁿ⁺²`. -/
private theorem hasLift_of_isCartesianEdge_zero {n : ℕ}
    (P : JoinLiftingProblem (∂Δ[0]).ι (Λ[n + 1, Fin.last (n + 1)]).ι p)
    (h : IsCartesianEdge p (MarkedSSet.finalEdge n ≫ simplicialJoinInr _ _ ≫ P.left)) :
    P.HasLift := by
  obtain ⟨e, inl, inr, po, hι₁, hι₂, hbase⟩ : ∃ (e : simplicialJoin (Δ[0] : SSet.{u}) Δ[n + 1] ≅
      Δ[n + 2]) (inl : simplicialJoin (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶
        Λ[n + 2, (Fin.last (n + 1)).succ])
      (inr : simplicialJoin (∂Δ[0] : SSet.{u}) Δ[n + 1] ⟶ Λ[n + 2, (Fin.last (n + 1)).succ]),
      IsPushout
        (simplicialJoinBifunctor.map ((∂Δ[0]).ι ×ₘ 𝟙 (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})))
        (simplicialJoinBifunctor.map (𝟙 (∂Δ[0] : SSet.{u}) ×ₘ (Λ[n + 1, Fin.last (n + 1)]).ι))
        inl inr ∧
      inl ≫ (horn (n + 2) (Fin.last (n + 1)).succ).ι =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (Λ[n + 1, Fin.last (n + 1)]).ι) ≫
          e.hom ∧
      inr ≫ (horn (n + 2) (Fin.last (n + 1)).succ).ι =
        simplicialJoinBifunctor.map ((∂Δ[0]).ι ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})) ≫ e.hom ∧
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n + 1] ≫ e.hom = SSet.stdSimplex.δ 0 :=
    ⟨LeanFormalizations.Quasicategories.prefixPointJoinStdIso.{u} (n + 1), _, _,
      LeanFormalizations.Quasicategories.zeroBoundaryHornJoin_isPushout.{u} (Fin.last (n + 1)),
      LeanFormalizations.Quasicategories.prefixPointJoinHornToHorn_ι.{u} (Fin.last (n + 1)),
      LeanFormalizations.Quasicategories.zeroBoundaryJoinToHorn_comp_inclusion.{u}
        (Fin.last (n + 1)),
      LeanFormalizations.Quasicategories.prefixPointJoinStdIso_base.{u} (n + 1)⟩
  let d := po.desc P.right P.left P.w
  have hd₁ := po.inl_desc P.right P.left P.w
  have hd₂ := po.inr_desc P.right P.left P.w
  have sq : CommSq d (horn (n + 2) (Fin.last (n + 1)).succ).ι p (e.inv ≫ P.base) := ⟨by
    apply po.hom_ext
    · rw [reassoc_of% hd₁, reassoc_of% hι₁, Iso.hom_inv_id_assoc]
      exact P.w_right.symm
    · rw [reassoc_of% hd₂, reassoc_of% hι₂, Iso.hom_inv_id_assoc]
      exact P.w_left.symm⟩
  let a := MarkedSSet.finalEdge n ≫ simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1] ≫ inr
  have ha : a ≫ (horn (n + 2) (Fin.last (n + 1)).succ).ι = SSet.stdSimplex.map
      (SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _) ≫
        SimplexCategory.δ 0) := by
    rw [Category.assoc, Category.assoc, hι₂, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.id_comp, hbase, Functor.map_comp]
    rfl
  have : sq.HasLift := hasLift_horn_of_isCartesianEdge p (D := n + 2) (by omega)
    (Fin.last (n + 1)).succ (by simp) sq a _ ha
    (fun v ↦ by fin_cases v <;> simp [SimplexCategory.δ] <;> rfl)
    (by rw [Category.assoc, Category.assoc, hd₂]; exact h)
  refine ⟨e.hom ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← hι₂, Category.assoc, sq.fac_left, hd₂]
  · rw [← Category.assoc, ← hι₁, Category.assoc, sq.fac_left, hd₁]
  · rw [Category.assoc, sq.fac_right, Iso.hom_inv_id_assoc]

/-- The case `m + 1` of `hasLift_of_isCartesianEdge`, through the boundary–horn join pushout. -/
private theorem hasLift_of_isCartesianEdge_succ {m n : ℕ}
    (P : JoinLiftingProblem (∂Δ[m + 1]).ι (Λ[n + 1, Fin.last (n + 1)]).ι p)
    (h : IsCartesianEdge p (MarkedSSet.finalEdge n ≫ simplicialJoinInr _ _ ≫ P.left)) :
    P.HasLift := by
  let i' := LeanFormalizations.Quasicategories.standardBoundaryHornJoinIndex (m := m)
    (Fin.last (n + 1))
  have hinr₀ : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[m + 1] : SSet.{u})
      Δ[n + 1] ≫ (LeanFormalizations.Quasicategories.standardBoundaryHornJoinIso.{u} m n).hom =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋m + 1⦌ ⦋n + 1⦌ ≫
          (LeanFormalizations.Quasicategories.joinLeftCofaceOrdinalIso m (n + 1)).hom) := by
    simp only [LeanFormalizations.Quasicategories.standardBoundaryHornJoinIso, Iso.trans_hom,
      Functor.mapIso_hom, ← Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Functor.map_comp]
  obtain ⟨e, inl, inr, po, hι₁, hι₂, hinr⟩ : ∃ (e : simplicialJoin (Δ[m + 1] : SSet.{u}) Δ[n + 1] ≅
      Δ[m + n + 3]) (inl : simplicialJoin (∂Δ[m + 1] : SSet.{u}) Δ[n + 1] ⟶ Λ[m + n + 3, i'])
      (inr : simplicialJoin (Δ[m + 1] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶
        Λ[m + n + 3, i']),
      IsPushout
        (simplicialJoinBifunctor.map (𝟙 (∂Δ[m + 1] : SSet.{u}) ×ₘ
          (Λ[n + 1, Fin.last (n + 1)]).ι))
        (simplicialJoinBifunctor.map ((∂Δ[m + 1]).ι ×ₘ
          𝟙 (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})))
        inl inr ∧
      inl ≫ (horn (m + n + 3) i').ι =
        simplicialJoinBifunctor.map ((∂Δ[m + 1]).ι ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})) ≫ e.hom ∧
      inr ≫ (horn (m + n + 3) i').ι =
        simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ
          (Λ[n + 1, Fin.last (n + 1)]).ι) ≫ e.hom ∧
      simplicialJoinInr (Δ[m + 1] : SSet.{u}) Δ[n + 1] ≫ e.hom =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋m + 1⦌ ⦋n + 1⦌ ≫
          (LeanFormalizations.Quasicategories.joinLeftCofaceOrdinalIso m (n + 1)).hom) :=
    ⟨LeanFormalizations.Quasicategories.standardBoundaryHornJoinIso.{u} m n, _, _,
      LeanFormalizations.Quasicategories.standardBoundaryHornJoin_isPushout.{u} (m := m)
        (Fin.last (n + 1)),
      LeanFormalizations.Quasicategories.standardBoundaryJoinToHorn_comp_inclusion.{u} (m := m)
        (Fin.last (n + 1)),
      LeanFormalizations.Quasicategories.standardHornJoinToHorn_comp_inclusion.{u} (m := m)
        (Fin.last (n + 1)), hinr₀⟩
  let d := po.desc P.left P.right P.w.symm
  have hd₁ := po.inl_desc P.left P.right P.w.symm
  have hd₂ := po.inr_desc P.left P.right P.w.symm
  have sq : CommSq d (horn (m + n + 3) i').ι p (e.inv ≫ P.base) := ⟨by
    apply po.hom_ext
    · rw [reassoc_of% hd₁, reassoc_of% hι₁, Iso.hom_inv_id_assoc]
      exact P.w_left.symm
    · rw [reassoc_of% hd₂, reassoc_of% hι₂, Iso.hom_inv_id_assoc]
      exact P.w_right.symm⟩
  let a := MarkedSSet.finalEdge n ≫ simplicialJoinInr (∂Δ[m + 1] : SSet.{u}) Δ[n + 1] ≫ inl
  have ha : a ≫ (horn (m + n + 3) i').ι = SSet.stdSimplex.map
      (SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _) ≫
        AugmentedSimplexCategory.inr' ⦋m + 1⦌ ⦋n + 1⦌ ≫
          (LeanFormalizations.Quasicategories.joinLeftCofaceOrdinalIso m (n + 1)).hom) := by
    rw [Category.assoc, Category.assoc, hι₁, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.id_comp, hinr, Functor.map_comp]
    rfl
  have : sq.HasLift := hasLift_horn_of_isCartesianEdge p (D := m + n + 3) (by omega) i'
    (by simp [i', LeanFormalizations.Quasicategories.standardBoundaryHornJoinIndex_val]; omega)
    sq a _ ha (fun v ↦ by
      rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        LeanFormalizations.Quasicategories.joinLeftCofaceOrdinalIso_val,
        AugmentedSimplexCategory.inr'_eval]
      fin_cases v
      · change m + 1 + 1 + n + 1 = m + n + 3 + 0
        omega
      · change m + 1 + 1 + (n + 1) + 1 = m + n + 3 + 1
        omega)
    (by rw [Category.assoc, Category.assoc, hd₁]; exact h)
  refine ⟨e.hom ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← hι₁, Category.assoc, sq.fac_left, hd₁]
  · rw [← Category.assoc, ← hι₂, Category.assoc, sq.fac_left, hd₂]
  · rw [Category.assoc, sq.fac_right, Iso.hom_inv_id_assoc]

/-- A joined lifting problem for `∂Δᵐ ⊆ Δᵐ` and the last outer horn `Λⁿ⁺¹ₙ₊₁ ⊆ Δⁿ⁺¹` is a lifting
problem for the last outer horn of `Δᵐ ⋆ Δⁿ⁺¹ ≅ Δᵐ⁺ⁿ⁺²`, whose final edge is the final edge of
`Δⁿ⁺¹`. It has a solution when that edge goes to a `p`-Cartesian edge. -/
theorem hasLift_of_isCartesianEdge {m n : ℕ}
    (P : JoinLiftingProblem (∂Δ[m]).ι (Λ[n + 1, Fin.last (n + 1)]).ι p)
    (h : IsCartesianEdge p (MarkedSSet.finalEdge n ≫ simplicialJoinInr _ _ ≫ P.left)) :
    P.HasLift := by
  cases m with
  | zero => exact hasLift_of_isCartesianEdge_zero P h
  | succ m => exact hasLift_of_isCartesianEdge_succ P h

end JoinLiftingProblem


namespace MarkedSSet

/-! ### Remark 3.1.1.10 -/

/-- HTT Remark 3.1.1.10. Every marked anodyne map lifts against `(Y, E) ⟶ S♯` if and only if
`Y ⟶ S` is a Cartesian fibration whose Cartesian edges are exactly those in `E`. This is
Proposition 3.1.1.6 over a base in which every edge is marked. -/
theorem rlp_markedAnodyne_toSharp_iff (Y : MarkedSSet.{u}) {S : SSet.{u}} (p : Y.obj ⟶ S) :
    markedAnodyne.rlp ((sharpHomEquiv Y S).symm p) ↔
      IsCartesianFibration p ∧ ∀ e, e ∈ Y.marked ↔ IsCartesianEdge p e := by
  rw [rlp_markedAnodyne_iff]
  constructor
  · intro h
    have hm (e : (Δ[1] : SSet.{u}) ⟶ Y.obj) : e ∈ Y.marked ↔ IsCartesianEdge p e :=
      (h.mem_marked_iff e).trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
    refine ⟨⟨h.innerFibration, fun e y hy ↦ ?_⟩, hm⟩
    obtain ⟨e', he', h₀, h₁⟩ := h.exists_marked_lift y e trivial hy.symm
    exact ⟨e', h₀, h₁, (hm e').1 he'⟩
  · rintro ⟨hp, hm⟩
    exact
      { innerFibration := hp.innerFibration
        mem_marked_iff := fun e ↦ (hm e).trans ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
        exists_marked_lift := fun y e _ he ↦ by
          obtain ⟨e', h₀, h₁, hc⟩ := hp.2 e y he.symm
          exact ⟨e', (hm e').2 hc, h₀, h₁⟩ }

/-- HTT Remark 3.1.1.10, in the notation of Definition 3.1.1.8: every marked anodyne map lifts
against `(Y, E) ⟶ S♯` if and only if `Y ⟶ S` is a Cartesian fibration with `(Y, E)` equal to
`Y♮`. -/
theorem rlp_markedAnodyne_toSharp_iff_eq_natural (Y : MarkedSSet.{u}) {S : SSet.{u}}
    (p : Y.obj ⟶ S) :
    markedAnodyne.rlp ((sharpHomEquiv Y S).symm p) ↔
      ∃ hp : IsCartesianFibration p, Y = natural p hp := by
  rw [rlp_markedAnodyne_toSharp_iff]
  obtain ⟨obj, marked, cm⟩ := Y
  simp only [natural, MarkedSSet.mk.injEq, heq_eq_eq, true_and]
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨hp, Set.ext hm⟩
  · rintro ⟨hp, hm⟩
    exact ⟨hp, fun e ↦ Set.ext_iff.1 hm e⟩

/-! ### Proposition 3.1.1.11 -/

/-- A map of marked simplicial sets lifts against `N.comap i ⟶ N` when its underlying map lifts
against `i`: the marking of `N.comap i` is pulled back from `N`. -/
theorem hasLiftingProperty_comapHom {A B N : MarkedSSet.{u}} {E : SSet.{u}} (f : A ⟶ B)
    (i : E ⟶ N.obj) (h : HasLiftingProperty f.hom i) : HasLiftingProperty f (comapHom N i) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq t.hom f.hom i b.hom := ⟨congrArg Hom.hom sq.w⟩
  refine ⟨⟨⟨⟨sq'.lift, fun {e} he ↦ ?_⟩, hom_ext sq'.fac_left, hom_ext sq'.fac_right⟩⟩⟩
  change (e ≫ sq'.lift) ≫ i ∈ N.marked
  rw [Category.assoc, sq'.fac_right]
  exact b.map_mem he

/-- The maps against which marked anodyne maps are tested in the proof of HTT
Proposition 3.1.1.11. The data are an inner fibration `p : X ⟶ S`, a simplex `σ : Δᵐ ⟶ X`, and a
marked simplicial set `N` with a map `g` to `X_{∂σ/} ×_{S_{∂(pσ)/}} S_{pσ/}` that carries marked
edges to edges whose image in `X` is `p`-Cartesian. The test map is the base change along `g` of the
relative undercategory comparison `X_{σ/} ⟶ X_{∂σ/} ×_{S_{∂(pσ)/}} S_{pσ/}`, with the marking of
`N` pulled back to its source. -/
inductive cartesianUndercategoryMaps : MorphismProperty MarkedSSet.{u} where
  | mk (X S : SSet.{u}) (p : X ⟶ S) [InnerFibration p] (m : ℕ) (σ : Δ[m] ⟶ X)
      (N : MarkedSSet.{u}) (g : N.obj ⟶ relativeSimplicialUndercategory (∂Δ[m]).ι σ p)
      (hg : ∀ e ∈ N.marked, IsCartesianEdge p
        (e ≫ g ≫ pullback.fst _ _ ≫ simplicialUndercategoryProjection ((∂Δ[m]).ι ≫ σ))) :
      cartesianUndercategoryMaps
        (comapHom N (pullback.snd (simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p) g))

/-- Generator (2) of Definition 3.1.1.1 lifts against the test maps of Proposition 3.1.1.11: the
lifting problem is a last outer horn whose final edge is `p`-Cartesian. -/
private theorem hasLiftingProperty_lastHornInclusion_comapHom {X S : SSet.{u}} (p : X ⟶ S)
    (m n : ℕ) (σ : Δ[m] ⟶ X) (N : MarkedSSet.{u})
    (g : N.obj ⟶ relativeSimplicialUndercategory (∂Δ[m]).ι σ p)
    (hg : ∀ e ∈ N.marked, IsCartesianEdge p
      (e ≫ g ≫ pullback.fst _ _ ≫ simplicialUndercategoryProjection ((∂Δ[m]).ι ≫ σ))) :
    HasLiftingProperty (lastHornInclusion n)
      (comapHom N (pullback.snd (simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p) g)) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hw : t.hom ≫ pullback.snd (simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p) g =
      Λ[n + 1, Fin.last (n + 1)].ι ≫ b.hom :=
    congrArg Hom.hom sq.w
  have sq₀ : CommSq (t.hom ≫ pullback.fst _ g) Λ[n + 1, Fin.last (n + 1)].ι
      (simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p) (b.hom ≫ g) :=
    ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hw]⟩
  have : sq₀.HasLift := JoinLiftingProblem.hasLift_of_ofUndercategory sq₀
    (JoinLiftingProblem.hasLift_of_isCartesianEdge _ (by
      rw [JoinLiftingProblem.inr_ofUndercategory_left]
      have := hg _ (b.map_mem (show finalEdge n ∈ (stdSimplexFinalEdgeMarked n).marked from
        Or.inl rfl))
      simpa only [Category.assoc] using this))
  let l : Δ[n + 1] ⟶ pullback (simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p) g :=
    pullback.lift sq₀.lift b.hom sq₀.fac_right
  refine ⟨⟨⟨⟨l, fun {e} he ↦ ?_⟩, hom_ext ?_, hom_ext (pullback.lift_snd _ _ _)⟩⟩⟩
  · change (e ≫ l) ≫ pullback.snd _ _ ∈ N.marked
    rw [Category.assoc, pullback.lift_snd]
    exact b.map_mem he
  · apply pullback.hom_ext
    · change (Λ[n + 1, Fin.last (n + 1)].ι ≫ l) ≫ pullback.fst _ _ = t.hom ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, sq₀.fac_left]
    · change (Λ[n + 1, Fin.last (n + 1)].ι ≫ l) ≫ pullback.snd _ _ = t.hom ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, hw]

private theorem llp_cartesianUndercategoryMaps_of {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (h : ∀ (X S : SSet.{u}) (p : X ⟶ S) [InnerFibration p] (m : ℕ) (σ : Δ[m] ⟶ X)
      (N : MarkedSSet.{u}) (g : N.obj ⟶ relativeSimplicialUndercategory (∂Δ[m]).ι σ p),
      (∀ e ∈ N.marked, IsCartesianEdge p
        (e ≫ g ≫ pullback.fst _ _ ≫ simplicialUndercategoryProjection ((∂Δ[m]).ι ≫ σ))) →
      HasLiftingProperty f
        (comapHom N (pullback.snd (simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p) g))) :
    cartesianUndercategoryMaps.llp f := by
  intro _ _ P hP
  cases hP with
  | mk X S p m σ _ g hg => exact h X S p m σ _ g hg

/-- Every generator of Definition 3.1.1.1 lifts against the test maps of Proposition 3.1.1.11.
For (1) the underlying relative undercategory comparison is a left fibration, and for (3) and (4)
the underlying map is an identity. -/
theorem markedAnodyneGenerators_le_llp_cartesianUndercategoryMaps :
    markedAnodyneGenerators.{u} ≤ cartesianUndercategoryMaps.llp := by
  intro _ _ f hf
  rcases hf with (((⟨n, i, h₀, hn⟩ | h) | h) | h)
  · refine llp_cartesianUndercategoryMaps_of _ fun X S p _ m σ N g _ ↦ ?_
    apply hasLiftingProperty_comapHom
    obtain _ | n := n
    · exact absurd h₀ (by
        have := i.isLt
        exact fun h ↦ absurd (show 0 < i.val from h) (by omega))
    have := isLeftFibration_simplicialUndercategoryRelativeComparison (∂Δ[m]).ι σ p n i hn
    exact (IsPullback.of_hasPullback _ g).hasLiftingProperty _
  · cases h with
    | mk n =>
      exact llp_cartesianUndercategoryMaps_of _ fun X S p _ m σ N g hg ↦
        hasLiftingProperty_lastHornInclusion_comapHom p m n σ N g hg
  · cases h
    refine llp_cartesianUndercategoryMaps_of _ fun X S p _ m σ N g _ ↦ ?_
    apply hasLiftingProperty_comapHom
    change HasLiftingProperty (𝟙 _) _
    infer_instance
  · cases h with
    | mk K =>
      refine llp_cartesianUndercategoryMaps_of _ fun X S p _ m σ N g _ ↦ ?_
      apply hasLiftingProperty_comapHom
      change HasLiftingProperty (𝟙 _) _
      infer_instance

/-- Marked anodyne maps lift against the test maps of Proposition 3.1.1.11, since these lifts
define a weakly saturated class. -/
theorem markedAnodyne_le_llp_cartesianUndercategoryMaps :
    markedAnodyne.{u} ≤ cartesianUndercategoryMaps.llp :=
  weakSaturation_le markedAnodyneGenerators_le_llp_cartesianUndercategoryMaps

/-- HTT Proposition 3.1.1.11. For an inner fibration `p : X ⟶ S`, a marked anodyne map
`f : A ⟶ B` and a map `q : B ⟶ X` sending marked edges to `p`-Cartesian edges, the comparison
`X/q ⟶ X/q₀ ×_{S/pq₀} S/pq` with `q₀ = f ≫ q` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne
    {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] (q : B.obj ⟶ X) (hq : ∀ e ∈ B.marked, IsCartesianEdge p (e ≫ q)) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison f.hom q p) := by
  rw [trivialKanFibrations_iff]
  intro m
  refine ⟨fun {x y} sq ↦ ?_⟩
  apply JoinLiftingProblem.hasLift_of_ofOvercategory sq
  let P := JoinLiftingProblem.ofOvercategory sq
  apply P.hasLift_of_underCommSq
  let c := simplicialUndercategoryRelativeComparison (∂Δ[m]).ι P.leftVertex p
  have hb : P.underBottom ≫ pullback.fst _ _ ≫
      simplicialUndercategoryProjection ((∂Δ[m]).ι ≫ P.leftVertex) = q := by
    rw [JoinLiftingProblem.underBottom_fst_projection]
    exact JoinLiftingProblem.inr_ofOvercategory_left sq
  have hl : HasLiftingProperty f (comapHom B (pullback.snd c P.underBottom)) :=
    markedAnodyne_le_llp_cartesianUndercategoryMaps f hf _
      (.mk X S p m P.leftVertex B P.underBottom (fun e he ↦ by rw [hb]; exact hq e he))
  let t' : A ⟶ B.comap (pullback.snd c P.underBottom) :=
    ⟨pullback.lift P.underTop f.hom P.underCommSq.w, fun {e} he ↦ by
      change (e ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ ∈ B.marked
      rw [Category.assoc, pullback.lift_snd]
      exact f.map_mem he⟩
  have sq' : CommSq t' f (comapHom B (pullback.snd c P.underBottom)) (𝟙 B) :=
    ⟨hom_ext (by
      change pullback.lift P.underTop f.hom P.underCommSq.w ≫ pullback.snd _ _ = f.hom ≫ 𝟙 _
      rw [pullback.lift_snd, Category.comp_id])⟩
  have hl₁ : f.hom ≫ sq'.lift.hom = t'.hom := congrArg Hom.hom sq'.fac_left
  have hl₂ : sq'.lift.hom ≫ pullback.snd c P.underBottom = 𝟙 _ := congrArg Hom.hom sq'.fac_right
  refine ⟨⟨{ l := sq'.lift.hom ≫ pullback.fst _ _, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, hl₁]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hl₂, Category.id_comp]

end MarkedSSet

end

end HigherToposTheory
