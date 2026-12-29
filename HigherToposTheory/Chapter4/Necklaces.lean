/-
The proof of `HigherToposTheory.NecklaceWedge.innerAnodyneExtensions_segmentFace_sup_succ`
(private; the case `b ≥ 1` of `HigherToposTheory.innerAnodyneExtensions_segmentFace_sup`) follows
the pattern of
`LeanFormalizations.Quasicategories.innerAnodyneExtensions_initialEdgeFaceComparison` in
LeanFormalizations/Quasicategories/StandardSimplexInitialEdgeFace.lean at
196e5d653bad65d020346d2adf1568ccaca0bd6b: a pushout square is transported along isomorphisms to
a square of joins of standard simplices, and the shared join-pushout lemma is applied to it.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.CategoricalIntervals
public import HigherToposTheory.Chapter4.NecklaceRightMapping
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.UndercategoryFibers
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Necklaces

This module constructs the necklaces of Hebestreit, Heuts and Ruit, *A short proof of the
straightening theorem* (arXiv:2111.00069), Definition 6.1, and proves the first step of their
Lemma 6.11: the inclusion of `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ]` into `Δ[n₀ + ⋯ + nₖ]` is inner anodyne, so
every necklace is a categorical interval. It is unit U1 of the HHR §6 route to HTT
Proposition 2.2.4.1 (hub issue #1893, tracker hub issue #1871) and is not a statement of HTT.

**This module is Book-local.** The tracker places necklaces in lean-formalizations, but the
interface they serve, `DoublyPointedSSet` and `ShapedOver` of
`HigherToposTheory.Chapter4.NecklaceRightMapping`, lives in the Book. The module depends only on
Mathlib, the shared library and that interface, so it is a candidate for moving to
lean-formalizations together with `DoublyPointedSSet`.

## Shapes and necklaces

A shape `NecklaceShape` is a list of bead dimensions `n₀, …, nₖ`, each at least `1`. The empty
list stands for the point `Δ[0]`, which HHR count as a necklace with a single bead of dimension
`0`; every other necklace of HHR has beads of positive dimension. So the necklaces of HHR
Definition 6.1 correspond exactly to the shapes. The type lies in `Type u`, so that
`necklaceShape` can serve as the family `real` of `ShapedOver`.

Dugger and Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814), §3, also allow beads
of dimension `0` anywhere in a necklace, and call a necklace *in preferred form* when it has a
single bead or only beads of positive dimension. The shapes correspond exactly to the necklaces
in preferred form, which are the necklaces of HHR. For an arbitrary list of natural numbers,
zeros included, `necklaceSubcomplex` is the Dugger–Spivak inclusion `T ⊆ Δ[T]` of the necklace
`T` into the simplex with the same ordered set of vertices.

The necklace `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ]` is built inside `Δ[N]`, `N = n₀ + ⋯ + nₖ`, as the subcomplex
`necklaceSubcomplex` (defined for any list of natural numbers). The face `segmentFace k m n` of
`Δ[n]` is spanned by the vertices `i` with `k ≤ i ≤ k + m`. When `k + m ≤ n` it is the segment
`[k, k + m]`: the range of Mathlib's order embedding `SimplexCategory.subinterval k m`,
`i ↦ i + k`, and isomorphic to `Δ[m]` (`segmentFaceIso`). The necklace of `n :: L` is the union
of the first bead `[0, n]` and the necklace of `L` translated to `[n, N]`. The necklace of the
empty list is all of `Δ[0]`. The inclusion into `Δ[N]` is then the inclusion of a subcomplex.

HHR define a necklace as an iterated wedge, where the wedge `X ∨ Y` glues the target of `X` to
the source of `Y`. `isPushout_necklaceSubcomplex_cons` shows that the subcomplex agrees with this
definition: the necklace of `n :: L` is the pushout of `Δ[n]` and the necklace of `L` along the
last vertex of `Δ[n]` and the first vertex of the necklace of `L`, with legs `necklaceHead` and
`necklaceTail`. The two beads meet in their common joint
(`segmentFace_inf_image_necklaceSubcomplex`).

`necklaceShape T` is the doubly pointed necklace, pointed by the vertices `0` and `N` of `Δ[N]`.
`necklaceInclusion T` is the inclusion into `stdSimplexEndpoints N`, the simplex `Δ[N]` pointed
by its first and last vertices.

## The inclusion is inner anodyne

* *Two beads* (`innerAnodyneExtensions_segmentFace_sup`). For `b = q + 1`, the union of the
  segments `[0, a]` and `[a, a + b]` of `Δ[a + b]` corresponds, under `Δ[a] ⋆ Δ[q] ≅ Δ[a + q + 1]`,
  to the union of `Δ[a] ⋆ ∅` and `Δ[0] ⋆ Δ[q]` along `Δ[0] ⋆ ∅`. The shared join-pushout lemma
  (HTT Lemma 2.1.2.3, `innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join`) applies to the
  right anodyne last vertex `Δ[0] ⟶ Δ[a]` (the Book's `isRightAnodyne_const_stdSimplex_last`)
  and the monomorphism `∅ ⟶ Δ[q]`. The square is a bicartesian square of subcomplexes, hence a
  pushout (Mathlib's `Subcomplex.BicartSq.isPushout`), transported to joins. For `b = 0` the
  union is all of `Δ[a]`.
* *Induction on the beads* (`innerAnodyneExtensions_necklaceSubcomplex_ι`). For `n :: L`, the
  necklace includes into the two-bead union of `[0, n]` and `[n, N]`. This inclusion is the
  cobase change of the inclusion of the translated necklace of `L` into `[n, N]`, which is
  isomorphic to the inclusion for `L`. The two-bead union then includes into `Δ[N]`.

The proof does not use that the beads have positive dimension. That condition only serves to
make the shapes correspond exactly to the necklaces of HHR.

## Consequences

`innerAnodyneExtensions_necklaceInclusion` restates the result for shapes, and
`isCategoricalInterval_necklaceShape` combines it with
`IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex` of
`HigherToposTheory.Chapter4.CategoricalIntervals`: every necklace is a categorical interval at
its first and last vertices. This is the hypothesis `hreal` of HHR Proposition 6.9 for the
family `necklaceShape`.

The Dugger–Spivak description of coherent mapping spaces by necklaces and the contractibility of
the categories of necklaces (units U2 and U4) are not part of this module.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet LeanFormalizations
open SimplexCategory (subinterval)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Segments of standard simplices

Mathlib's `SimplexCategory.subinterval k m : ⦋m⦌ ⟶ ⦋n⦌`, `i ↦ i + k`, is the order embedding
onto the segment `[k, k + m]`. -/

@[simp]
theorem subinterval_apply (k m n : ℕ) (h : k + m ≤ n) (i : Fin (m + 1)) :
    ((subinterval k m h).toOrderHom i : ℕ) = k + i :=
  Nat.add_comm _ _

theorem stdSimplex_map_subinterval_app_apply (k m n : ℕ) (h : k + m ≤ n) {d : ℕ}
    (y : (Δ[m] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((stdSimplex.map (subinterval k m h)).app _ y i : ℕ) = k + y i :=
  Nat.add_comm _ _

theorem subinterval_comp (j k m M N : ℕ) (h₁ : k + m ≤ M) (h₂ : j + M ≤ N) :
    subinterval k m h₁ ≫ subinterval j M h₂ = subinterval (n := N) (j + k) m (by omega) := by
  ext i
  simp [Nat.add_assoc]

instance mono_stdSimplex_map_subinterval (k m n : ℕ) (h : k + m ≤ n) :
    Mono (stdSimplex.{u}.map (subinterval k m h)) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ d
  rw [mono_iff_injective]
  intro y z hyz
  apply stdSimplex.ext
  intro i
  apply Fin.ext
  have := congrArg (fun w : (Δ[n] : SSet.{u}) _⦋d⦌ ↦ (w i : ℕ)) hyz
  simp only [stdSimplex_map_subinterval_app_apply] at this
  omega

/-- A vertex of `Δ[n]`, as the map `subinterval k 0` from `Δ[0]`. -/
theorem stdSimplex_map_subinterval_zero (k n : ℕ) (h : k + 0 ≤ n) :
    stdSimplex.{u}.map (subinterval k 0 h) =
      SSet.const (stdSimplex.obj₀Equiv.symm ⟨k, by omega⟩) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
  apply stdSimplex.obj₀Equiv.injective
  apply Fin.ext
  exact Nat.zero_add k

/-- The face of `Δ[n]` spanned by the vertices `i` with `k ≤ i ≤ k + m`. When `k + m ≤ n` it
is the segment `[k, k + m]`, isomorphic to `Δ[m]` (`segmentFaceIso`); otherwise it is the
segment `[k, n]`, or empty if `n < k`. -/
@[expose] def segmentFace (k m n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i ∧ (i : ℕ) ≤ k + m)

theorem mem_segmentFace_iff (k m n : ℕ) {d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    x ∈ (segmentFace k m n).obj _ ↔ ∀ i, k ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ k + m := by
  simp [segmentFace]

theorem obj₀Equiv_symm_mem_segmentFace_iff (k m n : ℕ) (i : Fin (n + 1)) :
    stdSimplex.obj₀Equiv.symm i ∈ (segmentFace.{u} k m n).obj (op ⦋0⦌) ↔
      k ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + m := by
  rw [segmentFace, stdSimplex.obj₀Equiv_symm_mem_face_iff]
  simp

/-- The segment `[0, n]` is all of `Δ[n]`. -/
theorem segmentFace_zero_self (n : ℕ) : segmentFace.{u} 0 n n = ⊤ := by
  rw [segmentFace, ← stdSimplex.face_univ]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_le, zero_add, iff_true]
  have := i.isLt
  omega

/-- Two consecutive segments meet in their common vertex. -/
theorem segmentFace_inf_segmentFace (a b n : ℕ) :
    segmentFace.{u} 0 a n ⊓ segmentFace a b n = segmentFace a 0 n := by
  rw [segmentFace, segmentFace, segmentFace, stdSimplex.face_inter_face]
  congr 1
  ext i
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The segment `[k, k + m]` is the range of `subinterval k m`. -/
theorem range_subinterval (k m n : ℕ) (h : k + m ≤ n) :
    Subcomplex.range (stdSimplex.{u}.map (subinterval k m h)) = segmentFace k m n := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  rw [mem_segmentFace_iff]
  simp only [Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [stdSimplex_map_subinterval_app_apply]
    have := (y i).isLt
    omega
  · intro hx
    refine ⟨stdSimplex.objMk ⟨fun i ↦ (⟨(x i : ℕ) - k, by have := hx i; omega⟩ : Fin (m + 1)),
      fun i j hij ↦ ?_⟩, ?_⟩
    · have h₁ := stdSimplex.monotone_apply x hij
      have h₂ := hx i
      have h₃ := hx j
      simp only [Fin.le_def] at h₁ ⊢
      omega
    · apply stdSimplex.ext
      intro i
      apply Fin.ext
      rw [stdSimplex_map_subinterval_app_apply]
      have := hx i
      change k + ((x i : ℕ) - k) = x i
      omega

/-- Translating a segment of `Δ[M]` by `j` gives a segment of `Δ[N]`. -/
theorem segmentFace_image (j k m M N : ℕ) (h₁ : k + m ≤ M) (h₂ : j + M ≤ N) :
    (segmentFace.{u} k m M).image (stdSimplex.map (subinterval j M h₂)) =
      segmentFace (j + k) m N := by
  rw [← range_subinterval k m M h₁, ← Subcomplex.range_comp, ← Functor.map_comp,
    subinterval_comp, range_subinterval]

/-- `Δ[m]` is isomorphic to the segment `[k, k + m]` of `Δ[n]`. -/
@[expose] def segmentFaceIso (k m n : ℕ) (h : k + m ≤ n) :
    (Δ[m] : SSet.{u}) ≅ (segmentFace k m n : SSet.{u}) :=
  asIso (Subcomplex.toRange (stdSimplex.map (subinterval k m h))) ≪≫
    Subcomplex.eqToIso (range_subinterval k m n h)

@[reassoc (attr := simp)]
theorem segmentFaceIso_hom_ι (k m n : ℕ) (h : k + m ≤ n) :
    (segmentFaceIso.{u} k m n h).hom ≫ (segmentFace k m n).ι =
      stdSimplex.map (subinterval k m h) :=
  rfl

/-! ### Necklaces as subcomplexes of simplices -/

/-- The necklace `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ]` of a list of bead dimensions, as a subcomplex of `Δ[N]`
with `N = n₀ + ⋯ + nₖ`. The first bead is the segment `[0, n₀]`, and the necklace of the
remaining beads is translated to `[n₀, N]`. The empty list gives all of `Δ[0]`. -/
@[expose] def necklaceSubcomplex (L : List ℕ) : (Δ[L.sum] : SSet.{u}).Subcomplex :=
  match L with
  | [] => ⊤
  | n :: L => segmentFace 0 n (n + L.sum) ⊔
      (necklaceSubcomplex L).image (stdSimplex.map (subinterval n L.sum le_rfl))

@[simp]
theorem necklaceSubcomplex_nil : necklaceSubcomplex.{u} [] = ⊤ :=
  rfl

theorem necklaceSubcomplex_cons (n : ℕ) (L : List ℕ) :
    necklaceSubcomplex.{u} (n :: L) = segmentFace 0 n (n + L.sum) ⊔
      (necklaceSubcomplex L).image (stdSimplex.map (subinterval n L.sum le_rfl)) :=
  rfl

/-- The necklace with one bead `Δ[n]` is all of `Δ[n]`. -/
theorem necklaceSubcomplex_singleton (n : ℕ) : necklaceSubcomplex.{u} [n] = ⊤ := by
  change segmentFace 0 n n ⊔ _ = ⊤
  exact top_le_iff.1 (le_sup_of_le_left (segmentFace_zero_self n).ge)

/-- The first vertex lies in the necklace. -/
theorem segmentFace_zero_le_necklaceSubcomplex (L : List ℕ) :
    segmentFace.{u} 0 0 L.sum ≤ necklaceSubcomplex L := by
  match L with
  | [] => exact le_top
  | n :: L =>
    change segmentFace 0 0 (n + L.sum) ≤ segmentFace 0 n (n + L.sum) ⊔ _
    refine le_sup_of_le_left ?_
    rw [segmentFace, segmentFace, stdSimplex.face_le_face_iff]
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- The last vertex lies in the necklace. -/
theorem segmentFace_last_le_necklaceSubcomplex (L : List ℕ) :
    segmentFace.{u} L.sum 0 L.sum ≤ necklaceSubcomplex L := by
  match L with
  | [] => exact le_top
  | n :: L =>
    change segmentFace (n + L.sum) 0 (n + L.sum) ≤ segmentFace 0 n (n + L.sum) ⊔ _
    refine le_sup_of_le_right ?_
    rw [← segmentFace_image n L.sum 0 L.sum (n + L.sum) (by omega) le_rfl]
    exact Subcomplex.image_monotone _ (segmentFace_last_le_necklaceSubcomplex L)

/-- The first vertex `0` of `Δ[N]` lies in every necklace. -/
theorem obj₀Equiv_symm_zero_mem_necklaceSubcomplex (L : List ℕ) :
    stdSimplex.obj₀Equiv.symm 0 ∈ (necklaceSubcomplex.{u} L).obj (op ⦋0⦌) :=
  segmentFace_zero_le_necklaceSubcomplex L _
    ((obj₀Equiv_symm_mem_segmentFace_iff _ _ _ _).2 (by simp))

/-- The last vertex `N` of `Δ[N]` lies in every necklace. -/
theorem obj₀Equiv_symm_last_mem_necklaceSubcomplex (L : List ℕ) :
    stdSimplex.obj₀Equiv.symm (Fin.last L.sum) ∈ (necklaceSubcomplex.{u} L).obj (op ⦋0⦌) :=
  segmentFace_last_le_necklaceSubcomplex L _
    ((obj₀Equiv_symm_mem_segmentFace_iff _ _ _ _).2 (by simp))

/-- The first vertex of a necklace. -/
@[expose] def necklaceSubcomplexSrc (L : List ℕ) : (necklaceSubcomplex.{u} L : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, obj₀Equiv_symm_zero_mem_necklaceSubcomplex L⟩

/-- The last vertex of a necklace. -/
@[expose] def necklaceSubcomplexTgt (L : List ℕ) : (necklaceSubcomplex.{u} L : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last _), obj₀Equiv_symm_last_mem_necklaceSubcomplex L⟩

/-- The first bead and the translated necklace of the remaining beads meet in the joint `n`. -/
theorem segmentFace_inf_image_necklaceSubcomplex (n : ℕ) (L : List ℕ) :
    segmentFace.{u} 0 n (n + L.sum) ⊓
        (necklaceSubcomplex L).image (stdSimplex.map (subinterval n L.sum le_rfl)) =
      segmentFace n 0 (n + L.sum) := by
  have h : segmentFace.{u} n 0 (n + L.sum) = (segmentFace 0 0 L.sum).image
      (stdSimplex.map (subinterval n L.sum le_rfl)) := by
    rw [segmentFace_image n 0 0 L.sum (n + L.sum) (by omega) le_rfl, Nat.add_zero]
  apply le_antisymm
  · rw [← segmentFace_inf_segmentFace n L.sum, ← range_subinterval n L.sum (n + L.sum) le_rfl]
    exact inf_le_inf_left _ (Subcomplex.image_le_range _ _)
  · refine le_inf ?_ ?_
    · rw [← segmentFace_inf_segmentFace n L.sum]
      exact inf_le_left
    · rw [h]
      exact Subcomplex.image_monotone _ (segmentFace_zero_le_necklaceSubcomplex L)

/-! ### Necklaces are wedges -/

/-- The first bead `Δ[n]` of the necklace of `n :: L`. -/
@[expose] def necklaceHead (n : ℕ) (L : List ℕ) :
    (Δ[n] : SSet.{u}) ⟶ (necklaceSubcomplex.{u} (n :: L) : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.map (subinterval (n := n + L.sum) 0 n (by omega))) (by
    change _ ≤ segmentFace 0 n (n + L.sum) ⊔ _
    rw [range_subinterval]
    exact le_sup_left)

/-- The necklace of the remaining beads `L` inside the necklace of `n :: L`. -/
@[expose] def necklaceTail (n : ℕ) (L : List ℕ) :
    (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ (necklaceSubcomplex.{u} (n :: L) : SSet.{u}) :=
  Subcomplex.lift
    ((necklaceSubcomplex L).ι ≫ stdSimplex.map (subinterval n L.sum le_rfl)) (by
      change _ ≤ segmentFace 0 n (n + L.sum) ⊔ _
      rw [Subcomplex.range_comp]
      exact le_sup_of_le_right (Subcomplex.image_monotone _ (Subfunctor.range_ι _).le))

@[reassoc (attr := simp)]
theorem necklaceHead_ι (n : ℕ) (L : List ℕ) :
    necklaceHead.{u} n L ≫ (necklaceSubcomplex (n :: L)).ι =
      stdSimplex.map (subinterval (n := n + L.sum) 0 n (by omega)) :=
  rfl

@[reassoc (attr := simp)]
theorem necklaceTail_ι (n : ℕ) (L : List ℕ) :
    necklaceTail.{u} n L ≫ (necklaceSubcomplex (n :: L)).ι =
      (necklaceSubcomplex L).ι ≫ stdSimplex.map (subinterval n L.sum le_rfl) :=
  rfl

/-- The first bead starts at the first vertex of the necklace. -/
theorem necklaceHead_app_obj₀Equiv_symm_zero (n : ℕ) (L : List ℕ) :
    (necklaceHead.{u} n L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      necklaceSubcomplexSrc (n :: L) := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- The necklace of the remaining beads ends at the last vertex of the necklace. -/
theorem necklaceTail_app_necklaceSubcomplexTgt (n : ℕ) (L : List ℕ) :
    (necklaceTail.{u} n L).app (op ⦋0⦌) (necklaceSubcomplexTgt L) =
      necklaceSubcomplexTgt (n :: L) := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  exact Fin.ext (Nat.add_comm _ _)

private theorem const_last_comp_subinterval (n N : ℕ) (h : n ≤ N) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫
        stdSimplex.map (subinterval (n := N) 0 n (by omega)) =
      stdSimplex.map (subinterval (n := N) n 0 (by omega)) := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) =
      stdSimplex.map (subinterval n 0 le_rfl) :=
    (stdSimplex_map_subinterval_zero n n le_rfl).symm
  rw [h, ← Functor.map_comp]
  congr 1

/-- The first vertex of a necklace is the vertex `0` of its simplex, as a map from the point. -/
@[reassoc]
theorem const_necklaceSubcomplexSrc_ι (L : List ℕ) :
    (SSet.const (necklaceSubcomplexSrc L) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (necklaceSubcomplex L).ι =
      stdSimplex.map (subinterval (n := L.sum) 0 0 (by omega)) := by
  rw [SSet.const_comp, stdSimplex_map_subinterval_zero]
  rfl

/-- The last vertex of a necklace is the last vertex of its simplex, as a map from the point. -/
@[reassoc]
theorem const_necklaceSubcomplexTgt_ι (L : List ℕ) :
    (SSet.const (necklaceSubcomplexTgt L) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (necklaceSubcomplex L).ι =
      stdSimplex.map (subinterval (n := L.sum) L.sum 0 (by omega)) := by
  rw [SSet.const_comp, stdSimplex_map_subinterval_zero]
  rfl

/-- **Necklaces are wedges** (HHR Definition 6.1). The necklace of `n :: L` is the pushout of
the first bead `Δ[n]` and the necklace of `L`, glued along the last vertex of `Δ[n]` and the
first vertex of the necklace of `L`. -/
theorem isPushout_necklaceSubcomplex_cons (n : ℕ) (L : List ℕ) :
    IsPushout (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n])
      (SSet.const (necklaceSubcomplexSrc L)) (necklaceHead n L) (necklaceTail n L) := by
  let sh := stdSimplex.{u}.map (subinterval n L.sum le_rfl)
  let B := segmentFace.{u} 0 n (n + L.sum)
  let P := (necklaceSubcomplex.{u} L).image sh
  have hBP : B ⊓ P = segmentFace n 0 (n + L.sum) := segmentFace_inf_image_necklaceSubcomplex n L
  have : Mono ((necklaceSubcomplex.{u} L).toImage sh) :=
    mono_of_mono_fac (Subcomplex.toImage_ι _ _)
  have : IsIso ((necklaceSubcomplex.{u} L).toImage sh) := isIso_of_mono_of_epi _
  have sq : Subcomplex.BicartSq (B ⊓ P) B P (B ⊔ P) := ⟨rfl, rfl⟩
  refine sq.isPushout.of_iso
    (Subcomplex.eqToIso hBP ≪≫ (segmentFaceIso n 0 (n + L.sum) (by omega)).symm)
    (segmentFaceIso 0 n (n + L.sum) (by omega)).symm
    (asIso ((necklaceSubcomplex.{u} L).toImage sh)).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono ((segmentFaceIso.{u} 0 n (n + L.sum) (by omega)).hom ≫ B.ι)).1
    simp only [Iso.symm_hom, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Subcomplex.homOfLE_ι]
    rw [show (segmentFaceIso.{u} 0 n (n + L.sum) (by omega)).hom ≫ B.ι =
        stdSimplex.map (subinterval (n := n + L.sum) 0 n (by omega)) from
          segmentFaceIso_hom_ι _ _ _ _,
      const_last_comp_subinterval n (n + L.sum) (by omega), ← segmentFaceIso_hom_ι,
      Iso.inv_hom_id_assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  · apply (cancel_mono ((necklaceSubcomplex.{u} L).ι ≫ sh)).1
    simp only [Iso.symm_hom, Iso.trans_hom, Category.assoc, asIso_inv]
    rw [const_necklaceSubcomplexSrc_ι_assoc, ← Functor.map_comp, ← Subcomplex.toImage_ι,
      IsIso.inv_hom_id_assoc, Subcomplex.homOfLE_ι, subinterval_comp]
    change _ = _ ≫ _ ≫ stdSimplex.map (subinterval (n := n + L.sum) n 0 (by omega))
    rw [← segmentFaceIso_hom_ι, Iso.inv_hom_id_assoc, Subcomplex.eqToIso_hom,
      Subcomplex.homOfLE_ι]
  · apply (cancel_mono (necklaceSubcomplex.{u} (n :: L)).ι).1
    rw [Category.assoc (f := (segmentFaceIso.{u} 0 n (n + L.sum) (by omega)).symm.hom),
      necklaceHead_ι, Iso.symm_hom, ← segmentFaceIso_hom_ι]
    exact (Iso.inv_hom_id_assoc _ _).symm
  · apply (cancel_mono (necklaceSubcomplex.{u} (n :: L)).ι).1
    rw [Category.assoc (f := (asIso ((necklaceSubcomplex.{u} L).toImage sh)).symm.hom),
      necklaceTail_ι, Iso.symm_hom, asIso_inv, ← Subcomplex.toImage_ι]
    exact (IsIso.inv_hom_id_assoc _ _).symm

/-! ### Two beads -/

namespace NecklaceWedge

open AugmentedSimplexCategory

local notation "𝒥" => Quasicategories.simplicialJoinBifunctor
local notation "jInl" => Quasicategories.simplicialJoinInl
local notation "stdIso" => Quasicategories.simplicialJoinStdIso
local notation "ρ" => Quasicategories.simplicialJoinRightUnitor

/-- The last vertex of `Δ[a]`. -/
private abbrev last (a : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[a] :=
  stdSimplex.map (subinterval a 0 le_rfl)

private theorem rightAnodyneExtensions_last (a : ℕ) :
    Quasicategories.rightAnodyneExtensions (last.{u} a) := by
  rw [last, stdSimplex_map_subinterval_zero]
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last a)

/-- The map `Δ[0] ⋆ ∅ ⟶ Δ[a + q + 1]` onto the joint `a`. -/
private abbrev joint (a q : ℕ) :
    Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ Δ[a + q + 1] :=
  (𝒥).map (last a ×ₘ initial.to (Δ[q] : SSet.{u})) ≫ (stdIso a q).hom

/-- The map `Δ[0] ⋆ Δ[q] ⟶ Δ[a + q + 1]` onto the second bead `[a, a + q + 1]`. -/
private abbrev second (a q : ℕ) :
    Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[q] ⟶ Δ[a + q + 1] :=
  (𝒥).map (last a ×ₘ 𝟙 Δ[q]) ≫ (stdIso a q).hom

/-- The map `Δ[a] ⋆ ∅ ⟶ Δ[a + q + 1]` onto the first bead `[0, a]`. -/
private abbrev first (a q : ℕ) :
    Quasicategories.simplicialJoin (Δ[a] : SSet.{u}) (⊥_ SSet.{u}) ⟶ Δ[a + q + 1] :=
  (𝒥).map (𝟙 Δ[a] ×ₘ initial.to (Δ[q] : SSet.{u})) ≫ (stdIso a q).hom

private theorem joint_eq (a q : ℕ) :
    joint.{u} a q =
      (ρ Δ[0]).hom ≫ stdSimplex.map (subinterval (n := a + q + 1) a 0 (by omega)) := by
  have : IsIso (jInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u})) :=
    Quasicategories.isIso_simplicialJoinInl_initial _
  apply (cancel_epi (jInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u}))).1
  rw [joint, ← Category.assoc, Quasicategories.simplicialJoinInl_naturality, Category.assoc,
    Quasicategories.simplicialJoinStdIso_inl, Quasicategories.simplicialJoinRightUnitor,
    Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc, ← Functor.map_comp]
  congr 1
  ext i
  simp [inl'_eval]

private theorem first_eq (a q : ℕ) :
    first.{u} a q =
      (ρ Δ[a]).hom ≫ stdSimplex.map (subinterval (n := a + q + 1) 0 a (by omega)) := by
  have : IsIso (jInl (Δ[a] : SSet.{u}) (⊥_ SSet.{u})) :=
    Quasicategories.isIso_simplicialJoinInl_initial _
  apply (cancel_epi (jInl (Δ[a] : SSet.{u}) (⊥_ SSet.{u}))).1
  rw [first, ← Category.assoc, Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
    Quasicategories.simplicialJoinStdIso_inl, Quasicategories.simplicialJoinRightUnitor,
    Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc]
  congr 1
  ext i
  simp [inl'_eval]

private theorem second_eq (a q : ℕ) :
    second.{u} a q =
      (stdIso 0 q).hom ≫
        stdSimplex.map (subinterval (n := a + q + 1) a (0 + q + 1) (by omega)) := by
  apply Quasicategories.simplicialJoinStd_hom_ext
  · rw [second, ← Category.assoc, Quasicategories.simplicialJoinInl_naturality, Category.assoc,
      Quasicategories.simplicialJoinStdIso_inl, ← Category.assoc,
      Quasicategories.simplicialJoinStdIso_inl, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext i
    simp [inl'_eval]
  · rw [second, ← Category.assoc, Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      Quasicategories.simplicialJoinStdIso_inr, ← Category.assoc,
      Quasicategories.simplicialJoinStdIso_inr, ← Functor.map_comp]
    congr 1
    ext i
    simp [inr'_eval]
    omega

private theorem range_joint (a q : ℕ) :
    Subcomplex.range (joint.{u} a q) = segmentFace a 0 (a + q + 1) := by
  rw [joint_eq, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top,
    range_subinterval]

private theorem range_first (a q : ℕ) :
    Subcomplex.range (first.{u} a q) = segmentFace 0 a (a + q + 1) := by
  rw [first_eq, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top,
    range_subinterval]

private theorem range_second (a q : ℕ) :
    Subcomplex.range (second.{u} a q) = segmentFace a (q + 1) (a + q + 1) := by
  rw [second_eq, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top,
    range_subinterval, Nat.zero_add]

private instance (a q : ℕ) : Mono (joint.{u} a q) := by
  rw [joint_eq]
  infer_instance

private instance (a q : ℕ) : Mono (first.{u} a q) := by
  rw [first_eq]
  infer_instance

private instance (a q : ℕ) : Mono (second.{u} a q) := by
  rw [second_eq]
  infer_instance

/-- The two beads `[0, a]` and `[a, a + q + 1]` of `Δ[a + q + 1]` and their common joint form a
bicartesian square of subcomplexes. -/
private theorem bicartSq (a q : ℕ) :
    Subcomplex.BicartSq (Subcomplex.range (joint.{u} a q)) (Subcomplex.range (second a q))
      (Subcomplex.range (first a q))
      (segmentFace 0 a (a + q + 1) ⊔ segmentFace a (q + 1) (a + q + 1)) := by
  rw [range_joint, range_second, range_first]
  exact ⟨sup_comm _ _, inf_comm _ _ |>.trans (segmentFace_inf_segmentFace _ _ _)⟩

/-- The two-bead case with a second bead of positive dimension `q + 1`: the union of the
segments `[0, a]` and `[a, a + q + 1]` includes into `Δ[a + q + 1]` by an inner anodyne map. -/
private theorem innerAnodyneExtensions_segmentFace_sup_succ (a q : ℕ) :
    innerAnodyneExtensions
      (segmentFace.{u} 0 a (a + q + 1) ⊔ segmentFace a (q + 1) (a + q + 1)).ι := by
  have sq := bicartSq.{u} a q
  let s := Subcomplex.toRange (second.{u} a q) ≫ Subcomplex.homOfLE sq.le₂₄
  let t := Subcomplex.toRange (first.{u} a q) ≫ Subcomplex.homOfLE sq.le₃₄
  have po : IsPushout ((𝒥).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ initial.to (Δ[q] : SSet.{u})))
      ((𝒥).map (last.{u} a ×ₘ 𝟙 (⊥_ SSet.{u}))) s t := by
    refine sq.isPushout.of_iso (asIso (Subcomplex.toRange (joint a q))).symm
      (asIso (Subcomplex.toRange (second a q))).symm (asIso (Subcomplex.toRange (first a q))).symm
      (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc,
        IsIso.comp_inv_eq]
      apply (cancel_mono (Subcomplex.range (second.{u} a q)).ι).1
      rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι, Category.assoc,
        Subcomplex.toRange_ι, second, joint, ← Functor.map_comp_assoc, prod_comp,
        Category.id_comp, Category.comp_id]
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc,
        IsIso.comp_inv_eq]
      apply (cancel_mono (Subcomplex.range (first.{u} a q)).ι).1
      rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι, Category.assoc,
        Subcomplex.toRange_ι, first, joint, ← Functor.map_comp_assoc, prod_comp,
        Category.id_comp, Category.comp_id]
    · simp [s]
    · simp [t]
  let Q := segmentFace.{u} 0 a (a + q + 1) ⊔ segmentFace a (q + 1) (a + q + 1)
  have hv := Quasicategories.innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join (last.{u} a)
    (rightAnodyneExtensions_last a) (initial.to (Δ[q] : SSet.{u})) po
    (v := Q.ι ≫ (stdIso a q).inv) (by simp [s, Q]) (by simp [t, Q])
  have h : Q.ι = (Q.ι ≫ (stdIso a q).inv) ≫ (stdIso a q).hom := by simp
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ hv (MorphismProperty.of_isIso _ _)

end NecklaceWedge

/-- **Two beads.** The wedge `Δ[a] ∨ Δ[b]`, the union of the segments `[0, a]` and `[a, a + b]`
of `Δ[a + b]`, includes into `Δ[a + b]` by an inner anodyne map. For `b = 0` it is all of
`Δ[a]`. -/
theorem innerAnodyneExtensions_segmentFace_sup (a b : ℕ) :
    innerAnodyneExtensions (segmentFace.{u} 0 a (a + b) ⊔ segmentFace a b (a + b)).ι := by
  cases b with
  | zero =>
    rw [show segmentFace.{u} 0 a (a + 0) = ⊤ from segmentFace_zero_self a, top_sup_eq]
    exact innerAnodyneExtensions.of_isIso _
  | succ q => exact NecklaceWedge.innerAnodyneExtensions_segmentFace_sup_succ a q

/-- **Necklaces are inner anodyne in their simplices** (the first step of HHR Lemma 6.11): the
inclusion of `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ]` into `Δ[n₀ + ⋯ + nₖ]` is inner anodyne. -/
theorem innerAnodyneExtensions_necklaceSubcomplex_ι (L : List ℕ) :
    innerAnodyneExtensions (necklaceSubcomplex.{u} L).ι := by
  induction L with
  | nil =>
    change innerAnodyneExtensions (⊤ : (Δ[0] : SSet.{u}).Subcomplex).ι
    exact innerAnodyneExtensions.of_isIso _
  | cons n L ih =>
    let sh := stdSimplex.{u}.map (subinterval n L.sum le_rfl)
    let B := segmentFace.{u} 0 n (n + L.sum)
    let P := (necklaceSubcomplex.{u} L).image sh
    let F := Subcomplex.range sh
    change innerAnodyneExtensions (B ⊔ P).ι
    have hF : F = segmentFace n L.sum (n + L.sum) := range_subinterval _ _ _ _
    have hPF : P ≤ F := Subcomplex.image_le_range _ _
    have hBF : B ⊓ F ≤ P := by
      change segmentFace.{u} 0 n (n + L.sum) ⊓ F ≤ P
      rw [hF, segmentFace_inf_segmentFace, ← segmentFace_inf_image_necklaceSubcomplex]
      exact inf_le_right
    have sq : Subcomplex.BicartSq P F (B ⊔ P) (B ⊔ F) :=
      { sup_eq := le_antisymm (sup_le le_sup_right (sup_le le_sup_left (hPF.trans le_sup_right)))
          (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
        inf_eq := by
          refine le_antisymm (fun U x hx ↦ ?_) (le_inf hPF le_sup_right)
          obtain ⟨hxF, hxBP⟩ := hx
          rcases hxBP with hxB | hxP
          · exact hBF U ⟨hxB, hxF⟩
          · exact hxP }
    have : Mono ((necklaceSubcomplex.{u} L).toImage sh) :=
      mono_of_mono_fac (Subcomplex.toImage_ι _ _)
    have : IsIso ((necklaceSubcomplex.{u} L).toImage sh) := isIso_of_mono_of_epi _
    -- The translated necklace of `L` includes into `[n, N]` as the necklace of `L` into `Δ[M]`.
    have h₁ : innerAnodyneExtensions (Subcomplex.homOfLE hPF) := by
      refine (MorphismProperty.arrow_mk_iso_iff innerAnodyneExtensions ?_).1 ih
      refine Arrow.isoMk (asIso ((necklaceSubcomplex.{u} L).toImage sh))
        (asIso (Subcomplex.toRange sh)) ?_
      apply (cancel_mono (Subcomplex.range sh).ι).1
      simp [P, F, Subcomplex.toImage_ι]
    -- Its cobase change is the inclusion of the necklace into the two-bead union.
    have h₂ := MorphismProperty.of_isPushout sq.isPushout.flip h₁
    have h₃ : innerAnodyneExtensions (B ⊔ F).ι := by
      rw [hF]
      exact innerAnodyneExtensions_segmentFace_sup n L.sum
    rw [← Subcomplex.homOfLE_ι sq.le₃₄]
    exact MorphismProperty.comp_mem _ _ _ h₂ h₃

/-! ### Necklace shapes and doubly pointed necklaces -/

/-- A necklace shape: a finite list of bead dimensions `n₀, …, nₖ`, each at least `1`. The
empty list stands for the necklace `Δ[0]`. The type lies in `Type u`, so that `necklaceShape`
can index the shaped objects `ShapedOver` of `HigherToposTheory.Chapter4.NecklaceRightMapping`. -/
@[ext]
structure NecklaceShape : Type u where
  /-- The bead dimensions `n₀, …, nₖ`. -/
  beads : List ℕ
  /-- Every bead has positive dimension. -/
  pos : ∀ n ∈ beads, 0 < n

namespace NecklaceShape

/-- The dimension `n₀ + ⋯ + nₖ` of the simplex that contains the necklace. -/
abbrev dim (T : NecklaceShape.{u}) : ℕ :=
  T.beads.sum

/-- The empty necklace, the point `Δ[0]`. -/
@[expose] def nil : NecklaceShape.{u} :=
  ⟨[], by simp⟩

/-- The necklace `Δ[n] ∨ T`, obtained by prepending a bead of dimension `n ≥ 1`. -/
@[expose] def cons (n : ℕ) (hn : 0 < n) (T : NecklaceShape.{u}) : NecklaceShape.{u} :=
  ⟨n :: T.beads, by simpa [hn] using T.pos⟩

/-- The necklace with a single bead `Δ[n]`, `n ≥ 1`. -/
@[expose] def bead (n : ℕ) (hn : 0 < n) : NecklaceShape.{u} :=
  cons n hn nil

@[simp]
theorem beads_nil : nil.{u}.beads = [] :=
  rfl

@[simp]
theorem beads_cons (n : ℕ) (hn : 0 < n) (T : NecklaceShape.{u}) :
    (cons n hn T).beads = n :: T.beads :=
  rfl

@[simp]
theorem beads_bead (n : ℕ) (hn : 0 < n) : (bead.{u} n hn).beads = [n] :=
  rfl

theorem dim_cons (n : ℕ) (hn : 0 < n) (T : NecklaceShape.{u}) : (cons n hn T).dim = n + T.dim :=
  rfl

end NecklaceShape

/-- The necklace `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ]` of a shape, as a simplicial set: the subcomplex
`necklaceSubcomplex` of `Δ[n₀ + ⋯ + nₖ]`. -/
abbrev necklace (T : NecklaceShape.{u}) : SSet.{u} :=
  (necklaceSubcomplex.{u} T.beads : SSet.{u})

/-- The standard simplex `Δ[N]`, doubly pointed by its first and last vertices. -/
@[expose] def stdSimplexEndpoints (N : ℕ) : DoublyPointedSSet.{u} :=
  ⟨Δ[N], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm (Fin.last N)⟩

/-- **Necklaces as doubly pointed simplicial sets** (HHR Definition 6.1): the necklace of a
shape, pointed by its first vertex `0` and its last vertex `n₀ + ⋯ + nₖ`. This is the family
of shapes for `ShapedOver`. -/
-- Implicit-reducible: the maps of doubly pointed necklaces have the objects
-- `(necklaceShape T).toSSet`, which `simp` must match with `necklace T` at implicit transparency,
-- since `necklaceShape_toSSet` is not a simp lemma.
@[expose, implicit_reducible]
def necklaceShape (T : NecklaceShape.{u}) : DoublyPointedSSet.{u} where
  toSSet := necklace T
  src := necklaceSubcomplexSrc T.beads
  tgt := necklaceSubcomplexTgt T.beads

theorem necklaceShape_toSSet (T : NecklaceShape.{u}) : (necklaceShape T).toSSet = necklace T :=
  rfl

theorem necklaceShape_src (T : NecklaceShape.{u}) :
    (necklaceShape T).src = necklaceSubcomplexSrc T.beads :=
  rfl

theorem necklaceShape_tgt (T : NecklaceShape.{u}) :
    (necklaceShape T).tgt = necklaceSubcomplexTgt T.beads :=
  rfl

/-- The inclusion of a necklace into its simplex, as a map of doubly pointed simplicial sets: it
sends the first and last vertices of the necklace to those of the simplex. -/
@[expose] def necklaceInclusion (T : NecklaceShape.{u}) :
    necklaceShape T ⟶ stdSimplexEndpoints T.dim :=
  DoublyPointedSSet.homMk (necklaceSubcomplex T.beads).ι rfl rfl

@[simp]
theorem necklaceInclusion_hom (T : NecklaceShape.{u}) :
    (necklaceInclusion T).hom = (necklaceSubcomplex T.beads).ι :=
  rfl

/-- The source of a necklace is the vertex `0` of its simplex. -/
theorem ι_app_necklaceShape_src (T : NecklaceShape.{u}) :
    (necklaceSubcomplex T.beads).ι.app (op ⦋0⦌) (necklaceShape T).src =
      stdSimplex.obj₀Equiv.symm 0 :=
  rfl

/-- The target of a necklace is the last vertex `n₀ + ⋯ + nₖ` of its simplex. -/
theorem ι_app_necklaceShape_tgt (T : NecklaceShape.{u}) :
    (necklaceSubcomplex T.beads).ι.app (op ⦋0⦌) (necklaceShape T).tgt =
      stdSimplex.obj₀Equiv.symm (Fin.last T.dim) :=
  rfl

/-- **The necklace inclusion is inner anodyne** (the first step of HHR Lemma 6.11). -/
theorem innerAnodyneExtensions_necklaceInclusion (T : NecklaceShape.{u}) :
    innerAnodyneExtensions (necklaceInclusion T).hom :=
  innerAnodyneExtensions_necklaceSubcomplex_ι T.beads

/-- **Necklaces are categorical intervals** (HHR Lemma 6.11 for necklaces) at their first and
last vertices. This is the hypothesis `hreal` of HHR Proposition 6.9 for the family
`necklaceShape`. -/
theorem isCategoricalInterval_necklaceShape (T : NecklaceShape.{u}) :
    IsCategoricalInterval (necklaceShape T).toSSet (necklaceShape T).src (necklaceShape T).tgt :=
  IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex
    (f := (necklaceSubcomplex T.beads).ι) (innerAnodyneExtensions_necklaceSubcomplex_ι T.beads)
    (Fin.zero_le _) rfl rfl

end

end HigherToposTheory
