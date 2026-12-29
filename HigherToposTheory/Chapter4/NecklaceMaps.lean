module

public import HigherToposTheory.Chapter4.Necklaces

/-!
# Maps between necklaces

This module classifies the doubly pointed maps between necklaces by their maps on vertices. It
is unit E1 of the Dugger–Spivak route to HTT Proposition 2.2.4.1 (hub issue #1904, tracker hub
issue #1871), the first step towards the cube model of the coherent mapping spaces of necklaces,
and is not a statement of HTT. Like `HigherToposTheory.Chapter4.Necklaces` it is Book-local and
depends only on Mathlib, the shared library and that module.

## Joints and beads

Let `L = [n₀, …, nₖ]` be a list of bead dimensions and `N = n₀ + ⋯ + nₖ`. The necklace of `L`
(`necklaceSubcomplex L ⊆ Δ[N]`) has as vertices all the vertices of `Δ[N]` (`necklaceVertex`).
Its *joints* (`IsNecklaceJoint L`, a decidable predicate) are the partial sums
`0, n₀, n₀ + n₁, …, N`: the first and last vertices, and the vertices where consecutive beads are
glued. Consecutive joints bound the beads. The vertices `i ≤ j` lie in a common bead exactly when
no joint lies strictly between them (`InNecklaceBead L i j`).

A simplex of `Δ[N]` lies in the necklace if and only if its first and last vertices lie in a
common bead (`mem_necklaceSubcomplex_iff`): every simplex of a necklace lies in a single bead.

## Maps on vertices

A map `g` from the necklace of `L` to a simplex `Δ[N']` determines a map on vertices
`necklaceVertexHom g : Fin (N + 1) →o Fin (N' + 1)`. It is monotone because every edge `[i, i + 1]`
of `Δ[N]` lies in the necklace. The map `g` is the restriction to the necklace of the map of
simplices given by its map on vertices (`ι_comp_stdSimplex_map_necklaceVertexHom`), so it is
determined by it (`necklaceVertexHom_injective`). This is the case of necklaces in Dugger and
Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814), Lemma 3.5(4): maps between
ordered simplicial sets are determined by their maps on vertices.

## The classification

A *vertex map* `NecklaceVertexMap T T'` between necklace shapes is a monotone map
`φ : Fin (T.dim + 1) → Fin (T'.dim + 1)` that sends the first vertex to the first vertex, the last
vertex to the last vertex, and every pair of vertices in a common bead of `T` to a pair of
vertices in a common bead of `T'`. Since `φ` is monotone, the last condition says that `φ` sends
each bead of `T` into a single bead of `T'`.

`necklaceShapeHomEquiv T T'` identifies the doubly pointed maps `necklaceShape T ⟶ necklaceShape T'`
with the vertex maps. The vertex map of `f` is `NecklaceVertexMap.ofHom f`. Conversely, a vertex
map `φ` gives the restriction `NecklaceVertexMap.toHom φ` of `stdSimplex.map φ` to the
necklaces. The identification is compatible with identities and composition
(`NecklaceVertexMap.ofHom_id`, `NecklaceVertexMap.ofHom_comp`), so the vertex maps form a
faithful functor `necklaceVertexFunctor` from the necklaces to the simplex category. It sends a
necklace `T` to the simplex `Δ[T]` with the same vertices, as in Dugger–Spivak §3.
The inclusions of necklaces into their simplices are natural with respect to it
(`necklaceInclusion_hom_naturality`): they form a natural transformation
`necklaceInclusionNatTrans` from the underlying simplicial sets of the necklaces
(`necklaceFunctor`). Their maps on vertices are identities
(`necklaceVertexHom_necklaceInclusion`). If `T` has positive dimension, the inclusion factors
through the necklace with the single bead `Δ[T.dim]` by the doubly pointed map
`necklaceToBead T`, whose map on vertices is the identity. Every monotone map of vertices that
preserves the first and last vertices is a vertex map into a necklace with a single bead
(`NecklaceVertexMap.toBead`), so the doubly pointed maps into a single bead are these monotone
maps (`necklaceShapeHomBeadEquiv`).

## Joints are hit

Every joint of `T'` is the image of a joint of `T` under a vertex map
(`NecklaceVertexMap.exists_isNecklaceJoint_apply_eq`). Let `p'` be a joint of `T'` other than
the last vertex. Some edge `[i, i + 1]` of `T` crosses it: `φ i ≤ p' < φ (i + 1)`. That edge lies
in a bead `[a, b]` of `T`, whose image lies in a bead of `T'`. Since `φ a ≤ p' < φ b` and no joint
lies strictly inside a bead, `p' = φ a`. So the condition that every joint of `T'` be hit follows
from the other conditions and is not part of the definition of a vertex map. The argument does
not use that the beads have positive dimension.

Dugger and Spivak do not state this fact as a separate lemma. It is implicit in the naturality
of their Proposition 3.7 and in their Corollary 4.4: a map of necklaces `f : T → U` takes a flag
of vertex sets of `T` that contain the joints of `T` to its image flag, and this image is a flag
of `U` only because the image of the joints of `T` contains the joints of `U`. The same holds for
the flag-preserving maps in Hebestreit, Heuts and Ruit, *A short proof of the straightening
theorem* (arXiv:2111.00069), Proposition 6.2. The closest explicit statements are the
observations on surjections of necklaces in the proof of Dugger–Spivak Proposition 4.7.

As a consequence, there is no doubly pointed map from `Δ[2]` to `Δ[1] ∨ Δ[1]`: the joint `1` of
`Δ[1] ∨ Δ[1]` would have to be hit by one of the joints `0` and `2` of `Δ[2]`.

Maps whose vertex map is injective are monomorphisms
(`NecklaceVertexMap.mono_hom_of_injective_ofHom`), as in Dugger–Spivak Lemma 3.5(5).
-/

public section

open CategoryTheory Limits Opposite SSet
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Joints and beads -/

/-- The joints of the necklace of a list `L = [n₀, …, nₖ]` of bead dimensions, as vertices of
`Δ[n₀ + ⋯ + nₖ]`: the partial sums `0, n₀, n₀ + n₁, …, n₀ + ⋯ + nₖ`. They are the first and
last vertices together with the vertices where consecutive beads are glued. -/
@[expose] def IsNecklaceJoint (L : List ℕ) (p : ℕ) : Prop :=
  match L with
  | [] => p = 0
  | n :: L => p = 0 ∨ (n ≤ p ∧ IsNecklaceJoint L (p - n))

@[simp]
theorem isNecklaceJoint_nil (p : ℕ) : IsNecklaceJoint [] p ↔ p = 0 :=
  Iff.rfl

theorem isNecklaceJoint_cons (n : ℕ) (L : List ℕ) (p : ℕ) :
    IsNecklaceJoint (n :: L) p ↔ p = 0 ∨ (n ≤ p ∧ IsNecklaceJoint L (p - n)) :=
  Iff.rfl

/-- Whether a vertex is a joint is decidable, by recursion on the list of bead dimensions. -/
instance decidablePredIsNecklaceJoint (L : List ℕ) : DecidablePred (IsNecklaceJoint L) := fun p ↦
  match L with
  | [] => decidable_of_iff (p = 0) (isNecklaceJoint_nil p).symm
  | n :: L =>
    haveI := decidablePredIsNecklaceJoint L
    decidable_of_iff (p = 0 ∨ (n ≤ p ∧ IsNecklaceJoint L (p - n))) (isNecklaceJoint_cons n L p).symm

/-- The first vertex is a joint. -/
theorem isNecklaceJoint_zero (L : List ℕ) : IsNecklaceJoint L 0 := by
  cases L with
  | nil => rfl
  | cons n L => exact Or.inl rfl

/-- The last vertex is a joint. -/
theorem isNecklaceJoint_sum (L : List ℕ) : IsNecklaceJoint L L.sum := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    refine Or.inr ⟨by simp, ?_⟩
    rwa [List.sum_cons, Nat.add_sub_cancel_left]

/-- Translating a joint of `L` by `n` gives a joint of `n :: L`. -/
theorem isNecklaceJoint_cons_add (n : ℕ) {L : List ℕ} {p : ℕ} (h : IsNecklaceJoint L p) :
    IsNecklaceJoint (n :: L) (n + p) :=
  Or.inr ⟨Nat.le_add_right n p, by rwa [Nat.add_sub_cancel_left]⟩

theorem IsNecklaceJoint.le_sum {L : List ℕ} {p : ℕ} (h : IsNecklaceJoint L p) : p ≤ L.sum := by
  induction L generalizing p with
  | nil => exact (show p = 0 from h).le
  | cons n L ih =>
    rcases h with rfl | ⟨hn, h⟩
    · exact Nat.zero_le _
    · have := ih h
      rw [List.sum_cons]
      omega

/-- The vertices from `i` to `j` lie in a common bead of the necklace of `L`: no joint lies
strictly between `i` and `j`. For `i ≤ j ≤ n₀ + ⋯ + nₖ` this says that the segment `[i, j]` lies in
one of the beads, the segments between consecutive joints. For `i > j` it holds vacuously, which
is why `NecklaceVertexMap.map_bead` assumes `i ≤ j`. -/
@[expose] def InNecklaceBead (L : List ℕ) (i j : ℕ) : Prop :=
  ∀ p, IsNecklaceJoint L p → ¬ (i < p ∧ p < j)

theorem inNecklaceBead_self (L : List ℕ) (i : ℕ) : InNecklaceBead L i i := by
  intro _ _ h
  omega

/-- Every edge `[i, i + 1]` lies in a bead. -/
theorem inNecklaceBead_succ (L : List ℕ) (i : ℕ) : InNecklaceBead L i (i + 1) := by
  intro _ _ h
  omega

theorem InNecklaceBead.mono {L : List ℕ} {i j i' j' : ℕ} (h : InNecklaceBead L i j)
    (hi : i ≤ i') (hj : j' ≤ j) : InNecklaceBead L i' j' := by
  intro p hp h'
  exact h p hp ⟨by omega, by omega⟩

/-- A joint in a bead is one of its two ends. -/
theorem InNecklaceBead.eq_or_eq_of_isNecklaceJoint {L : List ℕ} {i j p : ℕ}
    (h : InNecklaceBead L i j) (hp : IsNecklaceJoint L p) (hi : i ≤ p) (hj : p ≤ j) :
    p = i ∨ p = j := by
  have := h p hp
  omega

@[simp]
theorem inNecklaceBead_nil (i j : ℕ) : InNecklaceBead [] i j := by
  rintro p rfl h
  omega

/-- The beads of `n :: L` are the segment `[0, n]` and the beads of `L` translated by `n`. -/
theorem inNecklaceBead_cons_iff (n : ℕ) (L : List ℕ) (i j : ℕ) :
    InNecklaceBead (n :: L) i j ↔ j ≤ n ∨ (n ≤ i ∧ InNecklaceBead L (i - n) (j - n)) := by
  constructor
  · intro h
    by_cases hj : j ≤ n
    · exact Or.inl hj
    · have hn : n ≤ i := by
        have := h n (by simpa using isNecklaceJoint_cons_add n (isNecklaceJoint_zero L))
        omega
      refine Or.inr ⟨hn, fun q hq h' ↦ h (n + q) (isNecklaceJoint_cons_add n hq) ?_⟩
      omega
  · rintro (hj | ⟨hn, h⟩) p hp h'
    · rcases hp with rfl | ⟨hp, -⟩ <;> omega
    · rcases hp with rfl | ⟨hp, hq⟩
      · omega
      · exact h (p - n) hq (by omega)

/-- In a necklace with a single bead `Δ[n]`, all vertices lie in that bead. -/
theorem inNecklaceBead_singleton (n i j : ℕ) (hj : j ≤ n) : InNecklaceBead [n] i j :=
  (inNecklaceBead_cons_iff n [] i j).2 (Or.inl hj)

/-- Every edge `[i, i + 1]` of `Δ[n₀ + ⋯ + nₖ]` lies in a bead `[a, b]` bounded by two joints. -/
theorem exists_isNecklaceJoint_inNecklaceBead (L : List ℕ) {i : ℕ} (hi : i < L.sum) :
    ∃ a b, IsNecklaceJoint L a ∧ IsNecklaceJoint L b ∧ a ≤ i ∧ i < b ∧ InNecklaceBead L a b := by
  induction L generalizing i with
  | nil => simp at hi
  | cons n L ih =>
    rw [List.sum_cons] at hi
    by_cases h : i < n
    · refine ⟨0, n, isNecklaceJoint_zero _, ?_, Nat.zero_le _, h,
        (inNecklaceBead_cons_iff n L 0 n).2 (Or.inl le_rfl)⟩
      simpa using isNecklaceJoint_cons_add n (isNecklaceJoint_zero L)
    · obtain ⟨a, b, ha, hb, hai, hib, hab⟩ := ih (i := i - n) (by omega)
      refine ⟨n + a, n + b, isNecklaceJoint_cons_add n ha, isNecklaceJoint_cons_add n hb,
        by omega, by omega, (inNecklaceBead_cons_iff n L _ _).2 (Or.inr ⟨by omega, ?_⟩)⟩
      simpa using hab

/-! ### Simplices of necklaces -/

/-- The inductive step of `mem_necklaceSubcomplex_iff`: a simplex lies in the necklace of
`n :: L` if and only if it lies in the first bead `[0, n]` or is the translate of a simplex of
the necklace of `L`. -/
private theorem mem_necklaceSubcomplex_cons_iff (n : ℕ) (L : List ℕ) {d : ℕ}
    (ih : ∀ y : (Δ[L.sum] : SSet.{u}) _⦋d⦌,
      y ∈ (necklaceSubcomplex.{u} L).obj (op ⦋d⦌) ↔ InNecklaceBead L (y 0) (y (Fin.last d)))
    (x : (Δ[n + L.sum] : SSet.{u}) _⦋d⦌) :
    x ∈ (necklaceSubcomplex.{u} (n :: L)).obj (op ⦋d⦌) ↔
      InNecklaceBead (n :: L) (x 0) (x (Fin.last d)) := by
  rw [inNecklaceBead_cons_iff]
  have hmono := stdSimplex.monotone_apply x
  change x ∈ (segmentFace 0 n (n + L.sum)).obj _ ∨
    x ∈ ((necklaceSubcomplex L).image (stdSimplex.map (subinterval n L.sum le_rfl))).obj _ ↔ _
  apply or_congr
  · rw [mem_segmentFace_iff]
    refine ⟨fun h ↦ by simpa using (h (Fin.last d)).2, fun h k ↦ ⟨Nat.zero_le _, ?_⟩⟩
    have : x k ≤ x (Fin.last d) := hmono (Fin.le_last k)
    rw [Fin.le_def] at this
    omega
  · rw [Subcomplex.image_obj]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [ih] at hy
      simp only [stdSimplex_map_subinterval_app_apply]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      simpa using hy
    · rintro ⟨h0, h⟩
      have hx : x ∈ (Subcomplex.range (stdSimplex.map (subinterval n L.sum le_rfl))).obj _ := by
        rw [range_subinterval, mem_segmentFace_iff]
        intro k
        have h₁ : x 0 ≤ x k := hmono (Fin.zero_le k)
        have h₂ := (x k).isLt
        rw [Fin.le_def] at h₁
        omega
      obtain ⟨y, rfl⟩ := hx
      refine ⟨y, ?_, rfl⟩
      rw [ih]
      simpa [stdSimplex_map_subinterval_app_apply] using h

/-- **Simplices of necklaces lie in single beads.** A simplex of `Δ[n₀ + ⋯ + nₖ]` lies in the
necklace if and only if its first and last vertices lie in a common bead. -/
theorem mem_necklaceSubcomplex_iff (L : List ℕ) {d : ℕ} (x : (Δ[L.sum] : SSet.{u}) _⦋d⦌) :
    x ∈ (necklaceSubcomplex.{u} L).obj (op ⦋d⦌) ↔ InNecklaceBead L (x 0) (x (Fin.last d)) := by
  induction L with
  | nil =>
    refine iff_of_true ?_ (inNecklaceBead_nil _ _)
    rw [necklaceSubcomplex_nil]
    trivial
  | cons n L ih => exact mem_necklaceSubcomplex_cons_iff n L ih x

/-- Every vertex of `Δ[n₀ + ⋯ + nₖ]` is a vertex of the necklace. -/
theorem obj₀Equiv_symm_mem_necklaceSubcomplex (L : List ℕ) (i : Fin (L.sum + 1)) :
    stdSimplex.obj₀Equiv.symm i ∈ (necklaceSubcomplex.{u} L).obj (op ⦋0⦌) := by
  rw [mem_necklaceSubcomplex_iff]
  exact inNecklaceBead_self L _

/-- The vertex `i` of the necklace of `L`. -/
@[expose] def necklaceVertex (L : List ℕ) (i : Fin (L.sum + 1)) :
    (necklaceSubcomplex.{u} L : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_necklaceSubcomplex L i⟩

@[simp]
theorem necklaceVertex_zero (L : List ℕ) : necklaceVertex.{u} L 0 = necklaceSubcomplexSrc L :=
  rfl

@[simp]
theorem necklaceVertex_last (L : List ℕ) :
    necklaceVertex.{u} L (Fin.last _) = necklaceSubcomplexTgt L :=
  rfl

theorem necklaceVertex_injective (L : List ℕ) : Function.Injective (necklaceVertex.{u} L) :=
  fun _ _ h ↦ stdSimplex.obj₀Equiv.symm.injective (congrArg Subtype.val h)

/-- The `k`-th vertex of a simplex `x` of the necklace is the vertex `x k`. -/
theorem necklace_map_const (L : List ℕ) {d : ℕ}
    (x : (necklaceSubcomplex.{u} L : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    (necklaceSubcomplex.{u} L : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op x =
      necklaceVertex L (x.1 k) := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- The edge from `i` to `j` of a necklace, for vertices `i ≤ j` in a common bead. -/
@[expose] def necklaceEdge (L : List ℕ) (i j : Fin (L.sum + 1)) (hij : i ≤ j)
    (h : InNecklaceBead L i j) : (necklaceSubcomplex.{u} L : SSet.{u}) _⦋1⦌ :=
  ⟨stdSimplex.edge _ i j hij, by rw [mem_necklaceSubcomplex_iff]; exact h⟩

@[simp]
theorem necklaceEdge_coe_zero (L : List ℕ) (i j : Fin (L.sum + 1)) (hij : i ≤ j)
    (h : InNecklaceBead L i j) : (necklaceEdge.{u} L i j hij h).1 0 = i :=
  rfl

@[simp]
theorem necklaceEdge_coe_one (L : List ℕ) (i j : Fin (L.sum + 1)) (hij : i ≤ j)
    (h : InNecklaceBead L i j) : (necklaceEdge.{u} L i j hij h).1 1 = j :=
  rfl

/-! ### Maps from necklaces to simplices are determined by their vertices -/

section VertexHom

variable {L : List ℕ} {N : ℕ}

/-- The map on vertices of a map from the necklace of `L` to `Δ[N]`. -/
@[expose] def necklaceVertexFun (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N])
    (i : Fin (L.sum + 1)) : Fin (N + 1) :=
  stdSimplex.obj₀Equiv (g.app _ (necklaceVertex L i))

/-- The vertex `k` of the image of a simplex `x` is the image of the vertex `x k`. -/
theorem app_apply_eq_necklaceVertexFun (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N])
    {d : ℕ} (x : (necklaceSubcomplex.{u} L : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    g.app _ x k = necklaceVertexFun g (x.1 k) := by
  rw [necklaceVertexFun, ← necklace_map_const, NatTrans.naturality_apply]
  rfl

theorem necklaceVertexFun_le_of_inNecklaceBead
    (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) {i j : Fin (L.sum + 1)} (hij : i ≤ j)
    (h : InNecklaceBead L i j) : necklaceVertexFun g i ≤ necklaceVertexFun g j := by
  have : g.app _ (necklaceEdge L i j hij h) 0 ≤ g.app _ (necklaceEdge L i j hij h) 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le 1)
  rwa [app_apply_eq_necklaceVertexFun, app_apply_eq_necklaceVertexFun, necklaceEdge_coe_zero,
    necklaceEdge_coe_one] at this

/-- The map on vertices of a map from a necklace to a simplex is monotone, because every edge
`[i, i + 1]` of the simplex lies in the necklace. -/
theorem necklaceVertexFun_monotone (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) :
    Monotone (necklaceVertexFun g) := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  exact necklaceVertexFun_le_of_inNecklaceBead g (Fin.castSucc_le_succ i)
    (by simpa using inNecklaceBead_succ L i)

/-- The map on vertices of a map from the necklace of `L` to `Δ[N]`, as a monotone map. -/
@[expose] def necklaceVertexHom (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) :
    Fin (L.sum + 1) →o Fin (N + 1) :=
  ⟨necklaceVertexFun g, necklaceVertexFun_monotone g⟩

theorem necklaceVertexHom_apply (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N])
    (i : Fin (L.sum + 1)) :
    necklaceVertexHom g i = stdSimplex.obj₀Equiv (g.app _ (necklaceVertex L i)) :=
  rfl

/-- **Maps from necklaces to simplices are restrictions of maps of simplices.** A map from the
necklace of `L` to `Δ[N]` is the restriction of the map of simplices given by its map on
vertices. This is a consequence of Dugger–Spivak Lemma 3.5(4), together with monotonicity of the
vertex map. -/
theorem ι_comp_stdSimplex_map_necklaceVertexHom
    (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) :
    (necklaceSubcomplex L).ι ≫ stdSimplex.map (SimplexCategory.mkHom (necklaceVertexHom g)) =
      g := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  exact stdSimplex.ext _ _ fun k ↦ (app_apply_eq_necklaceVertexFun g x k).symm

/-- A map from a necklace to a simplex is determined by its map on vertices. -/
theorem necklaceVertexHom_injective :
    Function.Injective
      (fun g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N] ↦ necklaceVertexHom g) := by
  intro g g' (h : necklaceVertexHom g = necklaceVertexHom g')
  rw [← ι_comp_stdSimplex_map_necklaceVertexHom g, ← ι_comp_stdSimplex_map_necklaceVertexHom g',
    h]

/-- The map on vertices of the restriction of a map of simplices. -/
@[simp]
theorem necklaceVertexHom_ι_comp_stdSimplex_map (φ : Fin (L.sum + 1) →o Fin (N + 1)) :
    dsimp% necklaceVertexHom
      ((necklaceSubcomplex.{u} L).ι ≫ stdSimplex.map (SimplexCategory.mkHom φ)) = φ :=
  rfl

/-- The map on vertices of the inclusion of a necklace into its simplex is the identity. -/
@[simp]
theorem necklaceVertexHom_ι : necklaceVertexHom (necklaceSubcomplex.{u} L).ι = OrderHom.id :=
  rfl

/-- A map from a necklace to a simplex sends vertices in a common bead to the vertices of a
simplex of the image. -/
theorem app_necklaceEdge (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N])
    {i j : Fin (L.sum + 1)} (hij : i ≤ j) (h : InNecklaceBead L i j) :
    g.app _ (necklaceEdge L i j hij h) =
      stdSimplex.edge _ (necklaceVertexHom g i) (necklaceVertexHom g j)
        ((necklaceVertexHom g).monotone hij) := by
  apply stdSimplex.ext
  intro k
  rw [app_apply_eq_necklaceVertexFun]
  fin_cases k <;> rfl

end VertexHom

/-! ### Vertex maps of necklaces -/

/-- A **vertex map** between necklace shapes: a monotone map on vertices sending the first and
last vertices of `T` to those of `T'`, and every pair of vertices in a common bead of `T` to a
pair of vertices in a common bead of `T'`. Since it is monotone, the last condition says that each
bead of `T` lands in a single bead of `T'`. Vertex maps correspond to the doubly pointed maps
`necklaceShape T ⟶ necklaceShape T'` (`necklaceShapeHomEquiv`). -/
structure NecklaceVertexMap (T T' : NecklaceShape.{u}) where
  /-- The monotone map on vertices. -/
  toOrderHom : Fin (T.dim + 1) →o Fin (T'.dim + 1)
  /-- The first vertex goes to the first vertex. -/
  map_zero : toOrderHom 0 = 0
  /-- The last vertex goes to the last vertex. -/
  map_last : toOrderHom (Fin.last _) = Fin.last _
  /-- Vertices in a common bead go to vertices in a common bead. -/
  map_bead : ∀ i j : Fin (T.dim + 1), i ≤ j → InNecklaceBead T.beads i j →
    InNecklaceBead T'.beads (toOrderHom i) (toOrderHom j)

namespace NecklaceVertexMap

variable {T T' T'' : NecklaceShape.{u}}

instance : FunLike (NecklaceVertexMap T T') (Fin (T.dim + 1)) (Fin (T'.dim + 1)) where
  coe φ := φ.toOrderHom
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    rw [NecklaceVertexMap.mk.injEq]
    exact OrderHom.ext _ _ h

@[simp]
theorem coe_toOrderHom (φ : NecklaceVertexMap T T') : ⇑φ.toOrderHom = φ :=
  rfl

theorem monotone (φ : NecklaceVertexMap T T') : Monotone φ :=
  φ.toOrderHom.monotone

instance : OrderHomClass (NecklaceVertexMap T T') (Fin (T.dim + 1)) (Fin (T'.dim + 1)) where
  map_rel φ _ _ h := φ.monotone h

@[simp]
theorem apply_zero (φ : NecklaceVertexMap T T') : φ 0 = 0 :=
  φ.map_zero

@[simp]
theorem apply_last (φ : NecklaceVertexMap T T') : φ (Fin.last _) = Fin.last _ :=
  φ.map_last

theorem inNecklaceBead (φ : NecklaceVertexMap T T') {i j : Fin (T.dim + 1)} (hij : i ≤ j)
    (h : InNecklaceBead T.beads i j) : InNecklaceBead T'.beads (φ i) (φ j) :=
  φ.map_bead i j hij h

/-- Vertex maps are determined by their values. -/
@[ext]
theorem ext {φ ψ : NecklaceVertexMap T T'} (h : ∀ i, φ i = ψ i) : φ = ψ :=
  DFunLike.ext _ _ h

/-- The identity vertex map. -/
@[expose] protected def id (T : NecklaceShape.{u}) : NecklaceVertexMap T T :=
  ⟨OrderHom.id, rfl, rfl, fun _ _ _ h ↦ h⟩

/-- The composition of vertex maps. -/
@[expose] def comp (ψ : NecklaceVertexMap T' T'') (φ : NecklaceVertexMap T T') :
    NecklaceVertexMap T T'' :=
  ⟨ψ.toOrderHom.comp φ.toOrderHom, by simp, by simp,
    fun _ _ hij h ↦ ψ.map_bead _ _ (φ.monotone hij) (φ.map_bead _ _ hij h)⟩

@[simp]
theorem id_apply (i : Fin (T.dim + 1)) : NecklaceVertexMap.id T i = i :=
  rfl

@[simp]
theorem comp_apply (ψ : NecklaceVertexMap T' T'') (φ : NecklaceVertexMap T T')
    (i : Fin (T.dim + 1)) : ψ.comp φ i = ψ (φ i) :=
  rfl

/-- A sequence that starts at or below `c` and ends above `c` crosses `c` at some step. -/
private theorem exists_castSucc_le_lt_succ {α : Type*} [LinearOrder α] {c : α} {M : ℕ}
    (ψ : Fin (M + 1) → α) (h₀ : ψ 0 ≤ c) (h₁ : c < ψ (Fin.last M)) :
    ∃ i : Fin M, ψ i.castSucc ≤ c ∧ c < ψ i.succ := by
  induction M with
  | zero => exact absurd h₁ (not_lt.2 h₀)
  | succ M ih =>
    by_cases h : c < ψ (Fin.last M).castSucc
    · obtain ⟨i, hi, hi'⟩ := ih (fun k ↦ ψ k.castSucc) h₀ h
      exact ⟨i.castSucc, hi, by simpa using hi'⟩
    · exact ⟨Fin.last M, not_lt.1 h, by simpa using h₁⟩

/-- **Every joint is hit.** Every joint of `T'` is the image of a joint of `T` under a vertex
map. The edge of `T` that crosses the joint lies in a bead of `T`, whose image lies in a bead of
`T'`; the joint is an end of that bead, hence the image of an end of the bead of `T`. -/
theorem exists_isNecklaceJoint_apply_eq (φ : NecklaceVertexMap T T') {p' : Fin (T'.dim + 1)}
    (hp' : IsNecklaceJoint T'.beads p') :
    ∃ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p ∧ φ p = p' := by
  by_cases hlast : p' = Fin.last _
  · exact ⟨Fin.last _, isNecklaceJoint_sum _, by simp [hlast]⟩
  -- Some edge `[i, i + 1]` of `T` crosses `p'`.
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin T.dim, φ i.castSucc ≤ p' ∧ p' < φ i.succ :=
    exists_castSucc_le_lt_succ φ (by simp)
      (by rw [apply_last]; exact lt_of_le_of_ne (Fin.le_last _) hlast)
  -- That edge lies in a bead `[a, b]` of `T`.
  obtain ⟨a, b, ha, hb, hai, hib, hab⟩ :=
    exists_isNecklaceJoint_inNecklaceBead T.beads (i := i) i.isLt
  have hb' : b < T.dim + 1 := Nat.lt_succ_of_le hb.le_sum
  have ha' : a < T.dim + 1 := by omega
  have hab' : (⟨a, ha'⟩ : Fin (T.dim + 1)) ≤ ⟨b, hb'⟩ := by
    rw [Fin.mk_le_mk]
    omega
  have hφ := φ.inNecklaceBead hab' hab
  have h₁ : φ ⟨a, ha'⟩ ≤ φ i.castSucc := φ.monotone (by rw [Fin.le_def]; simpa using hai)
  have h₂ : φ i.succ ≤ φ ⟨b, hb'⟩ := φ.monotone (by rw [Fin.le_def]; simpa using hib)
  refine ⟨⟨a, ha'⟩, ha, ?_⟩
  have := hφ.eq_or_eq_of_isNecklaceJoint hp' (by rw [← Fin.le_def]; exact h₁.trans hi)
    (by rw [← Fin.le_def]; exact (hi'.trans_le h₂).le)
  rcases this with h | h
  · exact (Fin.ext h).symm
  · exact absurd (hi'.trans_le h₂) (by rw [Fin.lt_def, h]; exact lt_irrefl _)

/-! ### From vertex maps to maps of necklaces -/

/-- The map of necklaces given by a vertex map: the restriction of the map of simplices
`Δ[T.dim] ⟶ Δ[T'.dim]` given by `φ`. -/
@[expose] def toHom (φ : NecklaceVertexMap T T') : necklaceShape T ⟶ necklaceShape T' :=
  DoublyPointedSSet.homMk
    (Subcomplex.lift ((necklaceSubcomplex T.beads).ι ≫
      stdSimplex.map (SimplexCategory.mkHom φ.toOrderHom)) (by
        rintro ⟨d⟩ _ ⟨x, rfl⟩
        induction d using SimplexCategory.rec with | _ d
        have hx := (mem_necklaceSubcomplex_iff T.beads x.1).1 x.2
        rw [mem_necklaceSubcomplex_iff]
        exact φ.map_bead _ _ (stdSimplex.monotone_apply x.1 (Fin.zero_le _)) hx))
    (by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      exact φ.map_zero)
    (by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      exact φ.map_last)

@[reassoc (attr := simp)]
theorem toHom_hom_ι (φ : NecklaceVertexMap T T') :
    (toHom φ).hom ≫ (necklaceSubcomplex T'.beads).ι =
      (necklaceSubcomplex T.beads).ι ≫ stdSimplex.map (SimplexCategory.mkHom φ.toOrderHom) :=
  rfl

/-! ### From maps of necklaces to vertex maps -/

/-- The vertex map of a doubly pointed map of necklaces. -/
@[expose] def ofHom (f : necklaceShape T ⟶ necklaceShape T') : NecklaceVertexMap T T' where
  toOrderHom := necklaceVertexHom (f.hom ≫ (necklaceSubcomplex T'.beads).ι)
  map_zero := by
    rw [necklaceVertexHom_apply, necklaceVertex_zero]
    change stdSimplex.obj₀Equiv ((necklaceSubcomplex T'.beads).ι.app _
      (f.hom.app _ (necklaceShape T).src)) = 0
    rw [f.map_src]
    rfl
  map_last := by
    rw [necklaceVertexHom_apply, necklaceVertex_last]
    change stdSimplex.obj₀Equiv ((necklaceSubcomplex T'.beads).ι.app _
      (f.hom.app _ (necklaceShape T).tgt)) = Fin.last _
    rw [f.map_tgt]
    rfl
  map_bead i j hij h := by
    have := (f.hom.app _ (necklaceEdge T.beads i j hij h)).2
    rw [mem_necklaceSubcomplex_iff] at this
    have he := app_necklaceEdge (f.hom ≫ (necklaceSubcomplex T'.beads).ι) hij h
    exact (congrArg (fun y : (Δ[T'.dim] : SSet.{u}) _⦋1⦌ ↦
      InNecklaceBead T'.beads (y 0) (y (Fin.last 1))) he).mp this

theorem ofHom_apply (f : necklaceShape T ⟶ necklaceShape T') (i : Fin (T.dim + 1)) :
    ofHom f i = stdSimplex.obj₀Equiv ((f.hom.app _ (necklaceVertex T.beads i)).1) :=
  rfl

/-- A doubly pointed map of necklaces sends the vertex `i` to the vertex given by its vertex
map. -/
@[simp]
theorem hom_app_necklaceVertex (f : necklaceShape T ⟶ necklaceShape T') (i : Fin (T.dim + 1)) :
    dsimp% f.hom.app _ (necklaceVertex T.beads i) = necklaceVertex T'.beads (ofHom f i) := by
  apply Subtype.ext
  exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm

/-- A doubly pointed map of necklaces sends the first vertex to the first vertex. This is the
case `i = 0` of `hom_app_necklaceVertex` in the form that `simp` reaches. -/
@[simp]
theorem hom_app_necklaceSubcomplexSrc (f : necklaceShape T ⟶ necklaceShape T') :
    dsimp% f.hom.app _ (necklaceSubcomplexSrc T.beads) = necklaceSubcomplexSrc T'.beads :=
  f.map_src

/-- A doubly pointed map of necklaces sends the last vertex to the last vertex. This is the case
`i = Fin.last _` of `hom_app_necklaceVertex` in the form that `simp` reaches. -/
@[simp]
theorem hom_app_necklaceSubcomplexTgt (f : necklaceShape T ⟶ necklaceShape T') :
    dsimp% f.hom.app _ (necklaceSubcomplexTgt T.beads) = necklaceSubcomplexTgt T'.beads :=
  f.map_tgt

/-- **Naturality of the necklace inclusions.** A doubly pointed map of necklaces is the
restriction of the map of simplices given by its vertex map. -/
@[reassoc]
theorem hom_ι (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom ≫ (necklaceSubcomplex T'.beads).ι =
      (necklaceSubcomplex T.beads).ι ≫
        stdSimplex.map (SimplexCategory.mkHom (ofHom f).toOrderHom) :=
  (ι_comp_stdSimplex_map_necklaceVertexHom _).symm

@[simp]
theorem ofHom_toHom (φ : NecklaceVertexMap T T') : ofHom (toHom φ) = φ :=
  rfl

@[simp]
theorem toHom_ofHom (f : necklaceShape T ⟶ necklaceShape T') : toHom (ofHom f) = f := by
  apply DoublyPointedSSet.hom_ext
  exact (cancel_mono (necklaceSubcomplex T'.beads).ι).1 ((toHom_hom_ι _).trans (hom_ι f).symm)

/-- **A doubly pointed map of necklaces is determined by its vertex map** (Dugger–Spivak Lemma
3.5(4) for necklaces). -/
theorem ofHom_injective : Function.Injective (ofHom (T := T) (T' := T')) :=
  Function.LeftInverse.injective toHom_ofHom

@[simp]
theorem ofHom_id (T : NecklaceShape.{u}) : ofHom (𝟙 (necklaceShape T)) = NecklaceVertexMap.id T :=
  rfl

@[simp]
theorem ofHom_comp (f : necklaceShape T ⟶ necklaceShape T')
    (g : necklaceShape T' ⟶ necklaceShape T'') : ofHom (f ≫ g) = (ofHom g).comp (ofHom f) := by
  ext i : 1
  apply necklaceVertex_injective T''.beads
  rw [comp_apply, ← hom_app_necklaceVertex, ← hom_app_necklaceVertex, ← hom_app_necklaceVertex]
  rfl

theorem toHom_id (T : NecklaceShape.{u}) : toHom (NecklaceVertexMap.id T) = 𝟙 _ := by
  rw [← ofHom_id, toHom_ofHom]

theorem toHom_comp (φ : NecklaceVertexMap T T') (ψ : NecklaceVertexMap T' T'') :
    toHom (ψ.comp φ) = toHom φ ≫ toHom ψ := by
  apply ofHom_injective
  rw [ofHom_comp, ofHom_toHom, ofHom_toHom, ofHom_toHom]

/-- **Every joint is hit by a map of necklaces.** -/
theorem exists_isNecklaceJoint_ofHom_eq (f : necklaceShape T ⟶ necklaceShape T')
    {p' : Fin (T'.dim + 1)} (hp' : IsNecklaceJoint T'.beads p') :
    ∃ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p ∧ ofHom f p = p' :=
  (ofHom f).exists_isNecklaceJoint_apply_eq hp'

/-- **Injectivity on vertices** (Dugger–Spivak Lemma 3.5(5) for necklaces). A doubly pointed
map of necklaces whose vertex map is injective is a monomorphism. -/
theorem mono_hom_of_injective_ofHom (f : necklaceShape T ⟶ necklaceShape T')
    (hf : Function.Injective (ofHom f)) : Mono f.hom := by
  have : Mono (stdSimplex.{u}.map (SimplexCategory.mkHom (ofHom f).toOrderHom)) := by
    rw [NatTrans.mono_iff_mono_app]
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ d
    rw [mono_iff_injective]
    intro y z hyz
    apply stdSimplex.ext
    intro k
    apply hf
    exact congrArg (fun w : (Δ[T'.dim] : SSet.{u}) _⦋d⦌ ↦ w k) hyz
  have : Mono (f.hom ≫ (necklaceSubcomplex T'.beads).ι) := by
    rw [hom_ι]
    exact @mono_comp _ _ _ _ _ (necklaceSubcomplex T.beads).ι
      (inferInstanceAs (Mono (necklaceSubcomplex.{u} T.beads).ι)) _ this
  exact mono_of_mono _ (necklaceSubcomplex T'.beads).ι

/-! ### Maps into a single bead -/

/-- Every monotone map of vertices that preserves the first and last vertices is a vertex map
into a necklace with a single bead `Δ[n]`. -/
@[expose] def toBead (n : ℕ) (hn : 0 < n) (φ : Fin (T.dim + 1) →o Fin (n + 1)) (h₀ : φ 0 = 0)
    (h₁ : φ (Fin.last _) = Fin.last _) : NecklaceVertexMap T (NecklaceShape.bead n hn) :=
  ⟨φ, h₀, h₁, fun _ _ _ _ ↦ inNecklaceBead_singleton _ _ _ (Nat.lt_succ_iff.1 (φ _).isLt)⟩

@[simp]
theorem toBead_apply (n : ℕ) (hn : 0 < n) (φ : Fin (T.dim + 1) →o Fin (n + 1)) (h₀ : φ 0 = 0)
    (h₁ : φ (Fin.last _) = Fin.last _) (i : Fin (T.dim + 1)) : toBead n hn φ h₀ h₁ i = φ i :=
  rfl

end NecklaceVertexMap

/-- **Classification of maps of necklaces.** The doubly pointed maps between necklaces are the
vertex maps: the monotone maps on vertices that preserve the first and last vertices and send
each bead into a single bead. -/
@[expose, simps]
def necklaceShapeHomEquiv (T T' : NecklaceShape.{u}) :
    (necklaceShape T ⟶ necklaceShape T') ≃ NecklaceVertexMap T T' where
  toFun := NecklaceVertexMap.ofHom
  invFun := NecklaceVertexMap.toHom
  left_inv := NecklaceVertexMap.toHom_ofHom
  right_inv := NecklaceVertexMap.ofHom_toHom

/-- **Maps into a single bead.** The doubly pointed maps from a necklace to the necklace with a
single bead `Δ[n]` are the monotone maps on vertices that preserve the first and last
vertices. -/
@[expose] def necklaceShapeHomBeadEquiv (T : NecklaceShape.{u}) (n : ℕ) (hn : 0 < n) :
    (necklaceShape T ⟶ necklaceShape (NecklaceShape.bead n hn)) ≃
      {φ : Fin (T.dim + 1) →o Fin (n + 1) // φ 0 = 0 ∧ φ (Fin.last _) = Fin.last _} where
  toFun f := ⟨(NecklaceVertexMap.ofHom f).toOrderHom, (NecklaceVertexMap.ofHom f).map_zero,
    (NecklaceVertexMap.ofHom f).map_last⟩
  invFun φ := NecklaceVertexMap.toHom (NecklaceVertexMap.toBead n hn φ.1 φ.2.1 φ.2.2)
  left_inv f := by
    rw [← NecklaceVertexMap.toHom_ofHom f]
    rfl
  right_inv _ := rfl

/-! ### The vertex functor and the necklace inclusions -/

/-- **The vertex functor.** The functor from necklaces, with the doubly pointed maps, to the
simplex category: it sends a necklace `T` to `⦋T.dim⦌`, the simplex `Δ[T]` with the same ordered
set of vertices, and a map to its vertex map. It is faithful
(`NecklaceVertexMap.ofHom_injective`). -/
@[expose] def necklaceVertexFunctor :
    InducedCategory DoublyPointedSSet.{u} necklaceShape ⥤ SimplexCategory where
  obj T := ⦋T.dim⦌
  map f := SimplexCategory.mkHom (NecklaceVertexMap.ofHom f.hom).toOrderHom
  map_id _ := rfl
  map_comp f g := by
    apply SimplexCategory.Hom.ext
    change (NecklaceVertexMap.ofHom (f.hom ≫ g.hom)).toOrderHom = _
    rw [NecklaceVertexMap.ofHom_comp]
    rfl

@[simp]
theorem necklaceVertexFunctor_obj (T : InducedCategory DoublyPointedSSet.{u} necklaceShape) :
    necklaceVertexFunctor.obj T = ⦋NecklaceShape.dim T⦌ :=
  rfl

@[simp]
theorem necklaceVertexFunctor_map {T T' : InducedCategory DoublyPointedSSet.{u} necklaceShape}
    (f : T ⟶ T') :
    necklaceVertexFunctor.map f =
      SimplexCategory.mkHom (NecklaceVertexMap.ofHom f.hom).toOrderHom :=
  rfl

instance : necklaceVertexFunctor.{u}.Faithful where
  map_injective {T T'} f g h := by
    apply InducedCategory.hom_ext
    apply NecklaceVertexMap.ofHom_injective
    ext i : 1
    exact congrArg (fun k : ⦋NecklaceShape.dim T⦌ ⟶ ⦋NecklaceShape.dim T'⦌ ↦ k.toOrderHom i) h

/-- **The necklace inclusions are natural.** The naturality square, for a doubly pointed map of
necklaces, of the inclusions `T ⊆ Δ[T]` from the underlying simplicial sets of the necklaces to
the simplices of the vertex functor. The inclusions form the natural transformation
`necklaceInclusionNatTrans`. -/
theorem necklaceInclusion_hom_naturality {T T' : NecklaceShape.{u}}
    (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom ≫ (necklaceInclusion T').hom =
      (necklaceInclusion T).hom ≫
        stdSimplex.map (SimplexCategory.mkHom (NecklaceVertexMap.ofHom f).toOrderHom) :=
  NecklaceVertexMap.hom_ι f

/-- The functor sending a necklace, with the doubly pointed maps, to its underlying simplicial
set. -/
@[expose, simps]
def necklaceFunctor : InducedCategory DoublyPointedSSet.{u} necklaceShape ⥤ SSet.{u} where
  obj T := necklace T
  map f := f.hom.hom

/-- **The necklace inclusions form a natural transformation** from the underlying simplicial sets
of the necklaces to the simplices of the vertex functor. -/
@[expose, simps]
def necklaceInclusionNatTrans :
    necklaceFunctor.{u} ⟶ necklaceVertexFunctor ⋙ stdSimplex where
  app T := (necklaceInclusion T).hom
  naturality _ _ f := necklaceInclusion_hom_naturality f.hom

/-- The map on vertices of the inclusion of a necklace into its simplex is the identity. -/
@[simp]
theorem necklaceVertexHom_necklaceInclusion (T : NecklaceShape.{u}) :
    necklaceVertexHom (necklaceInclusion T).hom = OrderHom.id :=
  rfl

/-- The doubly pointed map from a necklace of positive dimension to the necklace with the single
bead `Δ[T.dim]`, given by the identity on vertices. Followed by the inclusion of the single
bead, it is the inclusion of the necklace into its simplex (`necklaceToBead_hom_ι`). -/
@[expose] def necklaceToBead (T : NecklaceShape.{u}) (h : 0 < T.dim) :
    necklaceShape T ⟶ necklaceShape (NecklaceShape.bead T.dim h) :=
  NecklaceVertexMap.toHom (NecklaceVertexMap.toBead T.dim h OrderHom.id rfl rfl)

@[simp]
theorem ofHom_necklaceToBead_apply (T : NecklaceShape.{u}) (h : 0 < T.dim)
    (i : Fin (T.dim + 1)) : NecklaceVertexMap.ofHom (necklaceToBead T h) i = i :=
  rfl

/-- The inclusion of a necklace into its simplex is its map to the single bead `Δ[T.dim]`,
followed by the inclusion of that bead, which is all of `Δ[T.dim]`. -/
@[reassoc]
theorem necklaceToBead_hom_ι (T : NecklaceShape.{u}) (h : 0 < T.dim) :
    (necklaceToBead T h).hom ≫ (necklaceInclusion (NecklaceShape.bead T.dim h)).hom =
      (necklaceInclusion T).hom :=
  (NecklaceVertexMap.toHom_hom_ι _).trans
    (ι_comp_stdSimplex_map_necklaceVertexHom (necklaceSubcomplex T.beads).ι)

end

end HigherToposTheory
