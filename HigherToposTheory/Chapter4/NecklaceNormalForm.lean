module

public import HigherToposTheory.Chapter4.NecklaceIntervals
public import HigherToposTheory.Chapter4.NecklaceStrictFibers
public import HigherToposTheory.Chapter4.NecklaceWedges

/-!
# Normal forms of flanked necklaces and contractible strict fibres

This module proves that the strict fibres of the canonical necklace cocone have weakly
contractible nerves (`necklaceStrictFibersContractible`). This discharges the premise
`NecklaceStrictFibersContractible` of `HigherToposTheory.Chapter4.RightMappingComparisonSquare`.
So `rightMappingComparison s t` is a weak homotopy equivalence for every quasicategory
(`simplicialGeometricWeakEquivalences_rightMappingComparison`). It is unit F2 of the
Dugger–Spivak route to HTT Proposition 2.2.4.1 (hub issue #1933, tracker hub issue #1871). The
route is HHR §6.2 together with Dugger and Spivak, *Rigidification of quasi-categories*
(arXiv:0910.0814), §4. It is not the proof in HTT. The module is Book-local. The normalization
follows the F1/F2 handoff by ochachacha on hub issue #1871.

## Totally nondegenerate necklaces

A map `q` out of a necklace is *totally nondegenerate* (`IsTotallyNondegenerate`) when it sends
every bead to a nondegenerate simplex. Let `φ` be a vertex map that is surjective and sends joints
to joints, as every morphism of flanked flags does
(`FlaggedNecklace.surjective_vertexMap_of_isFlanked`,
`FlaggedNecklace.isNecklaceJoint_vertexMap_of_isFlanked`). Then `φ` sends a bead `[a, a + m]`
either to a joint or onto a bead of the target, by the epimorphism `i ↦ φ(a + i) - φ(a)`. The
image of the bead under `q ∘ φ` is the corresponding degeneracy of the image of the target bead
under `q` (`exists_epi_app_necklaceInterval`).

* *Proposition 4.7(a)* (`NecklaceVertexMap.eq_of_isTotallyNondegenerate`). Two such vertex maps
  `φ` and `ψ` with `q ∘ φ = q ∘ ψ` and `q` totally nondegenerate are equal. The proof runs over
  the vertices from left to right. On each bead both maps start at the same joint. By the
  uniqueness of the Eilenberg–Zilber decomposition (Mathlib's `unique_nonDegenerate_dim` and
  `unique_nonDegenerate_map`), they collapse the bead together or map it onto the same bead by
  the same epimorphism.
* *Proposition 4.7(b)* (`NecklaceVertexMap.exists_comp_eq_of_isTotallyNondegenerate`). Let
  `q₁ ∘ g = q₂ ∘ h` with `g` and `h` such vertex maps and `q₂` totally nondegenerate. Then `h`
  factors as `l ∘ g` with `q₂ ∘ l = q₁`. The key step is the single-bead descent of the handoff
  (`NecklaceVertexMap.apply_succ_eq_of_isTotallyNondegenerate`). On a bead, write the image
  under `q₁` as `τ* y` with `y` nondegenerate. The two decompositions of the common image show
  that the epimorphism of `h` is `τ` composed with the epimorphism of `g`. So `h` collapses every
  edge that `g` collapses, and `l` is well defined on vertices. The equation `q₂ ∘ l = q₁` is
  checked bead by bead (`necklace_hom_ext`): every bead of the target of `g` is the image of a
  bead of its source (`NecklaceVertexMap.exists_inNecklaceBead_apply_eq`), and epimorphisms of
  simplices induce injective maps of simplices.

Both statements lift to flagged necklaces over `P` (`FlaggedOver.hom_ext_of_isTotallyNondegenerate`,
`FlaggedOver.nonempty_hom_of_isTotallyNondegenerate`).

## Collapsing degenerate beads

Suppose `p : T ⟶ P` sends a bead `[c, c + n]` to a degenerate simplex `σ* y`, with
`σ : ⦋n⦌ ⟶ ⦋m⦌` an epimorphism and `m < n`. The bead splits the list of bead dimensions, so that
`T = T₁ ∨ Δ[n] ∨ T₂` (`exists_eq_append_cons_of_inNecklaceBead`). Unit C's wedges glue the
restrictions of `p` to `T₁` and `T₂` with `y` into a map out of `T₁ ∨ Δ[m] ∨ T₂`, where `Δ[0]`
is the point. Its composite with `id ∨ σ ∨ id` is `p` (`exists_comp_wedgeMap_eq`,
`exists_comp_eq_of_degenerate`). With the image flag, this is a flagged necklace over `P`
representing the same simplex, of smaller dimension
(`FlaggedOver.exists_dim_lt_of_not_isTotallyNondegenerate`).

## The terminal object

Fix `P` and an `r`-simplex `z` of `C[P](0, 1)`. By
`HigherToposTheory.Chapter4.NecklaceStrictFibers` the strict fibre over `z` is the category
`FlaggedOver P r z`. It is connected, and its flanked part is coreflective. Let `t` be flanked
and totally nondegenerate. The property "the flankification of `X` maps to `t`" holds at `t`. It
is transported along every morphism, backwards by composition and forwards by
Proposition 4.7(b). Since the category is connected, it holds everywhere
(`FlaggedOver.nonempty_hom_of_isTotallyNondegenerate_of_isFlanked`). With Proposition 4.7(a), `t`
is terminal in the flanked part (`FlaggedOver.isTerminalOfIsTotallyNondegenerate`). Such a `t`
exists: a flanked object of smallest dimension is totally nondegenerate, since otherwise
collapsing a degenerate bead and flankifying would give a smaller one
(`FlaggedOver.exists_isTerminal_flanked`). This is Dugger–Spivak Corollary 4.8 and the proof of
their Proposition 4.10, except that the normal form is reached by minimality rather than
constructed bead by bead. A category with a terminal object has a weakly contractible nerve, and
the coreflection and the equivalence with the strict fibre transport this to the strict fibre
(`FlaggedOver.isWeaklyContractible_nerve`, `necklaceStrictFibersContractible`).

As a control, take `P = Δ[2]` and the identity necklace with the single flag level `{0, 2}`. It
represents the diagonal edge, and so does the edge `Δ[1] ⟶ Δ[2]` with the flag `{0, 1}`. The
identity representative is not flanked and has no map to the edge over `Δ[2]`, since such a map
would factor the identity through a subcomplex omitting the vertex `1`. The edge is flanked and
totally nondegenerate, so it is the terminal object of the flanked part
(`Examples/NecklaceNormalForm.lean`).

## Status

`necklaceStrictFibersContractible` proves the premise of Book PR #268 with the standard axioms
only. The consequences of HTT Proposition 2.2.4.1 are stated without the premise in
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences` (unit U6 of tracker hub issue
#1871).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap)
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace HigherToposTheory

open DoublyPointedSSet (realizedHomFunctor)

noncomputable section

/-! ### Joints -/

/-- A joint `c` is followed by at most one joint in a common bead. -/
theorem eq_of_inNecklaceBead_of_lt {L : List ℕ} {c d d' : ℕ} (hd : IsNecklaceJoint L d)
    (hd' : IsNecklaceJoint L d') (hcd : c < d) (hcd' : c < d') (h : InNecklaceBead L c d)
    (h' : InNecklaceBead L c d') : d = d' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h' d hd ⟨hcd, hlt⟩
  · exact h d' hd' ⟨hcd', hlt⟩

/-! ### Eilenberg–Zilber -/

/-- An epimorphism of simplices induces an injective map of simplices: it has a section. -/
theorem map_op_injective_of_epi (X : SSet.{u}) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] :
    Function.Injective (X.map f.op) := by
  obtain ⟨⟨hf⟩⟩ := isSplitEpi_of_epi f
  intro x y h
  have e (z : X _⦋m⦌) : X.map hf.section_.op (X.map f.op z) = z := by
    rw [← Functor.map_comp_apply, ← op_comp, hf.id, op_id]
    simp
  rw [← e x, ← e y, h]

/-! ### Vertex maps on intervals -/

section Segments

variable {T T' : NecklaceShape.{u}}

/-- The vertex `i` of the image of the interval `[a, a + m]` under a vertex map is `φ(a + i)`. -/
theorem subinterval_comp_mkHom_apply (φ : NecklaceVertexMap T T') (a m : ℕ) (h : a + m ≤ T.dim)
    (i : Fin (m + 1)) :
    (subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom i =
      φ ⟨a + i, by have := i.isLt; omega⟩ := by
  change φ ((subinterval a m h).toOrderHom i) = _
  congr 1
  exact Fin.ext (subinterval_apply _ _ _ _ _)

/-- **A surjective vertex map on an interval.** Let `φ` be surjective on vertices, and let
`[a, a + m]` lie in a bead of `T`. Then `φ` maps the interval `[a, a + m]` onto the interval
`[φ a, φ (a + m)]` of `T'` by the epimorphism `i ↦ φ(a + i) - φ a`. So for every map `q` out of
`T'`, the image of `[a, a + m]` under `q ∘ φ` is a degeneracy of the image of `[φ a, φ(a + m)]`
under `q`. -/
theorem exists_epi_app_necklaceInterval {K : SSet.{u}} (φ : NecklaceVertexMap T T')
    (hφ : Function.Surjective φ) (q : (necklaceShape T').toSSet ⟶ K) (a m : ℕ)
    (h : a + m ≤ T.dim) (hb : InNecklaceBead T.beads a (a + m)) (c m' : ℕ)
    (hc : (φ ⟨a, by omega⟩ : ℕ) = c) (hd : (φ ⟨a + m, by omega⟩ : ℕ) = c + m') :
    ∃ (h' : c + m' ≤ T'.dim) (hb' : InNecklaceBead T'.beads c (c + m')) (θ : ⦋m⦌ ⟶ ⦋m'⦌),
      Epi θ ∧ (∀ i : Fin (m + 1), (θ.toOrderHom i : ℕ) = φ ⟨a + i, by omega⟩ - c) ∧
        ((NecklaceVertexMap.toHom φ).hom ≫ q).app _ (necklaceInterval T a m h hb) =
          K.map θ.op (q.app _ (necklaceInterval T' c m' h' hb')) := by
  have h' : c + m' ≤ T'.dim := by
    have := (φ ⟨a + m, by omega⟩).isLt
    omega
  have hb' : InNecklaceBead T'.beads c (c + m') := by
    have := φ.inNecklaceBead (i := ⟨a, by omega⟩) (j := ⟨a + m, by omega⟩)
      (Fin.mk_le_mk.2 (by omega)) hb
    rwa [hc, hd] at this
  have hlo : c ≤ ((subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom 0 : ℕ) := by
    rw [subinterval_comp_mkHom_apply]
    exact hc.symm.le
  have hhi : ((subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom (Fin.last m) :
      ℕ) ≤ c + m' := by
    rw [subinterval_comp_mkHom_apply]
    exact hd.le
  refine ⟨h', hb', toSegment _ c m' hhi, ?_, fun i ↦ ?_, ?_⟩
  · refine epi_toSegment _ c m' hhi fun v hcv hvd ↦ ?_
    obtain ⟨w, hw⟩ := hφ ⟨v, by omega⟩
    have hw' : (φ w : ℕ) = v := congrArg Fin.val hw
    by_cases hwa : (w : ℕ) < a
    · refine ⟨0, ?_⟩
      have := φ.monotone (show w ≤ ⟨a, by omega⟩ from Fin.le_def.2 hwa.le)
      rw [Fin.le_def] at this
      rw [subinterval_comp_mkHom_apply]
      simp only [Fin.val_zero, Nat.add_zero]
      omega
    by_cases hwb : a + m < (w : ℕ)
    · refine ⟨Fin.last m, ?_⟩
      have := φ.monotone (show (⟨a + m, by omega⟩ : Fin (T.dim + 1)) ≤ w from
        Fin.le_def.2 hwb.le)
      rw [Fin.le_def] at this
      rw [subinterval_comp_mkHom_apply]
      simp only [Fin.val_last]
      omega
    · refine ⟨⟨w - a, by change _ < m + 1; omega⟩, ?_⟩
      rw [subinterval_comp_mkHom_apply]
      have : (⟨a + (w - a), by omega⟩ : Fin (T.dim + 1)) = w := Fin.ext (by simp; omega)
      simp only
      rw [this, hw']
  · rw [toSegment_apply, subinterval_comp_mkHom_apply]
  · rw [NatTrans.comp_app_apply, toHom_app_necklaceInterval φ a m h hb c m' h' hb' hlo hhi]
    exact NatTrans.naturality_apply q _ _

end Segments

/-! ### Totally nondegenerate maps -/

/-- **Totally nondegenerate maps** (Dugger–Spivak §4): a map out of a necklace whose image of
every bead is a nondegenerate simplex. The beads are the intervals between two joints in a
common bead. -/
def IsTotallyNondegenerate {T : NecklaceShape.{u}} {K : SSet.{u}}
    (q : (necklaceShape T).toSSet ⟶ K) : Prop :=
  ∀ (c m : ℕ) (hm : c + m ≤ T.dim) (hb : InNecklaceBead T.beads c (c + m)), 0 < m →
    IsNecklaceJoint T.beads c → IsNecklaceJoint T.beads (c + m) →
      q.app _ (necklaceInterval T c m hm hb) ∈ K.nonDegenerate m

/-! ### Uniqueness of maps to totally nondegenerate necklaces -/

section Uniqueness

variable {T T' : NecklaceShape.{u}} {K : SSet.{u}}

/-- **Dugger–Spivak Proposition 4.7(a).** Let `φ` and `ψ` be vertex maps `T ⟶ T'` that are
surjective and send joints to joints, and let `q : T' ⟶ K` be totally nondegenerate. If
`q ∘ φ = q ∘ ψ`, then `φ = ψ`.

The proof runs from left to right over the vertices. Suppose `φ` and `ψ` agree up to `k`, and let
`[a, a + m]` be the bead of `T` containing the edge `[k, k + 1]`. Both maps send it either to the
joint `φ a = ψ a` or onto the bead of `T'` that starts there. The image of the bead under
`q ∘ φ = q ∘ ψ` is a degeneracy of the image of the target bead under `q`, which is
nondegenerate. By the uniqueness of the Eilenberg–Zilber decomposition, both maps collapse the
bead, or both map it onto the same bead by the same epimorphism. -/
theorem NecklaceVertexMap.eq_of_isTotallyNondegenerate (φ ψ : NecklaceVertexMap T T')
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (hφj : ∀ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p → IsNecklaceJoint T'.beads (φ p))
    (hψj : ∀ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p → IsNecklaceJoint T'.beads (ψ p))
    (q : (necklaceShape T').toSSet ⟶ K) (hq : IsTotallyNondegenerate q)
    (h : (NecklaceVertexMap.toHom φ).hom ≫ q = (NecklaceVertexMap.toHom ψ).hom ≫ q) :
    φ = ψ := by
  suffices ∀ k (hk : k < T.dim + 1), φ ⟨k, hk⟩ = ψ ⟨k, hk⟩ from
    NecklaceVertexMap.ext fun i ↦ this i i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases k with _ | j
  · exact (φ.apply_zero).trans ψ.apply_zero.symm
  obtain ⟨a, b, ha, hb, haj, hjb, hab⟩ :=
    exists_isNecklaceJoint_inNecklaceBead T.beads (i := j) (by change j < T.dim; omega)
  have hbN : b ≤ T.dim := hb.le_sum
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have IHa : φ ⟨a, by omega⟩ = ψ ⟨a, by omega⟩ := ih a (by omega) _
  set c : ℕ := (φ ⟨a, by omega⟩ : ℕ) with hc
  have hcψ : (ψ ⟨a, by omega⟩ : ℕ) = c := by rw [hc, IHa]
  -- The images of the ends of the bead.
  have hφab := φ.monotone (show (⟨a, by omega⟩ : Fin (T.dim + 1)) ≤ ⟨a + m, by omega⟩ from
    Fin.mk_le_mk.2 (by omega))
  have hψab := ψ.monotone (show (⟨a, by omega⟩ : Fin (T.dim + 1)) ≤ ⟨a + m, by omega⟩ from
    Fin.mk_le_mk.2 (by omega))
  rw [Fin.le_def] at hφab hψab
  obtain ⟨mφ, hdφ⟩ : ∃ mφ, (φ ⟨a + m, by omega⟩ : ℕ) = c + mφ :=
    ⟨_, (Nat.add_sub_cancel' hφab).symm⟩
  obtain ⟨mψ, hdψ⟩ : ∃ mψ, (ψ ⟨a + m, by omega⟩ : ℕ) = c + mψ :=
    ⟨_, (Nat.add_sub_cancel' (hcψ ▸ hψab)).symm⟩
  obtain ⟨h₁, hb₁, θφ, hθφ, hθφv, eφ⟩ :=
    exists_epi_app_necklaceInterval φ hφ q a m (by omega) hab c mφ rfl hdφ
  obtain ⟨h₂, hb₂, θψ, hθψ, hθψv, eψ⟩ :=
    exists_epi_app_necklaceInterval ψ hψ q a m (by omega) hab c mψ hcψ hdψ
  rw [h] at eφ
  have e := eφ.symm.trans eψ
  -- The vertex `j + 1` lies in the bead.
  have hφk := φ.monotone (show (⟨a, by omega⟩ : Fin (T.dim + 1)) ≤ ⟨j + 1, hk⟩ from
    Fin.mk_le_mk.2 (by omega))
  have hψk := ψ.monotone (show (⟨a, by omega⟩ : Fin (T.dim + 1)) ≤ ⟨j + 1, hk⟩ from
    Fin.mk_le_mk.2 (by omega))
  have hφk' := φ.monotone (show (⟨j + 1, hk⟩ : Fin (T.dim + 1)) ≤ ⟨a + m, by omega⟩ from
    Fin.mk_le_mk.2 (by omega))
  have hψk' := ψ.monotone (show (⟨j + 1, hk⟩ : Fin (T.dim + 1)) ≤ ⟨a + m, by omega⟩ from
    Fin.mk_le_mk.2 (by omega))
  rw [Fin.le_def] at hφk hψk hφk' hψk'
  apply Fin.ext
  -- Which of the two maps collapses the bead.
  rcases Nat.eq_zero_or_pos mφ with hmφ | hmφ <;> rcases Nat.eq_zero_or_pos mψ with hmψ | hmψ
  · omega
  · subst hmφ
    have hnd := hq c mψ h₂ hb₂ hmψ (hc ▸ hφj _ ha) (hdψ ▸ hψj _ hb)
    exact absurd (K.unique_nonDegenerate_dim _ θφ ⟨_, by simp⟩ rfl θψ ⟨_, hnd⟩ e) hmψ.ne
  · subst hmψ
    have hnd := hq c mφ h₁ hb₁ hmφ (hc ▸ hφj _ ha) (hdφ ▸ hφj _ hb)
    exact absurd (K.unique_nonDegenerate_dim _ θψ ⟨_, by simp⟩ rfl θφ ⟨_, hnd⟩ e.symm) hmφ.ne
  · -- Both maps send the bead onto the bead of `T'` that starts at `c`.
    have hmm : mφ = mψ := by
      have := eq_of_inNecklaceBead_of_lt (hdφ ▸ hφj _ hb) (hdψ ▸ hψj _ hb) (by omega) (by omega)
        hb₁ hb₂
      omega
    subst hmm
    have hnd := hq c mφ h₁ hb₁ hmφ (hc ▸ hφj _ ha) (hdφ ▸ hφj _ hb)
    have hθ : θφ = θψ := K.unique_nonDegenerate_map _ θφ ⟨_, hnd⟩ rfl θψ ⟨_, hnd⟩ e
    have := congrArg (fun θ : ⦋m⦌ ⟶ ⦋mφ⦌ ↦
      (θ.toOrderHom ⟨j + 1 - a, by change _ < m + 1; omega⟩ : ℕ)) hθ
    simp only [hθφv, hθψv] at this
    have e₁ : (⟨a + (j + 1 - a), by omega⟩ : Fin (T.dim + 1)) = ⟨j + 1, hk⟩ := Fin.ext (by
      simp only
      omega)
    rw [e₁] at this
    omega

end Uniqueness

/-! ### Descent along surjections -/

section Descent

variable {T₀ T₁ T₂ : NecklaceShape.{u}} {K : SSet.{u}}

theorem NecklaceVertexMap.apply_congr {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    {x y : ℕ} (hx : x < T.dim + 1) (hy : y < T.dim + 1) (h : x = y) :
    φ ⟨x, hx⟩ = φ ⟨y, hy⟩ := by
  subst h
  rfl

/-- The vertices of a monotone map between two vertices with the same image have that image. -/
theorem NecklaceVertexMap.apply_eq_of_le_of_le {T T' : NecklaceShape.{u}}
    (φ : NecklaceVertexMap T T') {x y w : Fin (T.dim + 1)} (hxw : x ≤ w) (hwy : w ≤ y)
    (h : φ x = φ y) : φ w = φ x :=
  le_antisymm (h ▸ φ.monotone hwy) (φ.monotone hxw)

/-- **Single-bead descent on an edge** (the F1/F2 handoff by ochachacha on hub issue #1871, after
Dugger–Spivak Proposition 4.7(b)). Let `g : T₀ ⟶ T₁` and `h : T₀ ⟶ T₂` be surjective vertex maps,
with `h` sending joints to joints, and let `q₁ ∘ g = q₂ ∘ h` with `q₂` totally nondegenerate. If
`g` collapses an edge `[j, j + 1]`, then so does `h`.

On the bead `[a, a + m]` of the edge, the common image is `θ₁* y₁ = θ₂* y₂` for epimorphisms
`θ₁` and `θ₂` given by `g` and `h`, with `y₂` nondegenerate. Write `y₁ = τ* y` with `τ` an
epimorphism and `y` nondegenerate. By the uniqueness of the Eilenberg–Zilber decomposition,
`θ₂ = τ ∘ θ₁`, so `θ₂` collapses every edge that `θ₁` collapses. -/
theorem NecklaceVertexMap.apply_succ_eq_of_isTotallyNondegenerate (g : NecklaceVertexMap T₀ T₁)
    (h : NecklaceVertexMap T₀ T₂) (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hhj : ∀ p : Fin (T₀.dim + 1), IsNecklaceJoint T₀.beads p → IsNecklaceJoint T₂.beads (h p))
    (q₁ : (necklaceShape T₁).toSSet ⟶ K) (q₂ : (necklaceShape T₂).toSSet ⟶ K)
    (hq₂ : IsTotallyNondegenerate q₂)
    (hcomm : (NecklaceVertexMap.toHom g).hom ≫ q₁ = (NecklaceVertexMap.toHom h).hom ≫ q₂)
    (j : ℕ) (hj : j + 1 ≤ T₀.dim) (hgj : g ⟨j, by omega⟩ = g ⟨j + 1, by omega⟩) :
    h ⟨j, by omega⟩ = h ⟨j + 1, by omega⟩ := by
  obtain ⟨a, b, ha, hb, haj, hjb, hab⟩ :=
    exists_isNecklaceJoint_inNecklaceBead T₀.beads (i := j) (by change j < T₀.dim; omega)
  have hbN : b ≤ T₀.dim := hb.le_sum
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have hle (x y : ℕ) (hx : x < T₀.dim + 1) (hy : y < T₀.dim + 1) (hxy : x ≤ y) :
      (⟨x, hx⟩ : Fin (T₀.dim + 1)) ≤ ⟨y, hy⟩ :=
    Fin.mk_le_mk.2 hxy
  have hh₁ := h.monotone (hle a (a + m) (by omega) (by omega) (by omega))
  have hg₁ := g.monotone (hle a (a + m) (by omega) (by omega) (by omega))
  rw [Fin.le_def] at hh₁ hg₁
  obtain ⟨m₂, hd₂⟩ : ∃ m₂, (h ⟨a + m, by omega⟩ : ℕ) = (h ⟨a, by omega⟩ : ℕ) + m₂ :=
    ⟨_, (Nat.add_sub_cancel' hh₁).symm⟩
  obtain ⟨m₁, hd₁⟩ : ∃ m₁, (g ⟨a + m, by omega⟩ : ℕ) = (g ⟨a, by omega⟩ : ℕ) + m₁ :=
    ⟨_, (Nat.add_sub_cancel' hg₁).symm⟩
  rcases Nat.eq_zero_or_pos m₂ with hm₂ | hm₂
  · -- `h` collapses the whole bead.
    have e : h ⟨a, by omega⟩ = h ⟨a + m, by omega⟩ := Fin.ext (by omega)
    rw [h.apply_eq_of_le_of_le (hle a j (by omega) (by omega) (by omega))
        (hle j (a + m) (by omega) (by omega) (by omega)) e,
      h.apply_eq_of_le_of_le (hle a (j + 1) (by omega) (by omega) (by omega))
        (hle (j + 1) (a + m) (by omega) (by omega) (by omega)) e]
  obtain ⟨h₁, hb₁, θ₁, hθ₁, hθ₁v, e₁⟩ :=
    exists_epi_app_necklaceInterval g hg q₁ a m (by omega) hab _ m₁ rfl hd₁
  obtain ⟨h₂, hb₂, θ₂, hθ₂, hθ₂v, e₂⟩ :=
    exists_epi_app_necklaceInterval h hh q₂ a m (by omega) hab _ m₂ rfl hd₂
  rw [hcomm] at e₁
  have hnd := hq₂ _ m₂ h₂ hb₂ hm₂ (hhj _ ha) (hd₂ ▸ hhj _ hb)
  obtain ⟨m', τ, hτ, y, hy⟩ := K.exists_nonDegenerate
    (q₁.app _ (necklaceInterval T₁ _ m₁ h₁ hb₁))
  have e : (q₂.app _ (necklaceInterval T₂ _ m₂ h₂ hb₂) |> K.map θ₂.op) =
      K.map (θ₁ ≫ τ).op y := by
    rw [← e₂, e₁, hy, op_comp, Functor.map_comp_apply]
  have hm' : m₂ = m' := K.unique_nonDegenerate_dim _ θ₂ ⟨_, hnd⟩ rfl (θ₁ ≫ τ) y e
  subst hm'
  have hθ : θ₂ = θ₁ ≫ τ := K.unique_nonDegenerate_map _ θ₂ ⟨_, hnd⟩ rfl (θ₁ ≫ τ) y e
  have hθ₁j : θ₁.toOrderHom ⟨j - a, by change _ < m + 1; omega⟩ =
      θ₁.toOrderHom ⟨j + 1 - a, by change _ < m + 1; omega⟩ := by
    apply Fin.ext
    rw [hθ₁v, hθ₁v, g.apply_congr _ (by omega) (show a + (j - a) = j by omega),
      g.apply_congr _ (by omega) (show a + (j + 1 - a) = j + 1 by omega), hgj]
  have hθ₂j : θ₂.toOrderHom ⟨j - a, by change _ < m + 1; omega⟩ =
      θ₂.toOrderHom ⟨j + 1 - a, by change _ < m + 1; omega⟩ := by
    rw [hθ]
    exact congrArg τ.toOrderHom hθ₁j
  have := congrArg Fin.val hθ₂j
  rw [hθ₂v, hθ₂v, h.apply_congr _ (by omega) (show a + (j - a) = j by omega),
    h.apply_congr _ (by omega) (show a + (j + 1 - a) = j + 1 by omega)] at this
  have h₃ := h.monotone (hle a j (by omega) (by omega) (by omega))
  have h₄ := h.monotone (hle a (j + 1) (by omega) (by omega) (by omega))
  rw [Fin.le_def] at h₃ h₄
  exact Fin.ext (by omega)

/-- **Descent on vertices.** Under the hypotheses of
`NecklaceVertexMap.apply_succ_eq_of_isTotallyNondegenerate`, any two vertices with the same image
under `g` have the same image under `h`. -/
theorem NecklaceVertexMap.apply_eq_of_isTotallyNondegenerate (g : NecklaceVertexMap T₀ T₁)
    (h : NecklaceVertexMap T₀ T₂) (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hhj : ∀ p : Fin (T₀.dim + 1), IsNecklaceJoint T₀.beads p → IsNecklaceJoint T₂.beads (h p))
    (q₁ : (necklaceShape T₁).toSSet ⟶ K) (q₂ : (necklaceShape T₂).toSSet ⟶ K)
    (hq₂ : IsTotallyNondegenerate q₂)
    (hcomm : (NecklaceVertexMap.toHom g).hom ≫ q₁ = (NecklaceVertexMap.toHom h).hom ≫ q₂)
    {w w' : Fin (T₀.dim + 1)} (hw : g w = g w') : h w = h w' := by
  -- Reduce to `w ≤ w'` and induct on the distance.
  suffices H : ∀ (d x : ℕ) (hx : x + d < T₀.dim + 1),
      g ⟨x, by omega⟩ = g ⟨x + d, hx⟩ → h ⟨x, by omega⟩ = h ⟨x + d, hx⟩ by
    rcases le_total w w' with hle | hle
    · rw [Fin.le_def] at hle
      have := H (w' - w) w (by omega)
      rw [g.apply_congr _ w'.isLt (show (w : ℕ) + (w' - w) = w' by omega),
        h.apply_congr _ w'.isLt (show (w : ℕ) + (w' - w) = w' by omega)] at this
      exact this hw
    · rw [Fin.le_def] at hle
      have := H (w - w') w' (by omega)
      rw [g.apply_congr _ w.isLt (show (w' : ℕ) + (w - w') = w by omega),
        h.apply_congr _ w.isLt (show (w' : ℕ) + (w - w') = w by omega)] at this
      exact (this hw.symm).symm
  intro d
  induction d with
  | zero => intro x hx _; rfl
  | succ d ih =>
    intro x hx hgx
    have e₁ : g ⟨x, by omega⟩ = g ⟨x + 1, by omega⟩ :=
      (g.apply_eq_of_le_of_le (Fin.mk_le_mk.2 (Nat.le_succ x)) (Fin.mk_le_mk.2 (by omega))
        hgx).symm
    have e₂ := ih (x + 1) (by omega) (by
      rw [← e₁, hgx]
      exact g.apply_congr _ _ (by omega))
    rw [NecklaceVertexMap.apply_succ_eq_of_isTotallyNondegenerate g h hg hh hhj q₁ q₂ hq₂ hcomm x
      (by omega) e₁, e₂]
    exact h.apply_congr _ _ (by omega)

/-- **Every bead is hit by a bead.** Let `g : T₀ ⟶ T₁` be a vertex map that sends joints to
joints. For every bead `[c, c + m]` of `T₁`, or joint when `m = 0`, there is a bead or joint
`[a, a + m₀]` of `T₀` with `g a = c` and `g (a + m₀) = c + m`. Take for `a` the last joint of
`T₀` over `c`, and for `a + m₀` the next joint of `T₀`. No surjectivity is needed: every joint of
`T₁` is the image of a joint of `T₀` (`NecklaceVertexMap.exists_isNecklaceJoint_apply_eq`). -/
theorem NecklaceVertexMap.exists_inNecklaceBead_apply_eq (g : NecklaceVertexMap T₀ T₁)
    (hgj : ∀ p : Fin (T₀.dim + 1), IsNecklaceJoint T₀.beads p → IsNecklaceJoint T₁.beads (g p))
    (c m : ℕ) (hm : c + m ≤ T₁.dim) (hb : InNecklaceBead T₁.beads c (c + m))
    (hc : IsNecklaceJoint T₁.beads c) (hd : IsNecklaceJoint T₁.beads (c + m)) :
    ∃ (a m₀ : ℕ) (h : a + m₀ ≤ T₀.dim), InNecklaceBead T₀.beads a (a + m₀) ∧
      (g ⟨a, by omega⟩ : ℕ) = c ∧ (g ⟨a + m₀, by omega⟩ : ℕ) = c + m := by
  classical
  obtain ⟨p₀, hp₀, hgp₀⟩ := g.exists_isNecklaceJoint_apply_eq (p' := ⟨c, by omega⟩) hc
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact ⟨p₀, 0, by have := p₀.isLt; omega, inNecklaceBead_self _ _, congrArg Fin.val hgp₀,
      congrArg Fin.val ((g.apply_congr _ p₀.isLt (Nat.add_zero _)).trans hgp₀)⟩
  -- The last joint of `T₀` over `c`.
  let A : ℕ → Prop := fun p ↦ IsNecklaceJoint T₀.beads p ∧ ∃ hp : p < T₀.dim + 1,
    (g ⟨p, hp⟩ : ℕ) = c
  have hA₀ : A p₀ := ⟨hp₀, p₀.isLt, by rw [hgp₀]⟩
  let a := Nat.findGreatest A T₀.dim
  have hAa : A a := Nat.findGreatest_spec (P := A) (Nat.lt_succ_iff.1 p₀.isLt) hA₀
  obtain ⟨ha, haN, hga⟩ := hAa
  have hmax : ∀ p, p ≤ T₀.dim → A p → p ≤ a := fun p hp hAp ↦ Nat.le_findGreatest hp hAp
  -- `a` is not the last vertex.
  have haN' : a < T₀.dim := by
    by_contra hcon
    have : (⟨a, haN⟩ : Fin (T₀.dim + 1)) = Fin.last _ := Fin.ext (by simp; omega)
    rw [this, g.apply_last] at hga
    simp only [Fin.val_last] at hga
    omega
  -- The next joint of `T₀`.
  have hex : ∃ p, a < p ∧ IsNecklaceJoint T₀.beads p := ⟨T₀.dim, haN', isNecklaceJoint_sum _⟩
  let b := Nat.find hex
  obtain ⟨hab, hb₀⟩ : a < b ∧ IsNecklaceJoint T₀.beads b := Nat.find_spec hex
  have hbN : b ≤ T₀.dim := Nat.find_min' hex ⟨haN', isNecklaceJoint_sum _⟩
  have hbead : InNecklaceBead T₀.beads a b := fun p hp hlt ↦
    Nat.find_min hex hlt.2 ⟨hlt.1, hp⟩
  have hgb := g.inNecklaceBead (i := ⟨a, haN⟩) (j := ⟨b, by omega⟩) (Fin.mk_le_mk.2 hab.le)
    hbead
  have hgab := g.monotone (show (⟨a, haN⟩ : Fin (T₀.dim + 1)) ≤ ⟨b, by omega⟩ from
    Fin.mk_le_mk.2 hab.le)
  rw [Fin.le_def] at hgab
  simp only [hga] at hgb hgab
  -- `g b` is a joint after `c`, so it is `c + m`.
  have hne : c < (g ⟨b, by omega⟩ : ℕ) := by
    refine lt_of_le_of_ne hgab fun heq ↦ ?_
    have := hmax b hbN ⟨hb₀, by omega, heq.symm⟩
    omega
  have hgbj := hgj ⟨b, by omega⟩ hb₀
  have := eq_of_inNecklaceBead_of_lt hgbj hd hne (by omega) hgb hb
  refine ⟨a, b - a, by omega, by rwa [Nat.add_sub_cancel' hab.le], hga, ?_⟩
  rw [g.apply_congr _ (by omega) (show a + (b - a) = b by omega)]
  exact this

/-- **Dugger–Spivak Proposition 4.7(b), on vertex maps.** Let `g : T₀ ⟶ T₁` and `h : T₀ ⟶ T₂` be
surjective on vertices and send joints to joints, and let `q₁ ∘ g = q₂ ∘ h` with `q₂` totally
nondegenerate. Then there is a vertex map `l : T₁ ⟶ T₂` with `l ∘ g = h` and `q₂ ∘ l = q₁`.

By descent on vertices, `l(g w) = h w` is well defined. It is monotone, and it sends beads into
beads. A joint of `T₂` strictly inside the image of a bead of `T₁` would be the image of a joint
`p` of `T₀` under `h`. Then `g p` is a joint of `T₁` at an end of the bead, so `h p` is the image
of that end. The equation `q₂ ∘ l = q₁` is checked on the beads of `T₁`. Each is the image under
`g` of a bead of `T₀` by an epimorphism of simplices, and these induce injective maps of
simplices. -/
theorem NecklaceVertexMap.exists_comp_eq_of_isTotallyNondegenerate (g : NecklaceVertexMap T₀ T₁)
    (h : NecklaceVertexMap T₀ T₂) (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hgj : ∀ p : Fin (T₀.dim + 1), IsNecklaceJoint T₀.beads p → IsNecklaceJoint T₁.beads (g p))
    (hhj : ∀ p : Fin (T₀.dim + 1), IsNecklaceJoint T₀.beads p → IsNecklaceJoint T₂.beads (h p))
    (q₁ : (necklaceShape T₁).toSSet ⟶ K) (q₂ : (necklaceShape T₂).toSSet ⟶ K)
    (hq₂ : IsTotallyNondegenerate q₂)
    (hcomm : (NecklaceVertexMap.toHom g).hom ≫ q₁ = (NecklaceVertexMap.toHom h).hom ≫ q₂) :
    ∃ l : NecklaceVertexMap T₁ T₂, l.comp g = h ∧ (NecklaceVertexMap.toHom l).hom ≫ q₂ = q₁ := by
  let s := Function.surjInv hg
  have hs (y : Fin (T₁.dim + 1)) : g (s y) = y := Function.surjInv_eq hg y
  have hker {w w' : Fin (T₀.dim + 1)} (hw : g w = g w') : h w = h w' :=
    NecklaceVertexMap.apply_eq_of_isTotallyNondegenerate g h hg hh hhj q₁ q₂ hq₂ hcomm hw
  have hmono : Monotone fun y ↦ h (s y) := fun y y' hyy' ↦ by
    rcases hyy'.lt_or_eq with hlt | heq
    · refine h.monotone (le_of_lt (lt_of_not_ge fun hle ↦ ?_))
      have := g.monotone hle
      rw [hs, hs] at this
      exact absurd hlt (not_lt.2 this)
    · rw [heq]
  let l : NecklaceVertexMap T₁ T₂ :=
    { toOrderHom := ⟨fun y ↦ h (s y), hmono⟩
      map_zero := (hker ((hs 0).trans g.apply_zero.symm)).trans h.apply_zero
      map_last := (hker ((hs _).trans g.apply_last.symm)).trans h.apply_last
      map_bead := fun y y' _ hb q hq hlt ↦ by
        change (h (s y) : ℕ) < q ∧ q < (h (s y') : ℕ) at hlt
        obtain ⟨p, hp, hpq⟩ := h.exists_isNecklaceJoint_apply_eq
          (p' := ⟨q, by have := (h (s y')).isLt; omega⟩) hq
        have hpq' : (h p : ℕ) = q := congrArg Fin.val hpq
        have h₁ : s y < p := lt_of_not_ge fun hle ↦ by
          have := h.monotone hle
          rw [Fin.le_def] at this
          omega
        have h₂ : p < s y' := lt_of_not_ge fun hle ↦ by
          have := h.monotone hle
          rw [Fin.le_def] at this
          omega
        have hg₁ := g.monotone h₁.le
        have hg₂ := g.monotone h₂.le
        rw [hs] at hg₁ hg₂
        rw [Fin.le_def] at hg₁ hg₂
        rcases hb.eq_or_eq_of_isNecklaceJoint (hgj p hp) hg₁ hg₂ with he | he
        · have := hker (show g (s y) = g p by rw [hs]; exact Fin.ext he.symm)
          rw [this] at hlt
          omega
        · have := hker (show g (s y') = g p by rw [hs]; exact Fin.ext he.symm)
          rw [this] at hlt
          omega }
  have hlg : l.comp g = h := NecklaceVertexMap.ext fun w ↦ hker (hs (g w))
  refine ⟨l, hlg, ?_⟩
  have hcomm' : (NecklaceVertexMap.toHom g).hom ≫ (NecklaceVertexMap.toHom l).hom ≫ q₂ =
      (NecklaceVertexMap.toHom g).hom ≫ q₁ := by
    rw [hcomm, ← Category.assoc, ← DoublyPointedSSet.comp_hom, ← NecklaceVertexMap.toHom_comp,
      hlg]
  refine necklace_hom_ext fun c m hm hb hc hd _ ↦ ?_
  obtain ⟨a, m₀, ham, hab, hga, hgd⟩ := g.exists_inNecklaceBead_apply_eq hgj c m hm hb hc hd
  obtain ⟨_, _, θ, hθ, hθv, e⟩ := exists_epi_app_necklaceInterval g hg
    ((NecklaceVertexMap.toHom l).hom ≫ q₂) a m₀ ham hab c m hga hgd
  obtain ⟨_, _, θ', _, hθ'v, e'⟩ := exists_epi_app_necklaceInterval g hg q₁ a m₀ ham hab c m
    hga hgd
  have hθθ' : θ = θ' := by
    ext i : 3
    exact Fin.ext ((hθv i).trans (hθ'v i).symm)
  subst hθθ'
  rw [hcomm'] at e
  exact map_op_injective_of_epi K θ (e.symm.trans e')

end Descent

/-! ### Collapsing a degenerate bead -/

section Collapse

open NecklaceShape

/-- A bead `[c, c + m]` between two joints splits the list of bead dimensions as
`L₁ ++ m :: L₂` with `L₁` summing to `c`. -/
theorem exists_eq_append_cons_of_inNecklaceBead {L : List ℕ} (hL : ∀ k ∈ L, 0 < k) {c m : ℕ}
    (hm : 0 < m) (hc : IsNecklaceJoint L c) (hd : IsNecklaceJoint L (c + m))
    (hb : InNecklaceBead L c (c + m)) :
    ∃ L₁ L₂, L = L₁ ++ m :: L₂ ∧ L₁.sum = c := by
  induction L generalizing c with
  | nil =>
    rw [isNecklaceJoint_nil] at hd
    omega
  | cons k L ih =>
    have hk : IsNecklaceJoint (k :: L) k := by
      simpa using isNecklaceJoint_cons_add k (isNecklaceJoint_zero L)
    have hk₀ : 0 < k := hL k List.mem_cons_self
    rcases hc with rfl | ⟨hkc, hc⟩
    · -- The bead starts at `0`, so it is the first bead.
      rcases hd with hd | ⟨hkm, -⟩
      · exact absurd hd (by omega)
      have : k = m := by
        by_contra hne
        exact hb k hk ⟨by omega, by omega⟩
      subst this
      exact ⟨[], L, rfl, rfl⟩
    · rcases hd with hd | ⟨-, hd⟩
      · omega
      rcases (inNecklaceBead_cons_iff k L c (c + m)).1 hb with h | ⟨-, hb'⟩
      · omega
      obtain ⟨L₁, L₂, hL, hs⟩ := ih (fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)) (c := c - k) hc
        (by rwa [show c - k + m = c + m - k by omega])
        (by rwa [show c - k + m = c + m - k by omega])
      exact ⟨k :: L₁, L₂, by rw [hL]; rfl, by rw [List.sum_cons, hs]; omega⟩

variable {P : DoublyPointedSSet.{u}}

/-- The bead `B` of `T₁ ∨ B ∨ T₂`, as a simplex, is the interval of `T₁ ∨ B ∨ T₂` that starts at
the last vertex of `T₁`. -/
theorem wedgeInr_app_wedgeInl_app_necklaceInterval (T₁ B T₂ : NecklaceShape.{u})
    (h : 0 + B.dim ≤ B.dim) (hb : InNecklaceBead B.beads 0 (0 + B.dim))
    (h' : T₁.dim + B.dim ≤ (T₁.append (B.append T₂)).dim)
    (hb' : InNecklaceBead (T₁.append (B.append T₂)).beads T₁.dim (T₁.dim + B.dim)) :
    (wedgeInr T₁ (B.append T₂)).app _ ((wedgeInl B T₂).app _ (necklaceInterval B 0 B.dim h hb)) =
      necklaceInterval (T₁.append (B.append T₂)) T₁.dim B.dim h' hb' := by
  apply Subtype.ext
  apply stdSimplex.ext
  intro i
  apply Fin.ext
  change ((stdSimplex.map (subinterval (n := (T₁.beads ++ (B.beads ++ T₂.beads)).sum)
    T₁.beads.sum (B.beads ++ T₂.beads).sum (by simp))).app _
      ((stdSimplex.map (subinterval (n := (B.beads ++ T₂.beads).sum) 0 B.beads.sum
        (by simp))).app _ (stdSimplex.objEquiv.symm (subinterval 0 B.dim h))) i : ℕ) =
    ((stdSimplex.objEquiv.symm (subinterval T₁.dim B.dim h') :
      (Δ[(T₁.append (B.append T₂)).dim] : SSet.{u}) _⦋B.dim⦌) i : ℕ)
  rw [stdSimplex_map_subinterval_app_apply, stdSimplex_map_subinterval_app_apply,
    stdSimplex.objEquiv_symm_apply, stdSimplex.objEquiv_symm_apply, subinterval_apply,
    subinterval_apply]
  simp

/-- **Replacing the middle part of a wedge.** Let `p` be a map `T₁ ∨ B ∨ T₂ ⟶ P` whose
restriction to `B` factors as `q₀ ∘ β` for a map of necklaces `β : B ⟶ B'`. Then `p` factors
through `id ∨ β ∨ id : T₁ ∨ B ∨ T₂ ⟶ T₁ ∨ B' ∨ T₂`. The factorization is glued from the
restrictions of `p` to `T₁` and `T₂` and from `q₀`. -/
theorem exists_comp_wedgeMap_eq {T₁ B B' T₂ : NecklaceShape.{u}}
    (p : necklaceShape (T₁.append (B.append T₂)) ⟶ P) (β : necklaceShape B ⟶ necklaceShape B')
    (q₀ : (necklaceShape B').toSSet ⟶ P.toSSet)
    (hq : β.hom ≫ q₀ = wedgeInl B T₂ ≫ wedgeInr T₁ (B.append T₂) ≫ p.hom) :
    ∃ p' : necklaceShape (T₁.append (B'.append T₂)) ⟶ P,
      wedgeMap (𝟙 (necklaceShape T₁)) (wedgeMap β (𝟙 (necklaceShape T₂))) ≫ p' = p := by
  let v₁ := p.hom.app _ ((wedgeInr T₁ (B.append T₂)).app _ (necklaceShape (B.append T₂)).src)
  let v₂ := p.hom.app _ ((wedgeInr T₁ (B.append T₂)).app _
    ((wedgeInr B T₂).app _ (necklaceShape T₂).src))
  let p₁ : necklaceShape T₁ ⟶ ⟨P.toSSet, P.src, v₁⟩ :=
    DoublyPointedSSet.homMk (wedgeInl T₁ (B.append T₂) ≫ p.hom)
      (by rw [NatTrans.comp_app_apply, wedgeInl_app_src, p.map_src])
      (by rw [NatTrans.comp_app_apply, wedgeInl_app_tgt])
  have hq' (x : (necklaceShape B).toSSet _⦋0⦌) : q₀.app _ (β.hom.app _ x) =
      p.hom.app _ ((wedgeInr T₁ (B.append T₂)).app _ ((wedgeInl B T₂).app _ x)) :=
    congr($hq |>.app _ x)
  let q : necklaceShape B' ⟶ ⟨P.toSSet, v₁, v₂⟩ :=
    DoublyPointedSSet.homMk q₀
      (by rw [← β.map_src, hq', wedgeInl_app_src])
      (by rw [← β.map_tgt, hq', wedgeInl_app_tgt])
  let p₂ : necklaceShape T₂ ⟶ ⟨P.toSSet, v₂, P.tgt⟩ :=
    DoublyPointedSSet.homMk (wedgeInr B T₂ ≫ wedgeInr T₁ (B.append T₂) ≫ p.hom)
      (by rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply])
      (by rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, wedgeInr_app_tgt,
        wedgeInr_app_tgt, p.map_tgt])
  refine ⟨wedgeDesc p₁ (wedgeDesc q p₂), ?_⟩
  rw [wedgeMap_wedgeDesc, wedgeMap_wedgeDesc]
  refine (eq_wedgeDesc (φ := p) ?_ ?_).symm
  · rw [DoublyPointedSSet.comp_hom, DoublyPointedSSet.id_hom, Category.id_comp]
  · refine wedge_hom_ext ?_ ?_
    · rw [wedgeInl_wedgeDesc_hom, DoublyPointedSSet.comp_hom, ← hq]
    · rw [wedgeInr_wedgeDesc_hom, DoublyPointedSSet.comp_hom, DoublyPointedSSet.id_hom,
        Category.id_comp]

/-- An epimorphism of simplices preserves the first vertex. -/
theorem epi_toOrderHom_zero {n m : ℕ} (σ : ⦋n⦌ ⟶ ⦋m⦌) [Epi σ] : σ.toOrderHom 0 = 0 := by
  obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := σ)).1 inferInstance
    (0 : Fin (m + 1))
  exact le_antisymm (hi ▸ σ.toOrderHom.monotone (Fin.zero_le i)) (Fin.zero_le _)

/-- An epimorphism of simplices preserves the last vertex. -/
theorem epi_toOrderHom_last {n m : ℕ} (σ : ⦋n⦌ ⟶ ⦋m⦌) [Epi σ] :
    σ.toOrderHom (Fin.last n) = Fin.last m := by
  obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := σ)).1 inferInstance (Fin.last m)
  exact le_antisymm (Fin.le_last _) (hi ▸ σ.toOrderHom.monotone (Fin.le_last i))

/-- The joints of a single bead `Δ[n]` are its two ends. -/
theorem isNecklaceJoint_singleton_iff (n p : ℕ) :
    IsNecklaceJoint [n] p ↔ p = 0 ∨ p = n := by
  rw [isNecklaceJoint_cons, isNecklaceJoint_nil]
  omega

/-- **Maps out of a single bead through a degeneracy.** Let `β` be a vertex map out of the single
bead `Δ[n]` given by `σ : ⦋n⦌ ⟶ ⦋B'.dim⦌`, and let `f` send the bead to the degeneracy `σ* y`.
Then `f` factors through `β`, followed by the map from `B'` to its simplex and by `y`. -/
theorem toHom_hom_comp_yonedaEquiv_symm {K : SSet.{u}} (n : ℕ) (hn : 0 < n) {B' : NecklaceShape.{u}}
    (β : NecklaceVertexMap (bead n hn) B') (σ : ⦋n⦌ ⟶ ⦋B'.dim⦌)
    (hβ : ∀ i, β i = σ.toOrderHom i) (y : K _⦋B'.dim⦌)
    (f : (necklaceShape (bead n hn)).toSSet ⟶ K)
    (hf : f.app _ (necklaceInterval (bead n hn) 0 n (by change 0 + n ≤ [n].sum; simp)
      (inNecklaceBead_singleton _ _ _ (by simp))) = K.map σ.op y) :
    (NecklaceVertexMap.toHom β).hom ≫ (necklaceSubcomplex B'.beads).ι ≫ yonedaEquiv.symm y =
      f := by
  refine necklace_hom_ext fun c m hm hb hc hd hpos ↦ ?_
  have hdim : (bead n hn).dim = n := by change [n].sum = n; simp
  have hm' : 0 < m := hpos (by omega)
  change IsNecklaceJoint [n] c at hc
  change IsNecklaceJoint [n] (c + m) at hd
  rw [isNecklaceJoint_singleton_iff] at hc hd
  obtain rfl : c = 0 := by omega
  obtain rfl : m = n := by omega
  rw [hf, NatTrans.comp_app_apply, NatTrans.comp_app_apply, necklaceInterval_eq_necklaceSimplex,
    toHom_app_necklaceSimplex _ _ _ (by
      rw [subinterval_comp_mkHom_apply, subinterval_comp_mkHom_apply]
      exact β.inNecklaceBead (Fin.mk_le_mk.2 (by simp)) (by simpa using hb))]
  change (yonedaEquiv.symm y).app _ (stdSimplex.objEquiv.symm _) = _
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  have hg : subinterval 0 m hm ≫ SimplexCategory.mkHom β.toOrderHom = σ := by
    ext i : 3
    rw [subinterval_comp_mkHom_apply]
    exact (congrArg β (Fin.ext (by simp))).trans (hβ i)
  rw [hg]

/-- **Collapsing a degenerate bead** (the normalization step of Dugger–Spivak, before
Proposition 4.7). Let `p : T ⟶ P` send a bead `[c, c + n]` of `T` to a degenerate simplex
`σ* y`, with `σ : ⦋n⦌ ⟶ ⦋m⦌` an epimorphism and `m < n`. Write `T = T₁ ∨ Δ[n] ∨ T₂`. Then `p`
factors through `T₁ ∨ Δ[m] ∨ T₂`, with the point in place of `Δ[0]`, by the map of necklaces that
is `σ` on the bead. The new necklace has smaller dimension. -/
theorem exists_comp_eq_of_degenerate {T : NecklaceShape.{u}} (p : necklaceShape T ⟶ P)
    (c n : ℕ) (hn : 0 < n) (hcn : c + n ≤ T.dim) (hb : InNecklaceBead T.beads c (c + n))
    (hc : IsNecklaceJoint T.beads c) (hd : IsNecklaceJoint T.beads (c + n))
    (hdeg : p.hom.app _ (necklaceInterval T c n hcn hb) ∈ P.toSSet.degenerate n) :
    ∃ (T' : NecklaceShape.{u}) (κ : necklaceShape T ⟶ necklaceShape T')
      (p' : necklaceShape T' ⟶ P), κ ≫ p' = p ∧ T'.dim < T.dim := by
  obtain ⟨L₁, L₂, hL, hsum⟩ := exists_eq_append_cons_of_inNecklaceBead T.pos hn hc hd hb
  have h₁ : ∀ k ∈ L₁, 0 < k := fun k hk ↦ T.pos k (hL ▸ List.mem_append_left _ hk)
  have h₂ : ∀ k ∈ L₂, 0 < k := fun k hk ↦
    T.pos k (hL ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hk))
  obtain rfl : T = (⟨L₁, h₁⟩ : NecklaceShape.{u}).append ((bead n hn).append ⟨L₂, h₂⟩) :=
    NecklaceShape.ext hL
  subst hsum
  have hB : (bead n hn).dim = n := by change [n].sum = n; simp
  have e := wedgeInr_app_wedgeInl_app_necklaceInterval ⟨L₁, h₁⟩ (bead n hn) ⟨L₂, h₂⟩
    (by omega) (inNecklaceBead_singleton _ _ _ (by change 0 + n ≤ [n].sum; simp))
    (by rw [hB]; exact hcn) (by rw [hB]; exact hb)
  have e' : (wedgeInr _ _).app _ ((wedgeInl (bead n hn) ⟨L₂, h₂⟩).app _
      (necklaceInterval (bead n hn) 0 n (by change 0 + n ≤ [n].sum; simp)
        (inNecklaceBead_singleton _ _ _ (by simp)))) = necklaceInterval _ L₁.sum n hcn hb := e
  rw [← e', ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, mem_degenerate_iff] at hdeg
  obtain ⟨m, hmn, σ, hσ, y, hy⟩ := hdeg
  have hdim (B' : NecklaceShape.{u}) (hB' : B'.dim = m) :
      ((⟨L₁, h₁⟩ : NecklaceShape.{u}).append (B'.append ⟨L₂, h₂⟩)).dim <
        ((⟨L₁, h₁⟩ : NecklaceShape.{u}).append ((bead n hn).append ⟨L₂, h₂⟩)).dim := by
    simp only [dim_append, hB, hB']
    omega
  rcases m with _ | k
  · -- The bead collapses to a point.
    let β : NecklaceVertexMap (bead n hn) nil :=
      ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩, rfl, rfl, fun _ _ _ _ ↦ inNecklaceBead_nil _ _⟩
    obtain ⟨p', hp'⟩ := exists_comp_wedgeMap_eq p (NecklaceVertexMap.toHom β)
      ((necklaceSubcomplex nil.beads).ι ≫ yonedaEquiv.symm y)
      (toHom_hom_comp_yonedaEquiv_symm n hn β σ
        (fun i ↦ Fin.ext (Nat.lt_one_iff.1 (σ.toOrderHom i).isLt).symm) y _ hy.symm)
    exact ⟨_, _, p', hp', hdim nil rfl⟩
  · -- The bead collapses onto `Δ[k + 1]`.
    let β : NecklaceVertexMap (bead n hn) (bead (k + 1) k.succ_pos) :=
      NecklaceVertexMap.toBead (k + 1) k.succ_pos σ.toOrderHom (epi_toOrderHom_zero σ)
        (epi_toOrderHom_last σ)
    obtain ⟨p', hp'⟩ := exists_comp_wedgeMap_eq p (NecklaceVertexMap.toHom β)
      ((necklaceSubcomplex (bead (k + 1) k.succ_pos).beads).ι ≫ yonedaEquiv.symm y)
      (toHom_hom_comp_yonedaEquiv_symm n hn β σ (fun _ ↦ rfl) y _ hy.symm)
    exact ⟨_, _, p', hp', hdim _ (by change [k + 1].sum = k + 1; simp)⟩

end Collapse

/-! ### Morphisms of flanked flags -/

namespace FlaggedNecklace

variable {r : ℕ} {X Y : FlaggedNecklace.{u} r}

/-- A morphism of flanked flags is surjective on vertices: it takes the last level, all vertices
of `X`, onto all vertices of `Y`. -/
theorem surjective_vertexMap_of_isFlanked (hX : X.IsFlanked) (hY : Y.IsFlanked) (φ : X ⟶ Y) :
    Function.Surjective φ.vertexMap := by
  intro y
  have := congrArg JointSets.carrier (φ.map_flag (Fin.last r))
  rw [hX.2, hY.2, jointSetsMap_carrier, JointSets.carrier_top, JointSets.carrier_top] at this
  obtain ⟨x, -, hx⟩ := this.symm ▸ Set.mem_univ y
  exact ⟨x, hx⟩

/-- A morphism of flanked flags sends joints to joints: it takes the first level, the joints of
`X`, onto the joints of `Y`. -/
theorem isNecklaceJoint_vertexMap_of_isFlanked (hX : X.IsFlanked) (hY : Y.IsFlanked)
    (φ : X ⟶ Y) (p : Fin (X.shape.dim + 1)) (hp : IsNecklaceJoint X.shape.beads p) :
    IsNecklaceJoint Y.shape.beads (φ.vertexMap p) := by
  have := congrArg JointSets.carrier (φ.map_flag 0)
  rw [hX.1, hY.1, jointSetsMap_carrier] at this
  have hmem : φ.vertexMap p ∈ (⊥ : JointSets Y.shape).carrier :=
    this ▸ Set.mem_image_of_mem _ hp
  exact hmem

end FlaggedNecklace

namespace FlaggedOver

variable {P : DoublyPointedSSet.{u}} {r : ℕ} {z : (realizedHomFunctor.obj P) _⦋r⦌}

theorem toHom_hom_comp_arrow_hom {X Y : FlaggedOver P r z} (f : X ⟶ Y) :
    (NecklaceVertexMap.toHom f.hom.vertexMap).hom ≫ Y.arrow.hom = X.arrow.hom :=
  congrArg DoublyPointedSSet.Hom.hom f.w

/-- **Dugger–Spivak Proposition 4.7(a) over `P`.** There is at most one morphism from a flanked
object to a flanked object whose map to `P` is totally nondegenerate. -/
theorem hom_ext_of_isTotallyNondegenerate {X Y : FlaggedOver P r z} (hX : X.flagged.IsFlanked)
    (hY : Y.flagged.IsFlanked) (hnd : IsTotallyNondegenerate Y.arrow.hom) (f g : X ⟶ Y) :
    f = g :=
  hom_ext (FlaggedNecklace.hom_ext fun k ↦ DFunLike.congr_fun
    (NecklaceVertexMap.eq_of_isTotallyNondegenerate f.hom.vertexMap g.hom.vertexMap
      (FlaggedNecklace.surjective_vertexMap_of_isFlanked hX hY f.hom)
      (FlaggedNecklace.surjective_vertexMap_of_isFlanked hX hY g.hom)
      (FlaggedNecklace.isNecklaceJoint_vertexMap_of_isFlanked hX hY f.hom)
      (FlaggedNecklace.isNecklaceJoint_vertexMap_of_isFlanked hX hY g.hom)
      Y.arrow.hom hnd ((toHom_hom_comp_arrow_hom f).trans (toHom_hom_comp_arrow_hom g).symm)) k)

/-- **Dugger–Spivak Proposition 4.7(b) over `P`.** Let `W`, `Y` and `t` be flanked, with the map
of `t` to `P` totally nondegenerate. Then a morphism `W ⟶ t` descends along every morphism
`W ⟶ Y`: there is a morphism `Y ⟶ t`. -/
theorem nonempty_hom_of_isTotallyNondegenerate {W Y t : FlaggedOver P r z}
    (hW : W.flagged.IsFlanked) (hY : Y.flagged.IsFlanked) (ht : t.flagged.IsFlanked)
    (hnd : IsTotallyNondegenerate t.arrow.hom) (g : W ⟶ Y) (h : W ⟶ t) : Nonempty (Y ⟶ t) := by
  obtain ⟨l, hlg, hl⟩ := NecklaceVertexMap.exists_comp_eq_of_isTotallyNondegenerate
    g.hom.vertexMap h.hom.vertexMap
    (FlaggedNecklace.surjective_vertexMap_of_isFlanked hW hY g.hom)
    (FlaggedNecklace.surjective_vertexMap_of_isFlanked hW ht h.hom)
    (FlaggedNecklace.isNecklaceJoint_vertexMap_of_isFlanked hW hY g.hom)
    (FlaggedNecklace.isNecklaceJoint_vertexMap_of_isFlanked hW ht h.hom)
    Y.arrow.hom t.arrow.hom hnd
    ((toHom_hom_comp_arrow_hom g).trans (toHom_hom_comp_arrow_hom h).symm)
  refine ⟨⟨⟨l, fun i ↦ ?_⟩, DoublyPointedSSet.hom_ext hl⟩⟩
  rw [← g.hom.map_flag i, ← h.hom.map_flag i, ← hlg, jointSetsMap_comp]
  rfl

end FlaggedOver

/-! ### The terminal object of the flanked part -/

/-- The sub-necklace on a joint set has at most the dimension of the necklace. -/
theorem JointSets.subdim_le {T : NecklaceShape.{u}} (S : JointSets T) : S.subdim ≤ T.dim := by
  have h₁ := S.card_vertices
  have h₂ := Finset.card_le_univ S.vertices
  rw [Fintype.card_fin] at h₂
  omega

/-- The flankification has at most the dimension of the necklace. -/
theorem FlaggedNecklace.dim_flankification_le {r : ℕ} (X : FlaggedNecklace.{u} r) :
    X.flankification.shape.dim ≤ X.shape.dim := by
  rw [FlaggedNecklace.flankification_shape, dim_subnecklace]
  exact JointSets.subdim_le _

namespace FlaggedOver

variable {P : DoublyPointedSSet.{u}} {r : ℕ} {z : (realizedHomFunctor.obj P) _⦋r⦌}

/-- **A degenerate bead can be collapsed within the strict fibre.** If the map to `P` of a
flagged necklace over `P` is not totally nondegenerate, then some flagged necklace over `P`
representing the same simplex has smaller dimension. It is the collapse of a degenerate bead
(`exists_comp_eq_of_degenerate`), with the image flag. -/
theorem exists_dim_lt_of_not_isTotallyNondegenerate (X : FlaggedOver P r z)
    (h : ¬ IsTotallyNondegenerate X.arrow.hom) :
    ∃ X' : FlaggedOver P r z, X'.flagged.shape.dim < X.flagged.shape.dim := by
  simp only [IsTotallyNondegenerate, not_forall] at h
  obtain ⟨c, m, hm, hb, hpos, hc, hd, hdeg⟩ := h
  rw [← mem_degenerate_iff_notMem_nonDegenerate] at hdeg
  obtain ⟨T', κ, p', hκ, hdim⟩ :=
    exists_comp_eq_of_degenerate X.arrow c m hpos hm hb hc hd hdeg
  let Y : FlaggedNecklace.{u} r :=
    ⟨T', (jointSetsMap (NecklaceVertexMap.ofHom κ)).comp X.flagged.flag⟩
  let φ : X.flagged ⟶ Y := ⟨NecklaceVertexMap.ofHom κ, fun _ ↦ rfl⟩
  have h₁ := FlaggedNecklace.realizedHomFunctor_map_app_realizedSimplex φ
  rw [NecklaceVertexMap.toHom_ofHom] at h₁
  refine ⟨⟨Y, p', ?_⟩, hdim⟩
  refine (congrArg ((realizedHomFunctor.map p').app _) h₁.symm).trans
    ((realizedHomFunctor_map_comp_app_apply κ p' _).symm.trans ?_)
  rw [hκ]
  exact X.realizes

/-- **Every flanked object maps to a totally nondegenerate flanked object** (Dugger–Spivak, proof
of Corollary 4.8). Let `t` be flanked with a totally nondegenerate map to `P`. The property "the
flankification of `X` maps to `t`" holds for `t`. It is transported backwards along each morphism
by composition, and forwards by Proposition 4.7(b) applied to the flankifications. The category
of flagged necklaces over `P` representing `z` is connected, so the property holds for every
object. -/
theorem nonempty_hom_of_isTotallyNondegenerate_of_isFlanked {t : FlaggedOver P r z}
    (ht : t.flagged.IsFlanked) (hnd : IsTotallyNondegenerate t.arrow.hom) {Y : FlaggedOver P r z}
    (hY : Y.flagged.IsFlanked) : Nonempty (Y ⟶ t) := by
  have := FlaggedOver.isConnected P z
  obtain ⟨u⟩ := isPreconnected_induction (fun X : FlaggedOver P r z ↦ X.flankification ⟶ t)
    (fun f u ↦ Classical.choice (nonempty_hom_of_isTotallyNondegenerate
      (isFlanked_flankification _) (isFlanked_flankification _) ht hnd (flankificationMap f) u))
    (fun f v ↦ flankificationMap f ≫ v) (j₀ := t) t.flankificationι Y
  exact ⟨liftOfIsFlanked hY (𝟙 Y) ≫ u⟩

/-- **A totally nondegenerate flanked object is terminal in the flanked part** (Dugger–Spivak,
Corollary 4.8 and the proof of Proposition 4.10). Maps to it exist by
`nonempty_hom_of_isTotallyNondegenerate_of_isFlanked` and are unique by Proposition 4.7(a). -/
def isTerminalOfIsTotallyNondegenerate {t : (flanked P r z).FullSubcategory}
    (hnd : IsTotallyNondegenerate t.obj.arrow.hom) : IsTerminal t :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ ObjectProperty.homMk (Classical.choice
      (nonempty_hom_of_isTotallyNondegenerate_of_isFlanked t.property hnd Y.property)))
    fun Y _ ↦ ObjectProperty.hom_ext _
      (hom_ext_of_isTotallyNondegenerate Y.property t.property hnd _ _)

variable (P r z) in
/-- Every represented simplex has a flanked representative whose beads all
map to nondegenerate simplices. A flanked representative of smallest
dimension has this property by the bead collapse theorem. -/
theorem exists_isFlanked_isTotallyNondegenerate :
    ∃ t : FlaggedOver P r z, t.flagged.IsFlanked ∧ IsTotallyNondegenerate t.arrow.hom := by
  classical
  have := FlaggedOver.isConnected P z
  obtain ⟨X₀⟩ : Nonempty (FlaggedOver P r z) := IsConnected.is_nonempty
  have hex : ∃ n, ∃ X : FlaggedOver P r z, X.flagged.IsFlanked ∧ X.flagged.shape.dim = n :=
    ⟨_, X₀.flankification, X₀.isFlanked_flankification, rfl⟩
  obtain ⟨t, ht, htd⟩ := Nat.find_spec hex
  -- `t` is totally nondegenerate.
  have hnd : IsTotallyNondegenerate t.arrow.hom := by
    by_contra hnd
    obtain ⟨X', hX'⟩ := exists_dim_lt_of_not_isTotallyNondegenerate t hnd
    refine Nat.find_min hex (m := X'.flankification.flagged.shape.dim) ?_
      ⟨X'.flankification, X'.isFlanked_flankification, rfl⟩
    have := X'.flagged.dim_flankification_le
    change X'.flagged.flankification.shape.dim < _
    omega
  exact ⟨t, ht, hnd⟩

variable (P r z) in
/-- The flanked part of the strict fibre has a terminal object, given by a
totally nondegenerate flanked representative. -/
theorem exists_isTerminal_flanked :
    ∃ t : (flanked P r z).FullSubcategory, Nonempty (IsTerminal t) := by
  obtain ⟨t, ht, hnd⟩ := exists_isFlanked_isTotallyNondegenerate P r z
  exact ⟨⟨t, ht⟩, ⟨isTerminalOfIsTotallyNondegenerate (t := ⟨t, ht⟩) hnd⟩⟩

variable (P r z) in
/-- **The category of flagged necklaces over `P` representing `z` has a weakly contractible
nerve** (the component form of Dugger–Spivak Proposition 4.10). -/
theorem isWeaklyContractible_nerve : IsWeaklyContractible (nerve (FlaggedOver P r z)) := by
  obtain ⟨t, ⟨ht⟩⟩ := exists_isTerminal_flanked P r z
  exact isWeaklyContractible_nerve_of_flanked (isWeaklyContractible_nerve_of_isTerminal ht)

end FlaggedOver

private theorem totallyNondegenerate_comp_mono {T : NecklaceShape.{u}} {K L : SSet.{u}}
    {a : (necklaceShape T).toSSet ⟶ K} (ha : IsTotallyNondegenerate a) (f : K ⟶ L) [Mono f] :
    IsTotallyNondegenerate (a ≫ f) := by
  intro c m hm hb hp hl hr
  exact (nonDegenerate_iff_of_mono f _).2 (ha c m hm hb hp hl hr)

/-- Postcomposition with a monomorphism of doubly pointed simplicial sets is
injective on the simplices of the coherent Hom at the given endpoint pair.
Using the normal forms of Dugger–Spivak, Corollary 4.8, compare the flanked,
totally nondegenerate representatives of two simplices with the same image
in the common target strict fibre. The monomorphism cancels on the
underlying necklace maps. -/
theorem DoublyPointedSSet.mono_realizedHomFunctor_map {P Q : DoublyPointedSSet.{u}}
    (f : P ⟶ Q) [Mono f.hom] : Mono (realizedHomFunctor.map f) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨r⟩⟩
  apply (mono_iff_injective _).2
  intro x y e
  obtain ⟨X, hX, _⟩ := FlaggedOver.exists_isFlanked_isTotallyNondegenerate P r x
  obtain ⟨Y, hY, hndY⟩ := FlaggedOver.exists_isFlanked_isTotallyNondegenerate P r y
  let X' : FlaggedOver Q r ((realizedHomFunctor.map f).app _ x) :=
    ⟨X.flagged, X.arrow ≫ f, (realizedHomFunctor_map_comp_app_apply _ _ _).trans
      (congrArg ((realizedHomFunctor.map f).app _) X.realizes)⟩
  let Y' : FlaggedOver Q r ((realizedHomFunctor.map f).app _ x) :=
    ⟨Y.flagged, Y.arrow ≫ f, (realizedHomFunctor_map_comp_app_apply _ _ _).trans
      ((congrArg ((realizedHomFunctor.map f).app _) Y.realizes).trans e.symm)⟩
  have hndY' : IsTotallyNondegenerate Y'.arrow.hom := totallyNondegenerate_comp_mono hndY f.hom
  obtain ⟨g⟩ := FlaggedOver.nonempty_hom_of_isTotallyNondegenerate_of_isFlanked
    (t := Y') hY hndY' (Y := X') hX
  let φ := NecklaceVertexMap.toHom g.hom.vertexMap
  have hφ : φ ≫ Y.arrow = X.arrow := by
    apply DoublyPointedSSet.hom_ext
    apply (cancel_mono f.hom).1
    rw [DoublyPointedSSet.comp_hom, Category.assoc]
    exact FlaggedOver.toHom_hom_comp_arrow_hom g
  have hFlag : (realizedHomFunctor.map φ).app _ X.flagged.realizedSimplex =
      Y.flagged.realizedSimplex :=
    FlaggedNecklace.realizedHomFunctor_map_app_realizedSimplex g.hom
  calc
    x = (realizedHomFunctor.map X.arrow).app _ X.flagged.realizedSimplex := X.realizes.symm
    _ = (realizedHomFunctor.map (φ ≫ Y.arrow)).app _ X.flagged.realizedSimplex := by rw [hφ]
    _ = (realizedHomFunctor.map Y.arrow).app _ Y.flagged.realizedSimplex :=
      (realizedHomFunctor_map_comp_app_apply φ Y.arrow X.flagged.realizedSimplex).trans
        (congrArg ((realizedHomFunctor.map Y.arrow).app _) hFlag)
    _ = y := Y.realizes

/-- A simplicial monomorphism induces a monomorphism on the Book's actual
coherent Hom, evaluated at the indicated pair of vertices. -/
theorem mono_realizedHomMap_of_mono {K L : SSet.{u}} (f : K ⟶ L) [Mono f]
    (x y : K _⦋0⦌) :
    Mono (realizedHomMap coherentRealization coherentRealizationObjectsIso f
      (x := x) (y := y) rfl rfl) :=
  DoublyPointedSSet.mono_realizedHomFunctor_map
    (DoublyPointedSSet.homMk (X := ⟨K, x, y⟩)
      (Y := ⟨L, f.app _ x, f.app _ y⟩) f rfl rfl)

/-- **The strict fibres of the necklace cocone are weakly contractible** (the component form of
Dugger–Spivak Proposition 4.10). This discharges the premise `NecklaceStrictFibersContractible`
of the HHR §6.2 square. -/
theorem necklaceStrictFibersContractible : NecklaceStrictFibersContractible.{u} :=
  fun P _ z ↦ (FlaggedOver.isWeaklyContractible_nerve_comparisonFiber_iff z).2
    (FlaggedOver.isWeaklyContractible_nerve P _ _)

/-- **The printed map of HTT Proposition 2.2.4.1 is a weak homotopy equivalence.** For a
quasicategory `S` with vertices `s` and `t`, `rightMappingComparison s t` is a weak homotopy
equivalence. This is the conditional theorem of the HHR §6.2 square with its premise
discharged. The route is HHR §6.2, not the proof in HTT. -/
theorem simplicialGeometricWeakEquivalences_rightMappingComparison {S : SSet.{u}}
    [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  necklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_rightMappingComparison s t

end

end HigherToposTheory
