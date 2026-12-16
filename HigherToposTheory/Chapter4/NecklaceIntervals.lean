module

public import HigherToposTheory.Chapter4.NecklaceMaps

/-!
# Simplices and intervals of necklaces

This module describes the simplices of a necklace by maps of simplices and shows that maps out of
a necklace are determined by its beads. It supports unit F2 of the Dugger–Spivak route to HTT
Proposition 2.2.4.1 (hub issue #1933, tracker hub issue #1871) and is not a statement of HTT.
Like `HigherToposTheory.Chapter4.NecklaceMaps` it is Book-local.

## Simplices

A `k`-simplex of `Δ[N]` is a map `f : ⦋k⦌ ⟶ ⦋N⦌`. It lies in the necklace of `T` exactly when its
first and last vertices lie in a common bead (`mem_necklaceSubcomplex_iff` of unit E1). The
simplex of the necklace given by such an `f` is `necklaceSimplex T f`. Its faces and
degeneracies are the simplices of the composites (`map_necklaceSimplex`), and a vertex map acts by
composition (`toHom_app_necklaceSimplex`).

## Intervals

For vertices `a` and `a + m` in a common bead, `necklaceInterval T a m` is the `m`-simplex
`[a, a + 1, …, a + m]`. For two consecutive joints it is a bead of `T`. A map `f : ⦋k⦌ ⟶ ⦋N⦌`
with values in a segment `[c, c + m]` factors through `subinterval c m` by `toSegment f c m`,
`i ↦ f(i) - c` (`toSegment_comp_subinterval`). So a simplex with values in the interval
`[c, c + m]` is a face or degeneracy of that interval
(`necklaceSimplex_eq_map_necklaceInterval`). In particular a vertex map sends an interval to a
face or degeneracy of an interval of the target (`toHom_app_necklaceInterval`).

Every simplex of a necklace lies in a bead (`exists_necklaceInterval`). Hence two maps out of a
necklace agree as soon as they agree on the beads (`necklace_hom_ext`). This is the form in which
Dugger and Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814), compare maps of
necklaces bead by bead in the proof of their Proposition 4.7. It is used in
`HigherToposTheory.Chapter4.NecklaceNormalForm`.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Maps into a segment -/

/-- A map `f : ⦋k⦌ ⟶ ⦋N⦌` whose values lie in the segment `[c, c + m]`, as a map into `⦋m⦌`:
`i ↦ f(i) - c`. It is the unique factorization of `f` through `subinterval c m`
(`toSegment_comp_subinterval`). -/
def toSegment {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ)
    (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m) : ⦋k⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ ⟨f.toOrderHom i - c, by
      have := f.toOrderHom.monotone (Fin.le_last i)
      rw [Fin.le_def] at this
      omega⟩, fun i j hij ↦ by
      have := f.toOrderHom.monotone hij
      rw [Fin.le_def] at this ⊢
      exact Nat.sub_le_sub_right this c⟩

theorem toSegment_apply {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ)
    (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m) (i : Fin (k + 1)) :
    ((toSegment f c m hhi).toOrderHom i : ℕ) = f.toOrderHom i - c :=
  rfl

theorem le_toOrderHom_apply {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) {c : ℕ} (hlo : c ≤ (f.toOrderHom 0 : ℕ))
    (i : Fin (k + 1)) : c ≤ (f.toOrderHom i : ℕ) :=
  hlo.trans (f.toOrderHom.monotone (Fin.zero_le i))

@[reassoc (attr := simp)]
theorem toSegment_comp_subinterval {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ)
    (hlo : c ≤ (f.toOrderHom 0 : ℕ)) (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m)
    (h : c + m ≤ N) : toSegment f c m hhi ≫ subinterval c m h = f := by
  ext i : 3
  apply Fin.ext
  change ((subinterval c m h).toOrderHom ((toSegment f c m hhi).toOrderHom i) : ℕ) = _
  rw [subinterval_apply, toSegment_apply]
  have := le_toOrderHom_apply f hlo i
  omega

/-- `toSegment f` is an epimorphism when `f` hits every vertex of the segment. -/
theorem epi_toSegment {k N : ℕ} (f : ⦋k⦌ ⟶ ⦋N⦌) (c m : ℕ)
    (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m)
    (hsurj : ∀ v : ℕ, c ≤ v → v ≤ c + m → ∃ i, (f.toOrderHom i : ℕ) = v) :
    Epi (toSegment f c m hhi) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro j
  have hj : (j : ℕ) < m + 1 := j.isLt
  obtain ⟨i, hi⟩ := hsurj (c + j) (Nat.le_add_right _ _) (by omega)
  exact ⟨i, Fin.ext (by rw [toSegment_apply, hi]; omega)⟩


/-! ### Simplices of necklaces -/

variable (T : NecklaceShape.{u})

/-- The simplex of the necklace `T` given by a map `f : ⦋k⦌ ⟶ ⦋T.dim⦌` whose first and last
vertices lie in a common bead. -/
def necklaceSimplex {k : ℕ} (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k))) :
    (necklaceShape T).toSSet _⦋k⦌ :=
  ⟨stdSimplex.objEquiv.symm f, (mem_necklaceSubcomplex_iff _ _).2 h⟩

theorem necklaceSimplex_coe {k : ℕ} (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k))) :
    (necklaceSimplex T f h).1 = stdSimplex.objEquiv.symm f :=
  rfl

variable {T}

theorem necklaceSimplex_congr {k : ℕ} {f g : ⦋k⦌ ⟶ ⦋T.dim⦌} (e : f = g)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k)))
    (h' : InNecklaceBead T.beads (g.toOrderHom 0) (g.toOrderHom (Fin.last k))) :
    necklaceSimplex T f h = necklaceSimplex T g h' := by
  subst e
  rfl

/-- The first and last vertices of a simplex of a necklace lie in a common bead. -/
theorem inNecklaceBead_objEquiv {k : ℕ} (x : (necklaceShape T).toSSet _⦋k⦌) :
    InNecklaceBead T.beads ((stdSimplex.objEquiv x.1).toOrderHom 0)
      ((stdSimplex.objEquiv x.1).toOrderHom (Fin.last k)) :=
  (mem_necklaceSubcomplex_iff _ _).1 x.2

/-- Every simplex of a necklace is the simplex of its map of vertices. -/
theorem eq_necklaceSimplex {k : ℕ} (x : (necklaceShape T).toSSet _⦋k⦌) :
    x = necklaceSimplex T (stdSimplex.objEquiv x.1) (inNecklaceBead_objEquiv x) :=
  Subtype.ext (stdSimplex.objEquiv.symm_apply_apply _).symm

/-- Faces and degeneracies of the simplex of `f` are the simplices of the composites. -/
theorem map_necklaceSimplex {k k' : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k)))
    (h' : InNecklaceBead T.beads ((θ ≫ f).toOrderHom 0) ((θ ≫ f).toOrderHom (Fin.last k'))) :
    (necklaceShape T).toSSet.map θ.op (necklaceSimplex T f h) = necklaceSimplex T (θ ≫ f) h' :=
  Subtype.ext (stdSimplex.map_objEquiv_symm _ _)

/-- A vertex map takes the simplex of `f` to the simplex of `f` followed by the vertex map. -/
theorem toHom_app_necklaceSimplex {T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') {k : ℕ}
    (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k)))
    (h' : InNecklaceBead T'.beads ((f ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom 0)
      ((f ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom (Fin.last k))) :
    (NecklaceVertexMap.toHom φ).hom.app _ (necklaceSimplex T f h) =
      necklaceSimplex T' (f ≫ SimplexCategory.mkHom φ.toOrderHom) h' :=
  Subtype.ext (stdSimplex.objEquiv_symm_comp _ _).symm

/-! ### Intervals -/

variable (T)

/-- **The interval `[a, a + m]` of a necklace**, an `m`-simplex, for vertices `a` and `a + m` in a
common bead. For consecutive joints it is the bead itself. -/
def necklaceInterval (a m : ℕ) (h : a + m ≤ T.dim) (hb : InNecklaceBead T.beads a (a + m)) :
    (necklaceShape T).toSSet _⦋m⦌ :=
  necklaceSimplex T (subinterval a m h) (by simpa using hb)

variable {T}

theorem necklaceInterval_eq_necklaceSimplex (a m : ℕ) (h : a + m ≤ T.dim)
    (hb : InNecklaceBead T.beads a (a + m)) :
    necklaceInterval T a m h hb = necklaceSimplex T (subinterval a m h) (by simpa using hb) :=
  rfl

/-- **Simplices in an interval are faces and degeneracies of the interval.** The simplex of a
map `f` with values in a segment `[c, c + m]` that lies in a bead is the image of the interval
`[c, c + m]` under `toSegment f`. -/
theorem necklaceSimplex_eq_map_necklaceInterval {k : ℕ} (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (h : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k))) (c m : ℕ)
    (hm : c + m ≤ T.dim) (hb : InNecklaceBead T.beads c (c + m))
    (hlo : c ≤ (f.toOrderHom 0 : ℕ)) (hhi : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m) :
    necklaceSimplex T f h =
      (necklaceShape T).toSSet.map (toSegment f c m hhi).op (necklaceInterval T c m hm hb) :=
  (map_necklaceSimplex _ _ _ (by rw [toSegment_comp_subinterval _ _ _ hlo]; exact h)).trans
    (necklaceSimplex_congr (toSegment_comp_subinterval f c m hlo hhi hm) _ _) |>.symm

/-! ### Maps out of necklaces are determined by intervals -/

/-- Every simplex of a necklace lies in an interval bounded by two joints in a common bead, of
positive length when the necklace has positive dimension. -/
theorem exists_necklaceInterval {k : ℕ} (f : ⦋k⦌ ⟶ ⦋T.dim⦌)
    (hx : InNecklaceBead T.beads (f.toOrderHom 0) (f.toOrderHom (Fin.last k))) :
    ∃ (c m : ℕ) (_ : c + m ≤ T.dim) (_ : InNecklaceBead T.beads c (c + m))
      (_ : c ≤ (f.toOrderHom 0 : ℕ)) (_ : (f.toOrderHom (Fin.last k) : ℕ) ≤ c + m),
      IsNecklaceJoint T.beads c ∧ IsNecklaceJoint T.beads (c + m) ∧ (0 < T.dim → 0 < m) := by
  have h₀ : ((f.toOrderHom 0 : Fin _) : ℕ) ≤ f.toOrderHom (Fin.last k) :=
    f.toOrderHom.monotone (Fin.zero_le _)
  have hN : ((f.toOrderHom (Fin.last k) : Fin _) : ℕ) ≤ T.dim :=
    Nat.lt_succ_iff.1 (f.toOrderHom (Fin.last k)).isLt
  by_cases hT : T.dim = 0
  · refine ⟨0, 0, by omega, inNecklaceBead_self _ _, Nat.zero_le _, by omega,
      isNecklaceJoint_zero _, isNecklaceJoint_zero _, by omega⟩
  -- The edge starting at the first vertex, or ending at the last vertex of the necklace.
  obtain ⟨c, d, hc, hd, hci, hid, hcd⟩ := exists_isNecklaceJoint_inNecklaceBead T.beads
    (i := min (f.toOrderHom 0 : ℕ) (T.dim - 1)) (by change _ < T.dim; omega)
  have hdN : d ≤ T.dim := hd.le_sum
  have hlast : ((f.toOrderHom (Fin.last k) : Fin _) : ℕ) ≤ d := by
    by_contra hlt
    exact hx d hd ⟨by omega, by omega⟩
  refine ⟨c, d - c, by omega, by rwa [Nat.add_sub_cancel' (by omega)], by omega, by omega, hc,
    by rwa [Nat.add_sub_cancel' (by omega)], fun _ ↦ by omega⟩

/-- **Maps out of a necklace are determined by the intervals.** -/
theorem necklace_hom_ext {K : SSet.{u}} {q₁ q₂ : (necklaceShape T).toSSet ⟶ K}
    (h : ∀ (c m : ℕ) (hm : c + m ≤ T.dim) (hb : InNecklaceBead T.beads c (c + m)),
      IsNecklaceJoint T.beads c → IsNecklaceJoint T.beads (c + m) → (0 < T.dim → 0 < m) →
        q₁.app _ (necklaceInterval T c m hm hb) = q₂.app _ (necklaceInterval T c m hm hb)) :
    q₁ = q₂ := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k
  obtain ⟨c, m, hm, hb, hlo, hhi, hc, hd, hpos⟩ :=
    exists_necklaceInterval _ (inNecklaceBead_objEquiv x)
  rw [eq_necklaceSimplex x,
    necklaceSimplex_eq_map_necklaceInterval _ _ c m hm hb hlo hhi]
  exact (NatTrans.naturality_apply q₁ _ _).trans ((congrArg _ (h c m hm hb hc hd hpos)).trans
    (NatTrans.naturality_apply q₂ _ _).symm)

/-! ### Vertex maps on intervals -/

/-- A vertex map takes the interval `[a, a + m]` into the interval `[c, c + m']` whenever it sends
`a` above `c` and `a + m` below `c + m'`: its image is the interval under the map
`i ↦ φ(a + i) - c`. -/
theorem toHom_app_necklaceInterval {T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T')
    (a m : ℕ) (h : a + m ≤ T.dim) (hb : InNecklaceBead T.beads a (a + m)) (c m' : ℕ)
    (h' : c + m' ≤ T'.dim) (hb' : InNecklaceBead T'.beads c (c + m'))
    (hlo : c ≤ ((subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom 0 : ℕ))
    (hhi : ((subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom).toOrderHom (Fin.last m) :
      ℕ) ≤ c + m') :
    (NecklaceVertexMap.toHom φ).hom.app _ (necklaceInterval T a m h hb) =
      (necklaceShape T').toSSet.map
        (toSegment (subinterval a m h ≫ SimplexCategory.mkHom φ.toOrderHom) c m' hhi).op
        (necklaceInterval T' c m' h' hb') := by
  rw [necklaceInterval_eq_necklaceSimplex, toHom_app_necklaceSimplex]
  · exact necklaceSimplex_eq_map_necklaceInterval _ _ _ _ _ _ hlo _
  · exact InNecklaceBead.mono hb' hlo hhi

end

end HigherToposTheory
