/-
`quasicategory_stdSimplex` is adapted from the private `stdQuasicategory` in
LeanFormalizations/Quasicategories/TrivialVertexFiberCriterion.lean, and
`IsCartesianEdge.exists_triangle` and its specialization `exists_triangle_of_isCartesianEdge`
are adapted from the proof of `cartesianFibrations_factors_edge` in
LeanFormalizations/Quasicategories/CartesianFixedBaseTriangle.lean, both at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.CartesianFibrations
import LeanFormalizations.Quasicategories.CartesianFixedBaseTriangle
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn

/-!
# The Cartesian edge subcomplex and locally Cartesian fibrations

HTT Corollary 2.4.2.5, Definition 2.4.2.6 and Lemma 2.4.2.7
(April 9, 2017, printed pp. 122–124,
[PDF pp. 140–142](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=140)).

## Cartesian edges over standard simplices

By Remark 2.4.1.4, an edge `e` is `p`-Cartesian when every last outer horn with final edge `e`
extends over its given simplex `c : Δ[n + 2] ⟶ S`. Each such problem lives in the base change
`X ×_S Δ[n + 2]`, whose base is a quasicategory (`isCartesianEdge_of_forall_stdSimplex`). The
same argument shows that a locally Cartesian edge is Cartesian when every simplex of `S` whose
final edge is `p(e)` factors through `p(e)` (`isCartesianEdge_of_isLocallyCartesianEdge_of_factor`).
Over `Δ²` this holds for the edges out of the initial vertex.

The first reduction proves the implication (1) ⇒ (3) of Proposition 2.4.2.8 over an arbitrary
base: a locally Cartesian edge of a Cartesian fibration is Cartesian
(`IsCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge`). Over a quasicategory base,
`e` factors as a Cartesian edge after an edge `u` of a fiber, and `u` is an equivalence by
Propositions 2.4.1.7 and 2.4.1.5 in the base change along `p(e)`. Consequently degenerate edges
of a Cartesian fibration are Cartesian, and Proposition 2.4.1.7 holds for Cartesian fibrations
over every base (`IsCartesianFibration.isCartesianEdge_first_iff_long`). For an inner fibration
over a base that is not a quasicategory, Proposition 2.4.1.7 can fail; see the shared
`exists_innerFibration_cartesian_triangle_cancellation_counterexample`.

## Triangles on Cartesian edges

Remark 2.4.1.4 in dimension two says that a horn `Λ²₂` whose final edge `g` is `p`-Cartesian
extends over every 2-simplex of the base (`IsCartesianEdge.exists_triangle`). Over the degenerate
2-simplex `s₀(p(e))` this compares a Cartesian edge with an edge `e` of the same target and image
(`exists_triangle_of_isCartesianEdge`).

## Corollary 2.4.2.5

`cartesianEdgeSubcomplex p` is the simplicial subset `X⁰ ⊆ X` of simplices `σ : Δ[n] ⟶ X`
all of whose edges `a ≫ σ`, `a : Δ[1] ⟶ Δ[n]`, are `p`-Cartesian. For a Cartesian fibration
it suffices to test the edges `Δ^{i,j}` with `i < j`
(`IsCartesianFibration.mem_cartesianEdgeSubcomplex_iff`). The restriction `p|X⁰` is a right
fibration (`IsCartesianFibration.isRightFibration_cartesianEdgeSubcomplex`). The source proof
replaces `S` by `Δ²` for the two-dimensional inner horn. The replacement needs Cartesian edges
of the base change to be Cartesian in `X`, which is the reduction above.

## Definition 2.4.2.6 and Lemma 2.4.2.7

`IsLocallyCartesianFibration p` asks that `p` be an inner fibration whose base changes along
all edges `Δ[1] ⟶ S` are Cartesian fibrations. `isLocallyCartesianFibration_iff` is the
reformulation by locally Cartesian lifts.

For Lemma 2.4.2.7 we prove (1) ⇒ (2) for every inner fibration
(`isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last`) and (2) ⇒ (3). Here we prove
(3) ⇒ (1) only when `p` is a Cartesian fibration, and that (3) makes the edge locally Cartesian.
The implication (3) ⇒ (1) for every locally Cartesian fibration, and the assembled Lemma 2.4.2.7
and Proposition 2.4.2.8, are in `HigherToposTheory.Chapter2.LocallyCartesianCriterion`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Standard simplices are quasicategories: `Δ[n]` is the nerve of `Fin (n + 1)`. -/
instance quasicategory_stdSimplex (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) := by
  let e := stdSimplex.isoNerve.{u} n
  constructor
  intro m i f hi hn
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

/-! ### Cartesian edges are detected over standard simplices -/

/-- The edge of `Δ[0 + n + 2]` from the penultimate vertex to the last vertex: the final edge
of the last outer horn, which Remark 2.4.1.4 prescribes. -/
abbrev stdSimplexLastEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] :=
  LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
    (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι

theorem stdSimplexLastEdge_eq (n : ℕ) :
    stdSimplexLastEdge.{u} n = stdSimplex.map (SimplexCategory.mkOfLe
      (Fin.last (0 + n + 1)).castSucc (Fin.last (0 + n + 2)) (Fin.le_last _)) :=
  LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n

/-- An edge `e` of `X` is `p`-Cartesian if each last outer horn problem whose final edge is `e`
can be pulled back along some `k : T ⟶ S` through which its base simplex factors, so that the
lifted final edge is Cartesian for the base change of `p` along `k`. -/
theorem isCartesianEdge_of_forall_lastOuterHorn_factor {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ (n : ℕ) (c : Δ[0 + n + 2] ⟶ S), stdSimplexLastEdge n ≫ c = e ≫ p →
      ∃ (T : SSet.{u}) (k : T ⟶ S) (c' : Δ[0 + n + 2] ⟶ T)
        (e' : (Δ[1] : SSet.{u}) ⟶ pullback p k),
        c' ≫ k = c ∧ e' ≫ pullback.fst p k = e ∧
          e' ≫ pullback.snd p k = stdSimplexLastEdge n ≫ c' ∧
            IsCartesianEdge (pullback.snd p k) e') :
    IsCartesianEdge p e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d c sq hd
  have hc : stdSimplexLastEdge n ≫ c = e ≫ p := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hd]
  obtain ⟨T, k, c', e', hc', he₁, he₂, he'⟩ := h n c hc
  let d' : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ pullback p k :=
    pullback.lift d ((horn _ _).ι ≫ c') (by rw [sq.w, Category.assoc, hc'])
  have sq' : CommSq d' (horn _ _).ι (pullback.snd p k) c' := ⟨pullback.lift_snd _ _ _⟩
  have hd' : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d' = e' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hd, he₁]
    · rw [Category.assoc, pullback.lift_snd, he₂, Category.assoc]
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ e').1 he' n sq' hd').exists_lift
  exact ⟨⟨⟨l.l ≫ pullback.fst p k, by rw [← Category.assoc, l.fac_left, pullback.lift_fst],
    by rw [Category.assoc, pullback.condition, ← Category.assoc, l.fac_right, hc']⟩⟩⟩

/-- An edge `e` is `p`-Cartesian if, for every simplex `c : Δ[n + 2] ⟶ S` whose final edge is
`p ∘ e`, the edge `(e, Δ^{n+1, n+2})` of `X ×_S Δ[n + 2]` is Cartesian for the projection to
`Δ[n + 2]`. With Remark 2.4.1.4, this reduces questions about Cartesian edges to
quasicategory bases. -/
theorem isCartesianEdge_of_forall_stdSimplex {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ (n : ℕ) (c : Δ[0 + n + 2] ⟶ S) (hc : stdSimplexLastEdge n ≫ c = e ≫ p),
      IsCartesianEdge (pullback.snd p c) (pullback.lift e (stdSimplexLastEdge n) hc.symm)) :
    IsCartesianEdge p e :=
  isCartesianEdge_of_forall_lastOuterHorn_factor p e fun n c hc ↦
    ⟨_, c, 𝟙 _, _, Category.id_comp c, pullback.lift_fst _ _ _,
      by rw [pullback.lift_snd, Category.comp_id], h n c hc⟩

/-- A locally `p`-Cartesian edge `e` is `p`-Cartesian if every simplex of `S` whose final edge is
`p ∘ e` factors through `p ∘ e : Δ[1] ⟶ S` by a map sending the final edge to `𝟙 Δ[1]`. -/
theorem isCartesianEdge_of_isLocallyCartesianEdge_of_factor {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hfac : ∀ (n : ℕ) (c : Δ[0 + n + 2] ⟶ S), stdSimplexLastEdge n ≫ c = e ≫ p →
      ∃ c' : Δ[0 + n + 2] ⟶ Δ[1], c' ≫ e ≫ p = c ∧ stdSimplexLastEdge n ≫ c' = 𝟙 _)
    (he : IsLocallyCartesianEdge p e) : IsCartesianEdge p e :=
  isCartesianEdge_of_forall_lastOuterHorn_factor p e fun n c hc ↦ by
    obtain ⟨c', hc', hl⟩ := hfac n c hc
    exact ⟨_, e ≫ p, c', locallyCartesianEdgeLift p e, hc', pullback.lift_fst _ _ _,
      by rw [pullback.lift_snd, hl], he⟩

/-! ### Triangles on Cartesian edges -/

/-- The cosimplicial identity `δ 0 ≫ σ 0 = 𝟙` for the standard simplices `Δ[1] ⟶ Δ[2] ⟶ Δ[1]`. -/
theorem stdSimplex_δ_zero_comp_σ_zero :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

/-- The cosimplicial identity `δ 1 ≫ σ 0 = 𝟙` for the standard simplices `Δ[1] ⟶ Δ[2] ⟶ Δ[1]`. -/
theorem stdSimplex_δ_one_comp_σ_zero :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl

/-- The cosimplicial identity `δ 2 ≫ σ 0 = σ 0 ≫ δ 1` for the standard simplices: the first edge
of the degenerate 2-simplex `s₀(e)` is the degenerate edge at the source of `e`. -/
theorem stdSimplex_δ_two_comp_σ_zero :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)

/-- HTT Remark 2.4.1.4 in dimension two. Let `g` be a `p`-Cartesian edge and `f` an edge with
the same target. Every 2-simplex `c` of the base with `d₀c = p(g)` and `d₁c = p(f)` lifts to a
2-simplex `σ` with `d₀σ = g` and `d₁σ = f`. -/
theorem IsCartesianEdge.exists_triangle {X S : SSet.{u}} {p : X ⟶ S}
    {g : (Δ[1] : SSet.{u}) ⟶ X} (hg : IsCartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) (c : (Δ[2] : SSet.{u}) ⟶ S)
    (hc₀ : stdSimplex.δ 0 ≫ c = g ≫ p) (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 0 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧ σ ≫ p = c := by
  let H := horn₂₂.isPushout.{u}
  let d := H.desc f g hfg
  have hd₀ : horn₂₂.ι₁₂ ≫ d = g := H.inr_desc _ _ _
  have hd₁ : horn₂₂.ι₀₂ ≫ d = f := H.inl_desc _ _ _
  have sq : CommSq d (horn 2 2).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]
    · rw [← Category.assoc, hd₀, ← Category.assoc, horn.ι_ι, hc₀]⟩
  have hm : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 ≫ d = g := by
    rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq]
    exact hd₀
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p g).1 hg 0 sq hm).exists_lift
  have hl : (horn 2 (2 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, hl]
    exact hd₀
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

/-- Let `c` be a `p`-Cartesian edge with the same target and the same image as an edge `e`.
Then there is a 2-simplex with last edge `c` and long edge `e` over the degenerate 2-simplex
`s₀(p(e))`. Its first edge lies over a degenerate edge. This is
`IsCartesianEdge.exists_triangle` over `s₀(p(e))`. -/
theorem exists_triangle_of_isCartesianEdge {X S : SSet.{u}} (p : X ⟶ S)
    {c e : (Δ[1] : SSet.{u}) ⟶ X} (hc : IsCartesianEdge p c)
    (htgt : stdSimplex.δ (0 : Fin 2) ≫ c = stdSimplex.δ 0 ≫ e) (hbase : c ≫ p = e ≫ p) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ t = c ∧ stdSimplex.δ 1 ≫ t = e ∧
      t ≫ p = stdSimplex.σ 0 ≫ e ≫ p :=
  hc.exists_triangle e htgt.symm _
    (by rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp, hbase])
    (by rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp])

/-! ### Locally Cartesian edges of Cartesian fibrations -/

/-- Over a quasicategory base, let `t` be a 2-simplex of `X` with `d₁t = e` and
`p(t) = s₀(p(e))`, whose last edge `d₀t` is `p`-Cartesian. If `e` is locally `p`-Cartesian, then
it is `p`-Cartesian. In the base change along `p(e)` the first edge `d₂t` is Cartesian by
Proposition 2.4.1.7 and lies over a degenerate edge, so it is an equivalence by
Proposition 2.4.1.5, and so is its image in `X`. Hence `d₂t` is `p`-Cartesian, and so is `e` by
Proposition 2.4.1.7. This is the common step of Proposition 2.4.2.8 (1) ⇒ (3) and Remark
2.4.2.13 over a quasicategory base. -/
theorem isCartesianEdge_of_isLocallyCartesianEdge_of_triangle {X D : SSet.{u}} [D.Quasicategory]
    (p : X ⟶ D) [InnerFibration p] {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsLocallyCartesianEdge p e)
    (t : (Δ[2] : SSet.{u}) ⟶ X) (ht₀ : IsCartesianEdge p (stdSimplex.δ 0 ≫ t))
    (ht₁ : stdSimplex.δ 1 ≫ t = e) (htq : t ≫ p = stdSimplex.σ 0 ≫ e ≫ p) :
    IsCartesianEdge p e := by
  let q₁ := pullback.snd p (e ≫ p)
  let t₁ : (Δ[2] : SSet.{u}) ⟶ pullback p (e ≫ p) := pullback.lift t (stdSimplex.σ 0) htq
  have hg₁ : IsCartesianEdge q₁ (stdSimplex.δ 0 ≫ t₁) :=
    isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p (e ≫ p)) _ (by
      rw [Category.assoc, pullback.lift_fst]
      exact ht₀)
  have hh₁ : IsCartesianEdge q₁ (stdSimplex.δ 1 ≫ t₁) := by
    have : stdSimplex.δ 1 ≫ t₁ = locallyCartesianEdgeLift p e := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ht₁]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, stdSimplex_δ_one_comp_σ_zero]
    rw [this]
    exact he
  have hf₁ : IsCartesianEdge q₁ (stdSimplex.δ 2 ≫ t₁) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q₁ t₁ hg₁).2 hh₁
  let f₁ := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t₁))
  have hinv₁ : Nonempty f₁.InvStruct := by
    refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map q₁ f₁ ?_ ?_
    · rw [← isCartesianEdge_iff_shared]
      simpa only [f₁, Edge.mk'_edge, Equiv.symm_apply_apply] using hf₁
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        pullback.lift_snd, stdSimplex_δ_two_comp_σ_zero, stdSimplex.yonedaEquiv_σ_comp]
  obtain ⟨I⟩ := hinv₁
  have hf : IsCartesianEdge p (stdSimplex.δ 2 ≫ t) := by
    rw [isCartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p _
      ⟨(I.map (pullback.fst p (e ≫ p))).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
      pullback.lift_fst]
  rw [← ht₁]
  exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p t ht₀).1 hf

/-- Over a quasicategory base, a locally Cartesian edge of a Cartesian fibration is Cartesian.
Factor `e` as a Cartesian edge `c` after an edge `u` in the fiber
(`cartesianFibrations_factors_edge`), and apply
`isCartesianEdge_of_isLocallyCartesianEdge_of_triangle`. -/
theorem isCartesianEdge_of_isLocallyCartesianEdge_of_quasicategory {X D : SSet.{u}}
    [D.Quasicategory] {p : X ⟶ D} (hp : IsCartesianFibration p) {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsLocallyCartesianEdge p e) : IsCartesianEdge p e := by
  have : InnerFibration p := hp.innerFibration
  obtain ⟨c, t, hc, ht₀, ht₁, htq⟩ :=
    LeanFormalizations.Quasicategories.cartesianFibrations_factors_edge p
      ((isCartesianFibration_iff_shared p).1 hp) e
  rw [← isCartesianEdge_iff_shared] at hc
  exact isCartesianEdge_of_isLocallyCartesianEdge_of_triangle p he t (by rw [ht₀]; exact hc) ht₁
    htq

/-- Part of HTT Proposition 2.4.2.8, (1) ⇒ (3): every locally `p`-Cartesian edge of a Cartesian
fibration `p` is `p`-Cartesian. By `isCartesianEdge_of_forall_stdSimplex`, it suffices to check
this after base change to standard simplices, which are quasicategories. -/
theorem IsCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsLocallyCartesianEdge p e) : IsCartesianEdge p e := by
  apply isCartesianEdge_of_forall_stdSimplex
  intro n c hc
  have pb := IsPullback.of_hasPullback p c
  refine isCartesianEdge_of_isLocallyCartesianEdge_of_quasicategory
    (isCartesianFibration_of_isPullback pb hp) ?_
  rw [isLocallyCartesianEdge_iff_of_isPullback pb, pullback.lift_fst]
  exact he

/-- For a Cartesian fibration, locally Cartesian and Cartesian edges agree. -/
theorem IsCartesianFibration.isLocallyCartesianEdge_iff {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCartesianEdge p e ↔ IsCartesianEdge p e :=
  ⟨hp.isCartesianEdge_of_isLocallyCartesianEdge, IsCartesianEdge.isLocallyCartesianEdge⟩

/-- The degenerate edge at a vertex `x` of an inner fibration `p` is locally `p`-Cartesian,
over an arbitrary base. The base change along the degenerate edge at `p(x)` is a base change of
the fiber `X ×_S {p(x)}`. The degenerate edge of the fiber is Cartesian over `Δ[0]` by
Corollary 2.4.1.6, hence locally Cartesian, and Remark 2.4.1.12 transports this to `X`. -/
theorem isLocallyCartesianEdge_const {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (x : X _⦋0⦌) : IsLocallyCartesianEdge p (SSet.const (X := Δ[1]) x) := by
  let xF : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const (p.app _ x)) :=
    pullback.lift (SSet.const x) (𝟙 _) (by rw [SSet.const_comp, Category.id_comp])
  have hx : SSet.const (X := Δ[1]) (SSet.yonedaEquiv xF) ≫ pullback.fst _ _ =
      SSet.const (X := Δ[1]) x := by
    rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  rw [← hx, ← isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _)]
  exact IsCartesianEdge.isLocallyCartesianEdge (isPCartesianEdge_const _ _)

/-- Degenerate edges of a Cartesian fibration are Cartesian, over an arbitrary base: they are
locally Cartesian. Corollary 2.4.1.6 covers inner fibrations over a quasicategory base. -/
theorem IsCartesianFibration.isCartesianEdge_const {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (x : X _⦋0⦌) :
    IsCartesianEdge p (SSet.const (X := Δ[1]) x) :=
  have : InnerFibration p := hp.innerFibration
  hp.isCartesianEdge_of_isLocallyCartesianEdge (isLocallyCartesianEdge_const p x)

/-- HTT Proposition 2.4.1.7 for a Cartesian fibration over an arbitrary base. Let `σ` be a
2-simplex whose last edge `δ 0 ≫ σ` is `p`-Cartesian. Then its first edge is `p`-Cartesian if
and only if its long edge is. In the base change along `p ∘ σ`, which is over the quasicategory
`Δ[2]`, this is Proposition 2.4.1.7. Cartesian edges are stable under base change, and the
converse holds because locally Cartesian edges of `p` are Cartesian. The shared
`exists_innerFibration_cartesian_triangle_cancellation_counterexample` shows that an inner
fibration over a base that is not a quasicategory need not have this property. -/
theorem IsCartesianFibration.isCartesianEdge_first_iff_long {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔ IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) := by
  have : InnerFibration p := hp.innerFibration
  have pb := IsPullback.of_hasPullback p (σ ≫ p)
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ pullback p (σ ≫ p) :=
    pullback.lift σ (𝟙 _) (Category.id_comp _).symm
  have key (i : Fin 3) : IsCartesianEdge p (stdSimplex.δ i ≫ σ) ↔
      IsCartesianEdge (pullback.snd p (σ ≫ p)) (stdSimplex.δ i ≫ σ₂) := by
    have h : (stdSimplex.δ i ≫ σ₂) ≫ pullback.fst _ _ = stdSimplex.δ i ≫ σ := by
      rw [Category.assoc, pullback.lift_fst]
    refine ⟨fun hi ↦ isCartesianEdge_of_isPullback pb _ (by rw [h]; exact hi), fun hi ↦ ?_⟩
    apply hp.isCartesianEdge_of_isLocallyCartesianEdge
    rw [← h, ← isLocallyCartesianEdge_iff_of_isPullback pb]
    exact hi.isLocallyCartesianEdge
  rw [key, key]
  exact isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last _ σ₂ ((key 0).1 hg)

/-! ### Edges of standard simplices -/

/-- An edge `a : Δ[1] ⟶ Δ[m]` is the standard edge between its two vertices. -/
theorem stdSimplex_edge_eq_mkOfLe {m : ℕ} (a : (Δ[1] : SSet.{u}) ⟶ Δ[m]) :
    a = stdSimplex.map (SimplexCategory.mkOfLe (SSet.yonedaEquiv a 0) (SSet.yonedaEquiv a 1)
      (stdSimplex.monotone_apply _ (show (0 : Fin 2) ≤ 1 by decide))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map]
  ext i
  fin_cases i <;> rfl

/-- An edge of `Δ[m]` with equal endpoints is degenerate: it factors through `Δ[0]`. -/
theorem stdSimplex_edge_eq_of_apply_eq {m : ℕ} (a : (Δ[1] : SSet.{u}) ⟶ Δ[m])
    (h : SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1) :
    a = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ a := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_σ_comp, stdSimplex.yonedaEquiv_δ_comp]
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  · exact h
  · rfl

/-- The edges of `Δ[2]` are its three faces and the degenerate edges. -/
theorem stdSimplex_two_edge_cases (a : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1 ∨ a = stdSimplex.δ 0 ∨ a = stdSimplex.δ 1 ∨
      a = stdSimplex.δ 2 := by
  have key : ∀ (x y : Fin 3) (h : x ≤ y), x = y ∨
      SimplexCategory.mkOfLe x y h = SimplexCategory.δ 0 ∨
      SimplexCategory.mkOfLe x y h = SimplexCategory.δ 1 ∨
        SimplexCategory.mkOfLe x y h = SimplexCategory.δ 2 := by
    decide
  rw [stdSimplex_edge_eq_mkOfLe a]
  rcases key _ _ (stdSimplex.monotone_apply (SSet.yonedaEquiv a)
      (show (0 : Fin 2) ≤ 1 by decide)) with h | h | h | h
  · exact Or.inl (by rw [← stdSimplex_edge_eq_mkOfLe a]; exact h)
  · exact Or.inr (Or.inl (congrArg stdSimplex.map h))
  · exact Or.inr (Or.inr (Or.inl (congrArg stdSimplex.map h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg stdSimplex.map h)))

/-- The edges of `Δ[1]` are the identity and the degenerate edges. -/
theorem stdSimplex_one_edge_cases (a : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1 ∨ a = 𝟙 _ := by
  have key : ∀ (x y : Fin 2) (h : x ≤ y), x = y ∨ SimplexCategory.mkOfLe x y h = 𝟙 _ := by
    decide
  rw [stdSimplex_edge_eq_mkOfLe a]
  rcases key _ _ (stdSimplex.monotone_apply (SSet.yonedaEquiv a)
      (show (0 : Fin 2) ≤ 1 by decide)) with h | h
  · exact Or.inl (by rw [← stdSimplex_edge_eq_mkOfLe a]; exact h)
  · exact Or.inr ((congrArg stdSimplex.map h).trans (CategoryTheory.Functor.map_id _ _))

/-- A degenerate edge `Δ[1] ⟶ Δ[m] ⟶ X` of a Cartesian fibration is Cartesian. -/
theorem IsCartesianFibration.isCartesianEdge_comp_of_apply_eq {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) {m : ℕ} (a : (Δ[1] : SSet.{u}) ⟶ Δ[m])
    (h : SSet.yonedaEquiv a 0 = SSet.yonedaEquiv a 1) (l : Δ[m] ⟶ X) :
    IsCartesianEdge p (a ≫ l) := by
  rw [stdSimplex_edge_eq_of_apply_eq a h, Category.assoc, Category.assoc,
    ← Equiv.symm_apply_apply SSet.yonedaEquiv (stdSimplex.δ 0 ≫ a ≫ l), SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]
  exact hp.isCartesianEdge_const _

/-! ### Corollary 2.4.2.5 -/

/-- HTT Corollary 2.4.2.5. The simplicial subset `X⁰ ⊆ X` of those simplices all of whose
edges are `p`-Cartesian. The edges of an `n`-simplex `σ : Δ[n] ⟶ X` are the composites
`a ≫ σ` for `a : Δ[1] ⟶ Δ[n]`. These include the degenerate edges at the vertices of `σ`,
which are Cartesian when `p` is a Cartesian fibration
(`IsCartesianFibration.mem_cartesianEdgeSubcomplex_iff`). -/
def cartesianEdgeSubcomplex {X S : SSet.{u}} (p : X ⟶ S) : X.Subcomplex where
  obj n := {s | ∀ a : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj n.unop,
    IsCartesianEdge p (a ≫ SSet.yonedaEquiv.symm s)}
  map {n m} f s hs a := by
    change IsCartesianEdge p (a ≫ SSet.yonedaEquiv.symm (X.map f.unop.op s))
    rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc]
    exact hs _

variable {X S : SSet.{u}} {p : X ⟶ S}

theorem mem_cartesianEdgeSubcomplex_iff {n : ℕ} (s : X _⦋n⦌) :
    s ∈ (cartesianEdgeSubcomplex p).obj (op ⦋n⦌) ↔
      ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[n], IsCartesianEdge p (a ≫ SSet.yonedaEquiv.symm s) :=
  Iff.rfl

/-- For a Cartesian fibration, a simplex lies in `X⁰` if and only if each of its edges
`Δ^{i,j}`, `i < j`, is `p`-Cartesian, as HTT Corollary 2.4.2.5 states. -/
theorem IsCartesianFibration.mem_cartesianEdgeSubcomplex_iff (hp : IsCartesianFibration p)
    {n : ℕ} (s : X _⦋n⦌) :
    s ∈ (cartesianEdgeSubcomplex p).obj (op ⦋n⦌) ↔
      ∀ (i j : Fin (n + 1)) (h : i < j), IsCartesianEdge p
        (stdSimplex.map (SimplexCategory.mkOfLe i j h.le) ≫ SSet.yonedaEquiv.symm s) := by
  refine ⟨fun hs i j _ ↦ hs _, fun hs a ↦ ?_⟩
  rcases (stdSimplex.monotone_apply (SSet.yonedaEquiv a) (show (0 : Fin 2) ≤ 1 by decide)).lt_or_eq
    with h | h
  · rw [stdSimplex_edge_eq_mkOfLe a]
    exact hs _ _ h
  · exact hp.isCartesianEdge_comp_of_apply_eq a h _

/-- An edge of `X⁰` is `p`-Cartesian as an edge of `X`. -/
theorem isCartesianEdge_comp_cartesianEdgeSubcomplex_ι
    (g : (Δ[1] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p) :
    IsCartesianEdge p (g ≫ (cartesianEdgeSubcomplex p).ι) := by
  have := (SSet.yonedaEquiv g).2 (𝟙 _)
  rwa [Category.id_comp, Subcomplex.yonedaEquiv_coe, Equiv.symm_apply_apply] at this

/-- A simplex of `X` all of whose edges are `p`-Cartesian lies in `X⁰`. -/
theorem range_le_cartesianEdgeSubcomplex {m : ℕ} (l : Δ[m] ⟶ X)
    (h : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[m], IsCartesianEdge p (a ≫ l)) :
    Subcomplex.range l ≤ cartesianEdgeSubcomplex p := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  intro a
  rw [Equiv.symm_apply_apply]
  exact h a

/-- An extension to `Δ[m]`, `m ≥ 3`, of a horn in `X⁰` has all edges `p`-Cartesian: every
edge of `Δ[m]` lies in the horn. -/
private theorem isCartesianEdge_comp_of_horn {m : ℕ} {i : Fin (m + 1)} (hm : 2 < m)
    (d : (Λ[m, i] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p) (l : Δ[m] ⟶ X)
    (hl : (horn m i).ι ≫ l = d ≫ (cartesianEdgeSubcomplex p).ι)
    (a : (Δ[1] : SSet.{u}) ⟶ Δ[m]) : IsCartesianEdge p (a ≫ l) := by
  have ha : Subcomplex.range a ≤ horn m i := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
      horn_obj_eq_univ i 1 (by omega)]
    trivial
  rw [← Subcomplex.lift_ι a ha, Category.assoc, hl, ← Category.assoc]
  exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _

/-- An extension to `Δ[2]` of a horn `Λ[2, i]` in `X⁰` whose face `δ i` is `p`-Cartesian has
all edges `p`-Cartesian. -/
private theorem isCartesianEdge_comp_of_horn_two (hp : IsCartesianFibration p) {i : Fin 3}
    (d : (Λ[2, i] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p) (l : (Δ[2] : SSet.{u}) ⟶ X)
    (hl : (horn 2 i).ι ≫ l = d ≫ (cartesianEdgeSubcomplex p).ι)
    (hi : IsCartesianEdge p (stdSimplex.δ i ≫ l)) (a : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    IsCartesianEdge p (a ≫ l) := by
  have face (j : Fin 3) (hj : j ≠ i) : IsCartesianEdge p (stdSimplex.δ j ≫ l) := by
    rw [← horn.ι_ι i j hj, Category.assoc, hl, ← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _
  have face' (j : Fin 3) : IsCartesianEdge p (stdSimplex.δ j ≫ l) := by
    by_cases hj : j = i
    · subst hj
      exact hi
    · exact face j hj
  rcases stdSimplex_two_edge_cases a with h | rfl | rfl | rfl
  · exact hp.isCartesianEdge_comp_of_apply_eq a h l
  · exact face' 0
  · exact face' 1
  · exact face' 2

/-- The faces of an extension to `Δ[2]` of a horn `Λ[2, i]`, `i ≠ 0`, in `X⁰` are
`p`-Cartesian, by composition (`i = 1`) or cancellation (`i = 2`) of Cartesian edges. -/
private theorem isCartesianEdge_δ_of_horn_two (hp : IsCartesianFibration p) {i : Fin 3}
    (hi : i ≠ 0) (d : (Λ[2, i] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p)
    (l : (Δ[2] : SSet.{u}) ⟶ X) (hl : (horn 2 i).ι ≫ l = d ≫ (cartesianEdgeSubcomplex p).ι) :
    IsCartesianEdge p (stdSimplex.δ i ≫ l) := by
  have face (j : Fin 3) (hj : j ≠ i) : IsCartesianEdge p (stdSimplex.δ j ≫ l) := by
    rw [← horn.ι_ι i j hj, Category.assoc, hl, ← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _
  fin_cases i
  · exact absurd rfl hi
  · exact (hp.isCartesianEdge_first_iff_long l (face 0 (by decide))).1 (face 2 (by decide))
  · exact (hp.isCartesianEdge_first_iff_long l (face 0 (by decide))).2 (face 1 (by decide))

/-- A horn `Λ[m, i]`, `0 < i`, in `X⁰` with an extension `l` to `Δ[m]` in `X` lifts to `X⁰`,
provided `m ≥ 2`. -/
private theorem hasLift_cartesianEdgeSubcomplex (hp : IsCartesianFibration p) {m : ℕ}
    (hm : 2 ≤ m) {i : Fin (m + 1)} (hi : i ≠ 0)
    {d : (Λ[m, i] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p} {c : Δ[m] ⟶ S}
    (sq : CommSq d (horn m i).ι ((cartesianEdgeSubcomplex p).ι ≫ p) c) (l : Δ[m] ⟶ X)
    (hl₁ : (horn m i).ι ≫ l = d ≫ (cartesianEdgeSubcomplex p).ι) (hl₂ : l ≫ p = c) :
    sq.HasLift := by
  have hedges : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[m], IsCartesianEdge p (a ≫ l) := by
    obtain rfl | hm := hm.eq_or_lt
    · exact isCartesianEdge_comp_of_horn_two hp d l hl₁
        (isCartesianEdge_δ_of_horn_two hp hi d l hl₁)
    · exact isCartesianEdge_comp_of_horn hm d l hl₁
  let L := Subcomplex.lift l (range_le_cartesianEdgeSubcomplex l hedges)
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (cartesianEdgeSubcomplex p).ι, Category.assoc, Subcomplex.lift_ι]
    exact hl₁
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact hl₂

/-- Every edge of `X⁰` is Cartesian for `p|X⁰`, by Remark 2.4.1.4. -/
theorem IsCartesianFibration.isCartesianEdge_cartesianEdgeSubcomplex
    (hp : IsCartesianFibration p) (g : (Δ[1] : SSet.{u}) ⟶ cartesianEdgeSubcomplex p) :
    IsCartesianEdge ((cartesianEdgeSubcomplex p).ι ≫ p) g := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d c sq hd
  have sqp : CommSq (d ≫ (cartesianEdgeSubcomplex p).ι)
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c := ⟨by rw [Category.assoc, sq.w]⟩
  have hdp : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      d ≫ (cartesianEdgeSubcomplex p).ι = g ≫ (cartesianEdgeSubcomplex p).ι := by
    rw [← Category.assoc, hd]
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1
    (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι g) n sqp hdp).exists_lift
  exact hasLift_cartesianEdgeSubcomplex hp (by omega) (Fin.last_pos'.ne') sq l.l l.fac_left
    l.fac_right

/-- `p|X⁰` is an inner fibration. -/
theorem IsCartesianFibration.innerFibration_cartesianEdgeSubcomplex
    (hp : IsCartesianFibration p) : InnerFibration ((cartesianEdgeSubcomplex p).ι ≫ p) := by
  have : InnerFibration p := hp.innerFibration
  refine ⟨fun A B j hj ↦ ?_⟩
  obtain @⟨n, i, h0, hn⟩ := hj
  refine ⟨fun {d c} sq ↦ ?_⟩
  have sqp : CommSq (d ≫ (cartesianEdgeSubcomplex p).ι) (horn (n + 2) i).ι p c :=
    ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations p _ (innerHornInclusions.intro i h0 hn)).sq_hasLift
    sqp).exists_lift
  exact hasLift_cartesianEdgeSubcomplex hp (by omega) h0.ne' sq l.l l.fac_left l.fac_right

/-- HTT Corollary 2.4.2.5. Let `p : X ⟶ S` be a Cartesian fibration and `X⁰ ⊆ X` the simplicial
subset of simplices all of whose edges are `p`-Cartesian. Then `p|X⁰` is a right fibration.

Following the source, `p|X⁰` is an inner fibration: a filler in `X` of an inner horn in `X⁰`
lies in `X⁰`, since its edges lie in the horn in dimension at least `3`, and by composition of
Cartesian edges in dimension `2` (`IsCartesianFibration.isCartesianEdge_first_iff_long`, the
source's reduction to `S = Δ²` and Proposition 2.4.1.7). Every edge of `X⁰` is
`p|X⁰`-Cartesian by Remark 2.4.1.4, and `p|X⁰` has Cartesian lifts because the Cartesian lifts
of `p` lie in `X⁰`. Proposition 2.4.2.4 concludes. -/
theorem IsCartesianFibration.isRightFibration_cartesianEdgeSubcomplex
    (hp : IsCartesianFibration p) : IsRightFibration ((cartesianEdgeSubcomplex p).ι ≫ p) := by
  rw [isRightFibration_iff_isCartesianFibration_and_isCartesianEdge]
  refine ⟨⟨hp.innerFibration_cartesianEdgeSubcomplex, fun f y hy ↦ ?_⟩,
    hp.isCartesianEdge_cartesianEdgeSubcomplex⟩
  obtain ⟨e, he₀, he₁, he⟩ := hp.2 f (y ≫ (cartesianEdgeSubcomplex p).ι) (by
    rw [Category.assoc, hy])
  have hedges : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[1], IsCartesianEdge p (a ≫ e) := fun a ↦ by
    rcases stdSimplex_one_edge_cases a with h | rfl
    · exact hp.isCartesianEdge_comp_of_apply_eq a h e
    · rw [Category.id_comp]
      exact he
  let e' := Subcomplex.lift e (range_le_cartesianEdgeSubcomplex e hedges)
  refine ⟨e', ?_, ?_, hp.isCartesianEdge_cartesianEdgeSubcomplex e'⟩
  · rw [← cancel_mono (cartesianEdgeSubcomplex p).ι, Category.assoc, Subcomplex.lift_ι]
    exact he₀
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact he₁

/-! ### Definition 2.4.2.6 -/

/-- HTT Definition 2.4.2.6. A map `p : X ⟶ S` is a locally Cartesian fibration if it is an
inner fibration and, for every edge `e : Δ[1] ⟶ S`, the base change `X ×_S Δ¹ ⟶ Δ¹` is a
Cartesian fibration. -/
def IsLocallyCartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  InnerFibration p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCartesianFibration (pullback.snd p e)

/-- A locally Cartesian fibration is an inner fibration. -/
theorem IsLocallyCartesianFibration.innerFibration (hp : IsLocallyCartesianFibration p) :
    InnerFibration p :=
  hp.1

/-- A Cartesian fibration is a locally Cartesian fibration: Cartesian fibrations are stable
under base change (Proposition 2.4.2.3). -/
theorem IsCartesianFibration.isLocallyCartesianFibration (hp : IsCartesianFibration p) :
    IsLocallyCartesianFibration p :=
  ⟨hp.innerFibration, fun e ↦ isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp⟩

/-- A locally `p`-Cartesian edge over the identity of `Δ[1]` is `p`-Cartesian. -/
theorem isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id {X : SSet.{u}}
    (p : X ⟶ Δ[1]) (e : (Δ[1] : SSet.{u}) ⟶ X) (he₁ : e ≫ p = 𝟙 _)
    (he : IsLocallyCartesianEdge p e) : IsCartesianEdge p e :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_factor p e (fun _ c hc ↦
    ⟨c, by rw [he₁, Category.comp_id], by rw [hc, he₁]⟩) he

/-- HTT Definition 2.4.2.6, reformulated as in the source: an inner fibration `p : X ⟶ S` is a
locally Cartesian fibration if and only if, for every vertex `x` of `X` and every edge
`e : s ⟶ p(x)` of `S`, there is a locally `p`-Cartesian edge `s̃ ⟶ x` lifting `e`. The target
of an edge is its restriction along `δ 0 : Δ[0] ⟶ Δ[1]`.

Over a degenerate edge of `Δ¹`, the base change has the degenerate edge as Cartesian lift by
Corollary 2.4.1.6. Over the identity of `Δ¹`, locally Cartesian edges of the base change are
Cartesian. -/
theorem isLocallyCartesianFibration_iff (p : X ⟶ S) [InnerFibration p] :
    IsLocallyCartesianFibration p ↔
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X),
        x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ e →
        ∃ e' : (Δ[1] : SSet.{u}) ⟶ X,
          stdSimplex.δ (0 : Fin 2) ≫ e' = x ∧ e' ≫ p = e ∧ IsLocallyPCartesianEdge p e' := by
  constructor
  · intro hp e x hx
    obtain ⟨f, hf₀, hf₁, hf⟩ := (hp.2 e).2 (𝟙 _) (pullback.lift x (stdSimplex.δ 0) hx)
      (by rw [pullback.lift_snd, Category.comp_id])
    refine ⟨f ≫ pullback.fst p e, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hf₀, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hf₁, Category.id_comp]
    · exact (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) f).1
        hf.isLocallyCartesianEdge
  · intro h
    refine ⟨inferInstance, fun e ↦ ⟨inferInstance, fun f y hy ↦ ?_⟩⟩
    rcases stdSimplex_one_edge_cases f with hf | rfl
    · refine ⟨stdSimplex.σ 0 ≫ y, ?_, ?_, ?_⟩
      · rw [← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      · rw [Category.assoc, hy, ← stdSimplex_edge_eq_of_apply_eq f hf]
      · rw [← Equiv.symm_apply_apply SSet.yonedaEquiv y, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
        exact isPCartesianEdge_const _ _
    · obtain ⟨e', he'₀, he'₁, he'⟩ := h e (y ≫ pullback.fst p e) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.comp_id])
      let e₁ : (Δ[1] : SSet.{u}) ⟶ pullback p e :=
        pullback.lift e' (𝟙 _) (by rw [he'₁, Category.id_comp])
      refine ⟨e₁, ?_, pullback.lift_snd _ _ _, ?_⟩
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, he'₀]
        · rw [Category.assoc, pullback.lift_snd, hy]
      · refine isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ e₁
          (pullback.lift_snd _ _ _) ?_
        rw [isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e),
          pullback.lift_fst]
        exact he'

/-! ### Lemma 2.4.2.7 -/

/-- A simplex `c : Δ[0 + n + 2] ⟶ Δ[2]` whose final edge is a face `δ i` with `i ≠ 0`, that is,
an edge out of the initial vertex, factors through `δ i` by a map sending the final edge to
`𝟙 Δ[1]`. -/
private theorem stdSimplex_two_factor {i : Fin 3} (hi : i ≠ 0) (n : ℕ)
    (c : Δ[0 + n + 2] ⟶ (Δ[2] : SSet.{u})) (hc : stdSimplexLastEdge n ≫ c = stdSimplex.δ i) :
    ∃ c' : Δ[0 + n + 2] ⟶ (Δ[1] : SSet.{u}),
      c' ≫ stdSimplex.δ i = c ∧ stdSimplexLastEdge n ≫ c' = 𝟙 _ := by
  let a : Fin (0 + n + 3) := (Fin.last (0 + n + 1)).castSucc
  let b : Fin (0 + n + 3) := Fin.last (0 + n + 2)
  have hab : a ≠ b := Fin.castSucc_lt_last _ |>.ne
  let γ : ⦋0 + n + 2⦌ ⟶ ⦋2⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv c)
  have hγ : c = stdSimplex.map γ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
  have hc' : SimplexCategory.mkOfLe a b (Fin.le_last _) ≫ γ = SimplexCategory.δ i := by
    rw [stdSimplexLastEdge_eq, hγ, ← Functor.map_comp] at hc
    change _ = stdSimplex.map (SimplexCategory.δ i) at hc
    have := congrArg (fun g ↦ stdSimplex.objEquiv (SSet.yonedaEquiv g)) hc
    simpa only [SSet.yonedaEquiv_map, Equiv.apply_symm_apply] using this
  have h₀ : γ.toOrderHom a = 0 := by
    have := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ g.toOrderHom 0) hc'
    simp only at this
    refine this.trans ?_
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
  have h₁ : γ.toOrderHom b = (SimplexCategory.δ i).toOrderHom 1 :=
    congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ g.toOrderHom 1) hc'
  let γ' : ⦋0 + n + 2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
    { toFun := fun j ↦ if j = b then 1 else 0
      monotone' := fun j k hjk ↦ by
        dsimp only
        split_ifs with hj hk hk
        · exact le_rfl
        · rw [hj] at hjk
          exact absurd (le_antisymm (Fin.le_last k) hjk) hk
        · exact Fin.zero_le _
        · exact le_rfl }
  refine ⟨stdSimplex.map γ', ?_, ?_⟩
  · rw [hγ]
    change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← Functor.map_comp]
    congr 1
    ext j : 3
    change (SimplexCategory.δ i).toOrderHom (if j = b then 1 else 0) = γ.toOrderHom j
    split_ifs with hj
    · rw [hj, h₁]
    · have hja : j ≤ a := Fin.le_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last j) hj)
      have : γ.toOrderHom j = 0 :=
        le_antisymm ((γ.toOrderHom.monotone hja).trans h₀.le) (Fin.zero_le _)
      rw [this, ← h₀]
      exact (congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ g.toOrderHom 0) hc').symm
  · rw [stdSimplexLastEdge_eq, ← Functor.map_comp]
    refine (congrArg stdSimplex.map (SimplexCategory.Hom.ext_one_left _ _ ?_ ?_)).trans
      (CategoryTheory.Functor.map_id _ _)
    · change (if a = b then (1 : Fin 2) else 0) = 0
      simp [hab]
    · change (if b = b then (1 : Fin 2) else 0) = 1
      simp

/-- Let `σ` be a 2-simplex of `X` and `i ≠ 0`, so that `δ i ≫ σ` is an edge out of the initial
vertex of `σ`. It is locally `p`-Cartesian if and only if it is Cartesian for the base change
`X ×_S Δ² ⟶ Δ²` of `p` along `p ∘ σ`. This is the step "in this case, `g` is locally
`p`-Cartesian if and only if it is `p`-Cartesian" of the source proof of Lemma 2.4.2.7. Every
simplex of `Δ²` whose final edge is `δ i` factors through `δ i`. It holds for every map `p`. -/
theorem isLocallyCartesianEdge_iff_isCartesianEdge_pullback {X S : SSet.{u}} (p : X ⟶ S)
    (σ : (Δ[2] : SSet.{u}) ⟶ X) {i : Fin 3} (hi : i ≠ 0) :
    IsLocallyCartesianEdge p (stdSimplex.δ i ≫ σ) ↔
      IsCartesianEdge (pullback.snd p (σ ≫ p))
        (stdSimplex.δ i ≫ pullback.lift σ (𝟙 _) (Category.id_comp _).symm) := by
  have pb := IsPullback.of_hasPullback p (σ ≫ p)
  have h : (stdSimplex.δ i ≫ pullback.lift σ (𝟙 _) (Category.id_comp _).symm) ≫
      pullback.fst p (σ ≫ p) = stdSimplex.δ i ≫ σ := by
    rw [Category.assoc, pullback.lift_fst]
  have hs : (stdSimplex.δ i ≫ pullback.lift σ (𝟙 _) (Category.id_comp _).symm) ≫
      pullback.snd p (σ ≫ p) = stdSimplex.δ i := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  rw [← h, ← isLocallyCartesianEdge_iff_of_isPullback pb]
  refine ⟨isCartesianEdge_of_isLocallyCartesianEdge_of_factor _ _ fun n c hc ↦ ?_,
    IsCartesianEdge.isLocallyCartesianEdge⟩
  rw [hs] at hc ⊢
  exact stdSimplex_two_factor hi n c hc

/-- HTT Lemma 2.4.2.7, (1) ⇒ (2). Let `p` be an inner fibration and `σ` a 2-simplex whose last
edge `f = δ 0 ≫ σ` is `p`-Cartesian. Then its first edge `g = δ 2 ≫ σ` is locally `p`-Cartesian
if and only if its long edge `h = δ 1 ≫ σ` is. Following the source, base change along `p ∘ σ`
reduces to `S = Δ²`, where `g` and `h` are locally Cartesian exactly when they are Cartesian,
and Proposition 2.4.1.7 applies over the quasicategory `Δ²`. The source assumes that `p` is a
locally Cartesian fibration; only the inner fibration hypothesis is used. -/
theorem isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hf : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
      IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) := by
  rw [isLocallyCartesianEdge_iff_isCartesianEdge_pullback p σ (by decide),
    isLocallyCartesianEdge_iff_isCartesianEdge_pullback p σ (by decide)]
  refine isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last _ _
    (isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p (σ ≫ p)) _ ?_)
  rw [Category.assoc, pullback.lift_fst]
  exact hf

/-- HTT Lemma 2.4.2.7, (1) ⇒ (2), for an edge `f`: if `f` is `p`-Cartesian, then for every
2-simplex `σ` with `d₀ σ = f`, `d₂ σ` is locally `p`-Cartesian if and only if `d₁ σ` is. -/
theorem IsCartesianEdge.isLocallyCartesianEdge_first_iff_long {X S : SSet.{u}} {p : X ⟶ S}
    [InnerFibration p] {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsCartesianEdge p f) :
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      (IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) := by
  rintro σ rfl
  exact isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last p σ hf

/-- HTT Lemma 2.4.2.7, (2) ⇒ (3). -/
theorem isLocallyCartesianEdge_long_of_first_of_forall_iff {X S : SSet.{u}} {p : X ⟶ S}
    {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      (IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ))) :
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  fun σ hσ ↦ (h σ hσ).1

/-- Condition (3) of HTT Lemma 2.4.2.7 implies that `f` is locally `p`-Cartesian, by the
degenerate 2-simplex `s₀(f)`: its first edge is the degenerate edge at the source of `f`, which
is locally Cartesian (`isLocallyCartesianEdge_const`), and its long edge is `f`. -/
theorem isLocallyCartesianEdge_of_forall_long_of_first {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsLocallyCartesianEdge p f := by
  have := h (stdSimplex.σ 0 ≫ f)
    (by rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]) (by
      rw [← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc,
        ← Equiv.symm_apply_apply SSet.yonedaEquiv (stdSimplex.δ 1 ≫ f), SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
      exact isLocallyCartesianEdge_const p _)
  rwa [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp] at this

/-- HTT Lemma 2.4.2.7, (3) ⇒ (1), when `p` is a Cartesian fibration: condition (3) makes `f`
locally `p`-Cartesian, and locally Cartesian edges of a Cartesian fibration are Cartesian. -/
theorem IsCartesianFibration.isCartesianEdge_of_forall_long_of_first {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge p f :=
  have : InnerFibration p := hp.innerFibration
  hp.isCartesianEdge_of_isLocallyCartesianEdge (isLocallyCartesianEdge_of_forall_long_of_first p h)

/-- HTT Proposition 2.4.2.8, (1) ⇒ (2). In a Cartesian fibration a composite of locally
Cartesian edges is locally Cartesian: for a 2-simplex `σ` whose edges `δ 2 ≫ σ` and `δ 0 ≫ σ`
are locally Cartesian, the long edge `δ 1 ≫ σ` is locally Cartesian. -/
theorem IsCartesianFibration.isLocallyCartesianEdge_long (hp : IsCartesianFibration p)
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h2 : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ))
    (h0 : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  ((hp.isCartesianEdge_first_iff_long σ (hp.isCartesianEdge_of_isLocallyCartesianEdge h0)).1
    (hp.isCartesianEdge_of_isLocallyCartesianEdge h2)).isLocallyCartesianEdge

/-- HTT Proposition 2.4.2.8, (3) ⇒ (1). A locally Cartesian fibration in which every locally
Cartesian edge is Cartesian is a Cartesian fibration. -/
theorem IsLocallyCartesianFibration.isCartesianFibration (hp : IsLocallyCartesianFibration p)
    (h3 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e → IsCartesianEdge p e) :
    IsCartesianFibration p := by
  have := hp.innerFibration
  refine ⟨this, fun f y hy ↦ ?_⟩
  obtain ⟨e', h0, h1, he⟩ := (isLocallyCartesianFibration_iff p).1 hp f y hy
  exact ⟨e', h0, h1, h3 _ he⟩

/-- HTT Proposition 2.4.2.8, (3) ⇒ (2), through (1). -/
theorem IsLocallyCartesianFibration.isLocallyCartesianEdge_long
    (hp : IsLocallyCartesianFibration p)
    (h3 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e → IsCartesianEdge p e)
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h2 : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ))
    (h0 : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  (hp.isCartesianFibration h3).isLocallyCartesianEdge_long σ h2 h0

end

end HigherToposTheory
