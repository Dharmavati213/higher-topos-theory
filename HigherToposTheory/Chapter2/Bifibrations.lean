module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter2.RightFibrationEquivalences
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Bifibrations

HTT Definition 2.4.7.2, Remark 2.4.7.4 and Lemma 2.4.7.5 (April 9, 2017, printed
pp. 139–140, [PDF pp. 157–158](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=157)).

## Definition 2.4.7.2

`IsBifibration p` for `p : X ⟶ S ⊗ T` asks that `p` be an inner fibration that lifts
* horns `Λⁿ₀ ⟶ X`, `n ≥ 1`, over simplices `f : Δⁿ ⟶ S × T` such that `π_T ∘ f` carries
  `Δ^{0,1}` to a degenerate edge of `T`;
* horns `Λⁿₙ ⟶ X`, `n ≥ 1`, over simplices `f` such that `π_S ∘ f` carries `Δ^{n-1,n}` to a
  degenerate edge of `S`.

So a bifibration is covariant in `S` and contravariant in `T`. The source says "a degenerate
edge of `T`" in the second condition. Since `π_S ∘ f` is a simplex of `S`, we read it as `S`. An
edge `e : Δ[1] ⟶ T` is degenerate (`IsDegenerateEdge e`) if it is constant at a vertex. This
agrees with the degenerate `1`-simplices (`isDegenerateEdge_iff_mem_degenerate`).

## Remark 2.4.7.4

If `T` is a point, a bifibration is a left fibration, and if `S` is a point, a bifibration is a
right fibration. We prove the converses when the remaining factor is an ∞-category
(`isBifibration_iff_isLeftFibration`, `isBifibration_iff_isRightFibration`). A left fibration
`X ⟶ S` over an ∞-category lifts the horns `Λⁿₙ` whose final edge lies over a degenerate edge: that
edge is an equivalence of `X` by HTT Proposition 2.1.1.5, and Joyal's lifting theorem applies. The
source states the converse for every `S`. Base change to a simplex of `S` does not reduce it to
this case, since the final edge of `Δⁿ` is not degenerate.

## Lemma 2.4.7.5

Let `p : X ⟶ S × T` be a bifibration with `S` an ∞-category and `q = π_T ∘ p`. We follow the
source proof.
* An edge whose image in `S` is degenerate, a quasi-Cartesian edge, is `q`-Cartesian
  (`IsBifibration.isCartesianEdge_of_isDegenerateEdge`). Every edge of `T` with a prescribed
  target has such a lift, so `q` is a Cartesian fibration
  (`IsBifibration.isCartesianFibration_snd`).
* An edge `e` is `q`-Cartesian if and only if `π_S(p(e))` is an equivalence
  (`IsBifibration.isCartesianEdge_snd_iff_isIso`). Choose a quasi-Cartesian edge `e₀` with the
  target and image of `e`, and a `2`-simplex `σ` exhibiting `e` as `e₀ ∘ f` over `s₀(q(e))`. The
  edge `f` lies in the fiber `X_t`, which is left fibered over `S`
  (`IsBifibration.isLeftFibration_fiberProj`). In the ∞-category `X_t`, `f` is an equivalence if
  and only if `π_S(p(f))` is one (Proposition 2.1.1.5), and this holds if and only if `f` is
  `q`-Cartesian. Here a `q`-Cartesian edge is Cartesian in the base change `X_t ⟶ Δ⁰`, and
  conversely a Cartesian edge of `X_t` is locally `q`-Cartesian, hence `q`-Cartesian since `q` is
  a Cartesian fibration (Proposition 2.4.2.8). Proposition 2.4.1.7 for `σ` and the image of `σ`
  in the homotopy category of `S` conclude.

Remark 2.4.7.3, the duality `p ↦ pᵒᵖ : Xᵒᵖ ⟶ Tᵒᵖ × Sᵒᵖ`, is not formalized. Propositions 2.4.7.6
and 2.4.7.7 need HTT Corollaries 2.4.4.4 and 2.4.4.5, which are not formalized.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Definition 2.4.7.2 -/

/-- The edge `Δ^{0,1} ⊆ Δ^{n+1}` between the first two vertices. -/
abbrev stdSimplexInitialEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
  stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))

/-- The edge `Δ^{n,n+1} ⊆ Δ^{n+1}` between the last two vertices. -/
abbrev stdSimplexFinalEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
  stdSimplex.map (SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1))
    (Fin.le_last _))

/-- An edge `e : Δ[1] ⟶ T` is degenerate if it is the constant edge `s₀(t)` at a vertex `t`. -/
def IsDegenerateEdge {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) : Prop :=
  ∃ t : T _⦋0⦌, e = SSet.const t

/-- An edge is degenerate in the sense of `IsDegenerateEdge` exactly when the corresponding
`1`-simplex is degenerate. -/
theorem isDegenerateEdge_iff_mem_degenerate {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) :
    IsDegenerateEdge e ↔ yonedaEquiv e ∈ T.degenerate 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨0, Nat.zero_lt_one, SimplexCategory.σ 0, t,
      congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ T.map g.op t) (Subsingleton.elim _ _)⟩
  · rintro ⟨m, hm, f, t, ht⟩
    obtain rfl : m = 0 := by omega
    refine ⟨t, yonedaEquiv.injective ?_⟩
    rw [← ht]
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ T.map g.op t) (Subsingleton.elim _ _)

/-- The image of a degenerate edge is degenerate. -/
theorem IsDegenerateEdge.comp {T T' : SSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ T}
    (he : IsDegenerateEdge e) (g : T ⟶ T') : IsDegenerateEdge (e ≫ g) := by
  obtain ⟨t, rfl⟩ := he
  exact ⟨g.app _ t, SSet.const_comp _ _⟩

/-- HTT Definition 2.4.7.2. A map `p : X ⟶ S × T` is a bifibration if it is an inner
fibration with two lifting properties. For every `n ≥ 1`:

* every horn `Λⁿ₀ ⟶ X` over a simplex `f : Δⁿ ⟶ S × T` such that `π_T ∘ f` carries
  `Δ^{0,1}` to a degenerate edge of `T` extends to `Δⁿ`;
* every horn `Λⁿₙ ⟶ X` over a simplex `f : Δⁿ ⟶ S × T` such that `π_S ∘ f` carries
  `Δ^{n-1,n}` to a degenerate edge of `S` extends to `Δⁿ`.

The dimension is `n + 1` for `n : ℕ`. The source says "a degenerate edge of `T`" in the second
condition. Since `π_S ∘ f` is a simplex of `S`, we read it as a degenerate edge of `S`. -/
def IsBifibration {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) : Prop :=
  InnerFibration p ∧
    (∀ (n : ℕ) {a : (Λ[n + 1, 0] : SSet.{u}) ⟶ X} {f : Δ[n + 1] ⟶ S ⊗ T}
      (sq : CommSq a (horn (n + 1) 0).ι p f),
      IsDegenerateEdge (stdSimplexInitialEdge n ≫ f ≫ snd S T) → sq.HasLift) ∧
    (∀ (n : ℕ) {a : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ X} {f : Δ[n + 1] ⟶ S ⊗ T}
      (sq : CommSq a (horn (n + 1) (Fin.last (n + 1))).ι p f),
      IsDegenerateEdge (stdSimplexFinalEdge n ≫ f ≫ fst S T) → sq.HasLift)

variable {X S T : SSet.{u}} {p : X ⟶ S ⊗ T}

/-- A bifibration is an inner fibration. -/
theorem IsBifibration.innerFibration (hp : IsBifibration p) : InnerFibration p :=
  hp.1

/-! ### Auxiliary lemmas -/

/-- A map out of `Δ[0]` is constant at its vertex. -/
private theorem eq_const_yonedaEquiv {Z : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ Z) :
    v = SSet.const (yonedaEquiv v) := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The constant edge at `s` is the degenerate `1`-simplex `s₀(s)`. -/
private theorem yonedaEquiv_const_edge {Z : SSet.{u}} (s : Z _⦋0⦌) :
    yonedaEquiv (SSet.const s : (Δ[1] : SSet.{u}) ⟶ Z) = Z.σ 0 s := by
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

/-- A degenerate edge has an inverse with both inverse triangles. -/
theorem nonempty_invStruct_of_isDegenerateEdge {Z : SSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ Z}
    (he : IsDegenerateEdge e) : Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  obtain ⟨s, rfl⟩ := he
  exact ⟨(Edge.InvStruct.invStructId s).ofEq (by
    rw [Edge.id_edge, Edge.mk'_edge, yonedaEquiv_const_edge])⟩

open SSet.HomotopyCategory (homMk) in
/-- Two edges with the same underlying `1`-simplex are isomorphisms in the homotopy category
together. -/
private theorem isIso_homMk_iff_of_edge_eq {Z : SSet.{u}} {x y x' y' : Z _⦋0⦌} (e : Edge x y)
    (e' : Edge x' y') (h : e.edge = e'.edge) :
    IsIso (homMk e) ↔ IsIso (homMk e') := by
  obtain rfl : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext h
  rfl

open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id) in
/-- A `2`-simplex `τ` whose last edge `δ 0 ≫ τ` is degenerate exhibits its first edge and its
long edge as homotopic, so one is an isomorphism in the homotopy category if and only if the
other is. -/
theorem isIso_homMk_δ_two_iff_δ_one {Z : SSet.{u}} (τ : (Δ[2] : SSet.{u}) ⟶ Z)
    (h : IsDegenerateEdge (stdSimplex.δ (0 : Fin 3) ≫ τ)) :
    IsIso (homMk (Edge.mk' (yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ)))) ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ)))) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, c, hc⟩ := Edge.CompStruct.exists_of_simplex (yonedaEquiv τ)
  have h₀₁ : e₀₁.edge = yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ) := by
    rw [← c.d₂, hc, stdSimplex.yonedaEquiv_δ_comp]
  have h₀₂ : e₀₂.edge = yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ) := by
    rw [← c.d₁, hc, stdSimplex.yonedaEquiv_δ_comp]
  have h₁₂ : e₁₂.edge = (Edge.id s).edge := by
    rw [← c.d₀, hc, ← stdSimplex.yonedaEquiv_δ_comp, hs, yonedaEquiv_const_edge, Edge.id_edge]
  obtain rfl : x₁ = s := by rw [← e₁₂.src_eq, h₁₂, (Edge.id s).src_eq]
  obtain rfl : x₂ = x₁ := by rw [← e₁₂.tgt_eq, h₁₂, (Edge.id x₁).tgt_eq]
  obtain rfl : e₁₂ = Edge.id x₂ := Edge.ext h₁₂
  have hcomp := homMk_comp_homMk c
  rw [homMk_id, Category.comp_id] at hcomp
  rw [isIso_homMk_iff_of_edge_eq (Edge.mk' (yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))) e₀₁
      h₀₁.symm,
    isIso_homMk_iff_of_edge_eq (Edge.mk' (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ))) e₀₂
      h₀₂.symm, hcomp]

private theorem stdSimplex_δ_one_comp_σ_zero' :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ from
    SimplexCategory.δ_comp_σ_succ' rfl, CategoryTheory.Functor.map_id]

private theorem stdSimplex_δ_zero_comp_σ_zero' :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ from
    SimplexCategory.δ_comp_σ_self' rfl, CategoryTheory.Functor.map_id]

private theorem stdSimplex_δ_two_comp_σ_zero' :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide))

/-- Let `c` be a `q`-Cartesian edge with the same target and the same image as an edge `e`.
Then there is a `2`-simplex `σ` with `δ 0 ≫ σ = c` and `δ 1 ≫ σ = e` over the degeneracy
`s₀(q(e))`. This is the triangle of the proof of `cartesianFibrations_factors_edge` for a
prescribed Cartesian edge. -/
private theorem exists_triangle_of_isCartesianEdge {X T : SSet.{u}} (q : X ⟶ T)
    {c e : (Δ[1] : SSet.{u}) ⟶ X} (hc : IsCartesianEdge q c)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ c = stdSimplex.δ (0 : Fin 2) ≫ e) (h₁ : c ≫ q = e ≫ q) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ (0 : Fin 3) ≫ σ = c ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = e ∧ σ ≫ q = stdSimplex.σ (0 : Fin 2) ≫ e ≫ q := by
  let H := horn₂₂.isPushout.{u}
  let d := H.desc e c h₀.symm
  have hd₀ : horn₂₂.ι₁₂ ≫ d = c := H.inr_desc _ _ _
  have hd₁ : horn₂₂.ι₀₂ ≫ d = e := H.inl_desc _ _ _
  let b := stdSimplex.σ (0 : Fin 2) ≫ e ≫ q
  have sq : CommSq d (horn 2 2).ι q b := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, ← Category.assoc,
        stdSimplex_δ_one_comp_σ_zero', Category.id_comp]
    · rw [← Category.assoc, hd₀, ← Category.assoc, horn.ι_ι, ← Category.assoc,
        stdSimplex_δ_zero_comp_σ_zero', Category.id_comp, h₁]⟩
  have hm : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 ≫ d = c := by
    rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq]
    exact hd₀
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn q c).1 hc 0 sq hm).exists_lift
  have hl : (horn 2 (2 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, hl]
    exact hd₀
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

/-! ### Lifting edges -/

/-- The case `n = 1` of the second condition of Definition 2.4.7.2: an edge `g` of `S × T` whose
image in `S` is degenerate lifts to an edge with a prescribed target. -/
theorem IsBifibration.exists_lift_of_target (hp : IsBifibration p)
    (g : (Δ[1] : SSet.{u}) ⟶ S ⊗ T) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ p = stdSimplex.δ (0 : Fin 2) ≫ g) (hg : IsDegenerateEdge (g ≫ fst S T)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (0 : Fin 2) ≫ e = y ∧ e ≫ p = g := by
  let a : (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) ⟶ X := SSet.const (yonedaEquiv y)
  have ha : horn.ι (Fin.last 1) 0 (by decide) ≫ a = y := by
    rw [SSet.comp_const, ← eq_const_yonedaEquiv]
  have sq : CommSq a (horn (0 + 1) (Fin.last (0 + 1))).ι p g := ⟨by
    apply horn.hom_ext'
    intro j hj
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [← Category.assoc, ha, hy, horn.ι_ι_assoc]⟩
  obtain ⟨s, hs⟩ := hg
  obtain ⟨l⟩ := (hp.2.2 0 sq ⟨s, by rw [hs, SSet.comp_const]⟩).exists_lift
  refine ⟨l.l, ?_, l.fac_right⟩
  rw [← horn.ι_ι (Fin.last 1) 0 (by decide), Category.assoc, l.fac_left, ha]

/-- The case `n = 1` of the first condition of Definition 2.4.7.2: an edge `g` of `S × T` whose
image in `T` is degenerate lifts to an edge with a prescribed source. -/
theorem IsBifibration.exists_lift_of_source (hp : IsBifibration p)
    (g : (Δ[1] : SSet.{u}) ⟶ S ⊗ T) (x : (Δ[0] : SSet.{u}) ⟶ X)
    (hx : x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ g) (hg : IsDegenerateEdge (g ≫ snd S T)) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ e ≫ p = g := by
  let a : (Λ[0 + 1, 0] : SSet.{u}) ⟶ X := SSet.const (yonedaEquiv x)
  have ha : horn.ι 0 1 (by decide) ≫ a = x := by
    rw [SSet.comp_const, ← eq_const_yonedaEquiv]
  have sq : CommSq a (horn (0 + 1) 0).ι p g := ⟨by
    apply horn.hom_ext'
    intro j hj
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [← Category.assoc, ha, hx, horn.ι_ι_assoc]⟩
  obtain ⟨t, ht⟩ := hg
  obtain ⟨l⟩ := (hp.2.1 0 sq ⟨t, by rw [ht, SSet.comp_const]⟩).exists_lift
  refine ⟨l.l, ?_, l.fac_right⟩
  rw [← horn.ι_ι 0 1 (by decide), Category.assoc, l.fac_left, ha]

/-- Every edge `f` of `T` has a lift with a prescribed target `y` whose image in `S` is
degenerate. In the proof of Lemma 2.4.7.5 these are the quasi-Cartesian lifts of `f`. -/
theorem IsBifibration.exists_lift_isDegenerateEdge (hp : IsBifibration p)
    (f : (Δ[1] : SSet.{u}) ⟶ T) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (hy : y ≫ p ≫ snd S T = stdSimplex.δ (0 : Fin 2) ≫ f) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (0 : Fin 2) ≫ e = y ∧
      e ≫ p ≫ snd S T = f ∧ IsDegenerateEdge (e ≫ p ≫ fst S T) := by
  let s := yonedaEquiv (y ≫ p ≫ fst S T)
  have hy' : y ≫ p = stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const s) f := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, SSet.comp_const]
      exact eq_const_yonedaEquiv _
    · rw [Category.assoc, Category.assoc, lift_snd]
      exact hy
  obtain ⟨e, he₀, he₁⟩ := hp.exists_lift_of_target _ y hy' ⟨s, lift_fst _ _⟩
  refine ⟨e, he₀, ?_, ⟨s, ?_⟩⟩
  · rw [← Category.assoc, he₁, lift_snd]
  · rw [← Category.assoc, he₁, lift_fst]

/-! ### Lemma 2.4.7.5 -/

/-- The projection `S × T ⟶ T` is an inner fibration when `S` is an ∞-category. -/
instance innerFibration_snd (S T : SSet.{u}) [S.Quasicategory] : InnerFibration (snd S T) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  constructor
  intro a b sq
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (a ≫ fst S T)
  exact ⟨⟨{ l := lift σ b
            fac_left := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, ← hσ]
              · rw [Category.assoc, lift_snd, sq.w]
            fac_right := lift_snd _ _ }⟩⟩

/-- From the proof of HTT Lemma 2.4.7.5. Let `p : X ⟶ S × T` be a bifibration with `S` an
∞-category. An edge `e` of `X` with `π_S(p(e))` degenerate, a quasi-Cartesian edge in the
source's terms, is Cartesian for `q = π_T ∘ p`. Given a last outer horn `Λⁿₙ ⟶ X` with final edge
`e` over `c : Δⁿ ⟶ T`, its image in `S` has a degenerate final edge and extends to `Δⁿ` because
`S` is an ∞-category. The second condition of Definition 2.4.7.2 then gives the lift. -/
theorem IsBifibration.isCartesianEdge_of_isDegenerateEdge [S.Quasicategory]
    (hp : IsBifibration p) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsDegenerateEdge (e ≫ p ≫ fst S T)) : IsCartesianEdge (p ≫ snd S T) e := by
  obtain ⟨s, hs⟩ := he
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d c sq hd
  have hfin : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d ≫ p ≫ fst S T =
      SSet.const s := by
    rw [← Category.assoc, hd, hs]
  obtain ⟨b, hb⟩ := LeanFormalizations.Quasicategories.exists_lastOuterHornExtension_of_invStruct
    n (d ≫ p ≫ fst S T) (nonempty_invStruct_of_isDegenerateEdge ⟨s, hfin⟩)
  have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p (lift b c) := ⟨by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, hb]
    · rw [Category.assoc, Category.assoc, lift_snd]
      exact sq.w⟩
  have hdeg : IsDegenerateEdge (stdSimplexFinalEdge (0 + n + 1) ≫ lift b c ≫ fst S T) := by
    refine ⟨s, ?_⟩
    rw [lift_fst, show stdSimplexFinalEdge.{u} (0 + n + 1) = stdSimplexLastEdge n from
      (stdSimplexLastEdge_eq n).symm, stdSimplexLastEdge, Category.assoc, hb, hfin]
  obtain ⟨l⟩ := (hp.2.2 (0 + n + 1) sq' hdeg).exists_lift
  exact ⟨⟨{ l := l.l
            fac_left := l.fac_left
            fac_right := by rw [← Category.assoc, l.fac_right, lift_snd] }⟩⟩

/-- HTT Lemma 2.4.7.5, first assertion. Let `p : X ⟶ S × T` be a bifibration with `S` an
∞-category. Then `q = π_T ∘ p` is a Cartesian fibration. It is an inner fibration as a
composite of inner fibrations. Every edge of `T` with a prescribed target lifts to an edge whose
image in `S` is degenerate, and such edges are `q`-Cartesian. -/
theorem IsBifibration.isCartesianFibration_snd [S.Quasicategory] (hp : IsBifibration p) :
    IsCartesianFibration (p ≫ snd S T) := by
  have := hp.innerFibration
  refine ⟨⟨innerFibrations.comp_mem _ _ (mem_innerFibrations p) (mem_innerFibrations _)⟩,
    fun f y hy ↦ ?_⟩
  obtain ⟨e, he₀, he₁, he₂⟩ := hp.exists_lift_isDegenerateEdge f y hy
  exact ⟨e, he₀, he₁, hp.isCartesianEdge_of_isDegenerateEdge e he₂⟩

/-- The fiber `X_t = X ×_T {t}` of `q = π_T ∘ p` over a vertex `t` of `T`, as the actual pullback
along `Δ[0] ⟶ T`. -/
abbrev bifibrationFiber (p : X ⟶ S ⊗ T) (t : T _⦋0⦌) : SSet.{u} :=
  pullback (p ≫ snd S T) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)

/-- The projection `X_t ⟶ S` of the fiber `X_t` to `S`. -/
abbrev bifibrationFiberProj (p : X ⟶ S ⊗ T) (t : T _⦋0⦌) : bifibrationFiber p t ⟶ S :=
  pullback.fst _ _ ≫ p ≫ fst S T

/-- From the proof of HTT Lemma 2.4.7.5: the fiber `X_t` of `q = π_T ∘ p` over a vertex `t` is
left fibered over `S`. A horn `Λⁿᵢ ⟶ X_t` with `i < n` over a simplex `b` of `S` is a horn of `X`
over the simplex `(b, t)` of `S × T`, whose image in `T` is constant. For `i = 0` the first
condition of Definition 2.4.7.2 applies, and otherwise `p` is an inner fibration. -/
theorem IsBifibration.isLeftFibration_fiberProj (hp : IsBifibration p) (t : T _⦋0⦌) :
    IsLeftFibration (bifibrationFiberProj p t) := by
  intro n i hi
  constructor
  intro a b sq
  let f : Δ[n + 1] ⟶ S ⊗ T := lift b (SSet.const t)
  have hsq : CommSq (a ≫ pullback.fst _ _) (horn (n + 1) i).ι p f := ⟨by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst]
      exact sq.w
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, SSet.comp_const,
        pullback.condition, SSet.comp_const, SSet.comp_const]⟩
  have hlift : hsq.HasLift := by
    by_cases h0 : i = 0
    · subst h0
      exact hp.2.1 n hsq ⟨t, by rw [lift_snd, SSet.comp_const]⟩
    · have := hp.innerFibration
      exact (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions
        (Fin.pos_iff_ne_zero.2 h0) hi)).sq_hasLift hsq
  obtain ⟨l⟩ := hlift.exists_lift
  have hl : l.l ≫ p ≫ snd S T = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const t := by
    rw [← Category.assoc, l.fac_right, lift_snd, SSet.comp_const]
  exact ⟨⟨{ l := pullback.lift l.l (stdSimplex.isTerminalObj₀.from _) hl
            fac_left := by
              apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst]
                exact l.fac_left
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            fac_right := by
              rw [pullback.lift_fst_assoc, ← Category.assoc, l.fac_right, lift_fst] }⟩⟩

/-- When `S` is an ∞-category, so is the fiber `X_t`: it is left fibered over `S`. -/
theorem IsBifibration.quasicategory_fiber [S.Quasicategory] (hp : IsBifibration p)
    (t : T _⦋0⦌) : (bifibrationFiber p t).Quasicategory := by
  have : InnerFibration (bifibrationFiberProj p t) := by
    rw [innerFibration_iff]
    rintro _ _ _ @⟨n, i, h0, hn⟩
    exact hp.isLeftFibration_fiberProj t (n + 1) i hn
  exact quasicategory_of_innerFibration (bifibrationFiberProj p t)

open SSet.HomotopyCategory (homMk) in
/-- From the proof of HTT Lemma 2.4.7.5. Let `f` be an edge of `X` over a degenerate edge `s₀(t)`
of `T`. Then `f` is `q`-Cartesian if and only if `π_S(p(f))` is an equivalence in `S`. The edge
`f` lies in the fiber `X_t`, an ∞-category over `Δ[0]`, where Cartesian edges are equivalences
(Remark 2.4.1.4 (∗)). Since `X_t` is left fibered over `S`, `f` is an equivalence in `X_t` if
and only if `π_S(p(f))` is one (HTT Proposition 2.1.1.5). A Cartesian edge of `X` is Cartesian
in the base change `X_t` (Proposition 2.4.1.3 (2)). Conversely, a Cartesian edge of `X_t` is
locally `q`-Cartesian (Remark 2.4.1.12), hence `q`-Cartesian because `q` is a Cartesian
fibration. -/
theorem IsBifibration.isCartesianEdge_iff_of_comp_eq_const [S.Quasicategory]
    (hp : IsBifibration p) {t : T _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : f ≫ p ≫ snd S T = SSet.const t) :
    IsCartesianEdge (p ≫ snd S T) f ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv (f ≫ p ≫ fst S T)))) := by
  have hq := hp.isCartesianFibration_snd
  have : (bifibrationFiber p t).Quasicategory := hp.quasicategory_fiber t
  have pb := IsPullback.of_hasPullback (p ≫ snd S T) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)
  let fF : (Δ[1] : SSet.{u}) ⟶ bifibrationFiber p t :=
    pullback.lift f (stdSimplex.isTerminalObj₀.from _) (by rw [hf, SSet.comp_const])
  have hfF : fF ≫ pullback.fst _ _ = f := pullback.lift_fst _ _ _
  have h₁ : IsCartesianEdge (p ≫ snd S T) f ↔
      IsCartesianEdge (pullback.snd (p ≫ snd S T) (SSet.const t)) fF := by
    constructor
    · intro h
      exact isCartesianEdge_of_isPullback pb fF (by rw [hfF]; exact h)
    · intro h
      apply hq.isCartesianEdge_of_isLocallyCartesianEdge
      rw [← hfF, ← isLocallyCartesianEdge_iff_of_isPullback pb]
      exact h.isLocallyCartesianEdge
  have h₂ : IsCartesianEdge (pullback.snd (p ≫ snd S T) (SSet.const t)) fF ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv fF))) := by
    have := isCartesianEdge_iff_isIso_homMk_of_isTerminal
      (pullback.snd (p ≫ snd S T) (SSet.const t)) stdSimplex.isTerminalObj₀
      (Edge.mk' (yonedaEquiv fF))
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at this
  have h₃ : IsIso (homMk (Edge.mk' (yonedaEquiv fF))) ↔
      IsIso (homMk ((Edge.mk' (yonedaEquiv fF)).map (bifibrationFiberProj p t))) := by
    constructor
    · intro h
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (mapHomotopyCategory (bifibrationFiberProj p t)) _
    · intro h
      exact isIso_homMk_of_isLeftFibration _ (hp.isLeftFibration_fiberProj t) _ h
  rw [h₁, h₂, h₃]
  apply isIso_homMk_iff_of_edge_eq
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
    pullback.lift_fst_assoc]

open SSet.HomotopyCategory (homMk) in
/-- HTT Lemma 2.4.7.5, second assertion, for an edge `e : Δ[1] ⟶ X`. Let `p : X ⟶ S × T` be a
bifibration with `S` an ∞-category. Then `e` is Cartesian for `q = π_T ∘ p` if and only if
`π_S(p(e))` is an equivalence in `S`, an isomorphism in the homotopy category. Following the
source, choose a quasi-Cartesian edge `e₀` with the target and image of `e`, and a `2`-simplex
`σ` with `δ 0 ≫ σ = e₀`, `δ 1 ≫ σ = e` over `s₀(q(e))`. Its first edge `f = δ 2 ≫ σ` lies over a
degenerate edge of `T`. By Proposition 2.4.1.7, `e` is `q`-Cartesian if and only if `f` is, which
holds if and only if `π_S(p(f))` is an equivalence. The image of `σ` in `S` identifies
`π_S(p(f))` with `π_S(p(e))` in the homotopy category of `S`. -/
theorem IsBifibration.isCartesianEdge_snd_iff [S.Quasicategory] (hp : IsBifibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge (p ≫ snd S T) e ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv (e ≫ p ≫ fst S T)))) := by
  have hq := hp.isCartesianFibration_snd
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := hp.exists_lift_isDegenerateEdge (e ≫ p ≫ snd S T)
    (stdSimplex.δ (0 : Fin 2) ≫ e) (by simp only [Category.assoc])
  have hc := hp.isCartesianEdge_of_isDegenerateEdge c hc₂
  obtain ⟨σ, hσ₀, hσ₁, hσq⟩ := exists_triangle_of_isCartesianEdge (p ≫ snd S T) hc hc₀ hc₁
  have hf : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ p ≫ snd S T =
      SSet.const (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ p ≫ snd S T)) := by
    rw [Category.assoc, hσq, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero', Category.assoc]
    exact (congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) (eq_const_yonedaEquiv _)).trans
      (SSet.comp_const _ _)
  rw [← hσ₁, ← hq.isCartesianEdge_first_iff_long σ (by rw [hσ₀]; exact hc),
    hp.isCartesianEdge_iff_of_comp_eq_const _ hf]
  have h := isIso_homMk_δ_two_iff_δ_one (σ ≫ p ≫ fst S T) (by
    rw [← Category.assoc, hσ₀]
    exact hc₂)
  rw [Category.assoc, Category.assoc]
  exact h

open SSet.HomotopyCategory (homMk) in
/-- HTT Lemma 2.4.7.5, second assertion. Let `p : X ⟶ S × T` be a bifibration with `S` an
∞-category. An edge `f : x ⟶ y` of `X` is Cartesian for `q = π_T ∘ p` if and only if
`π_S(p(f))` is an equivalence in `S`, that is, an isomorphism in the homotopy category. -/
theorem IsBifibration.isCartesianEdge_snd_iff_isIso [S.Quasicategory] (hp : IsBifibration p)
    {x y : X _⦋0⦌} (f : Edge x y) :
    IsCartesianEdge (p ≫ snd S T) (yonedaEquiv.symm f.edge) ↔
      IsIso (homMk (f.map (p ≫ fst S T))) := by
  rw [hp.isCartesianEdge_snd_iff]
  apply isIso_homMk_iff_of_edge_eq
  rw [Edge.mk'_edge, Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-! ### Remark 2.4.7.4 -/

/-- Every edge of a terminal simplicial set is degenerate. -/
theorem isDegenerateEdge_of_isTerminal {Z : SSet.{u}} (hZ : IsTerminal Z)
    (e : (Δ[1] : SSet.{u}) ⟶ Z) : IsDegenerateEdge e :=
  ⟨yonedaEquiv (hZ.from Δ[0]), hZ.hom_ext _ _⟩

/-- If `T` is terminal, an edge of `S × T` is degenerate when its image in `S` is. -/
theorem isDegenerateEdge_of_fst (hT : IsTerminal T) (g : (Δ[1] : SSet.{u}) ⟶ S ⊗ T)
    (hg : IsDegenerateEdge (g ≫ fst S T)) : IsDegenerateEdge g := by
  obtain ⟨s, hs⟩ := hg
  refine ⟨yonedaEquiv (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (hT.from Δ[0])),
    CartesianMonoidalCategory.hom_ext _ _ ?_ (hT.hom_ext _ _)⟩
  rw [hs, SSet.const_comp, ← SSet.yonedaEquiv_comp, lift_fst, SSet.yonedaEquiv_const]

/-- If `S` is terminal, an edge of `S × T` is degenerate when its image in `T` is. -/
theorem isDegenerateEdge_of_snd (hS : IsTerminal S) (g : (Δ[1] : SSet.{u}) ⟶ S ⊗ T)
    (hg : IsDegenerateEdge (g ≫ snd S T)) : IsDegenerateEdge g := by
  obtain ⟨t, ht⟩ := hg
  refine ⟨yonedaEquiv (lift (hS.from Δ[0]) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)),
    CartesianMonoidalCategory.hom_ext _ _ (hS.hom_ext _ _) ?_⟩
  rw [ht, SSet.const_comp, ← SSet.yonedaEquiv_comp, lift_snd, SSet.yonedaEquiv_const]

/-- A left fibration is an inner fibration. -/
private theorem innerFibration_of_isLeftFibration {Y Z : SSet.{u}} {f : Y ⟶ Z}
    (hf : IsLeftFibration f) : InnerFibration f := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  exact hf (n + 1) i hn

/-- A right fibration is an inner fibration. -/
private theorem innerFibration_of_isRightFibration {Y Z : SSet.{u}} {f : Y ⟶ Z}
    (hf : IsRightFibration f) : InnerFibration f := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  exact hf (n + 1) i h0

/-- A product of ∞-categories is an ∞-category. -/
private theorem quasicategory_tensor (S T : SSet.{u}) [S.Quasicategory] [T.Quasicategory] :
    (S ⊗ T).Quasicategory :=
  quasicategory_of_innerFibration (snd S T)

/-- A terminal simplicial set is an ∞-category. -/
private theorem quasicategory_of_isTerminal {Z : SSet.{u}} (hZ : IsTerminal Z) : Z.Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 Z) hZ).2 ⟨innerFibrations.id_mem Z⟩

/-- The edge `Δ^{0,1} ⊆ Δ¹` is the identity. -/
theorem stdSimplexInitialEdge_zero : stdSimplexInitialEdge.{u} 0 = 𝟙 _ :=
  (congrArg stdSimplex.map (by decide : SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le _) =
    𝟙 ⦋1⦌)).trans (CategoryTheory.Functor.map_id _ _)

/-- The edge `Δ^{0,1} ⊆ Δ¹`, viewed as the final edge, is the identity. -/
theorem stdSimplexFinalEdge_zero : stdSimplexFinalEdge.{u} 0 = 𝟙 _ :=
  (congrArg stdSimplex.map (by decide : SimplexCategory.mkOfLe (Fin.last 0).castSucc
    (Fin.last 1) (Fin.le_last _) = 𝟙 ⦋1⦌)).trans (CategoryTheory.Functor.map_id _ _)

/-- A horn `Λ¹₁ ⟶ Y` over a degenerate edge `g` lifts to the degenerate edge at its vertex. -/
theorem hasLift_hornOneOne_of_isDegenerateEdge {Y Z : SSet.{u}} {q : Y ⟶ Z}
    {a : (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) ⟶ Y} {g : (Δ[1] : SSet.{u}) ⟶ Z}
    (sq : CommSq a (horn (0 + 1) (Fin.last (0 + 1))).ι q g) (hg : IsDegenerateEdge g) :
    sq.HasLift := by
  obtain ⟨v, rfl⟩ := hg
  let y := horn.ι (Fin.last 1) 0 (by decide) ≫ a
  have hy : y ≫ q = SSet.const v := by
    rw [Category.assoc, sq.w, horn.ι_ι_assoc, SSet.comp_const]
  refine ⟨⟨{ l := SSet.const (yonedaEquiv y), fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply horn.hom_ext'
    intro j hj
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [SSet.comp_const, SSet.comp_const, ← eq_const_yonedaEquiv]
  · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hy, SSet.yonedaEquiv_const]

/-- A horn `Λ¹₀ ⟶ Y` over a degenerate edge `g` lifts to the degenerate edge at its vertex. -/
theorem hasLift_hornOneZero_of_isDegenerateEdge {Y Z : SSet.{u}} {q : Y ⟶ Z}
    {a : (Λ[0 + 1, 0] : SSet.{u}) ⟶ Y} {g : (Δ[1] : SSet.{u}) ⟶ Z}
    (sq : CommSq a (horn (0 + 1) 0).ι q g) (hg : IsDegenerateEdge g) : sq.HasLift := by
  obtain ⟨v, rfl⟩ := hg
  let x := horn.ι 0 1 (by decide) ≫ a
  have hx : x ≫ q = SSet.const v := by
    rw [Category.assoc, sq.w, horn.ι_ι_assoc, SSet.comp_const]
  refine ⟨⟨{ l := SSet.const (yonedaEquiv x), fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply horn.hom_ext'
    intro j hj
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [SSet.comp_const, SSet.comp_const, ← eq_const_yonedaEquiv]
  · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, hx, SSet.yonedaEquiv_const]

/-- HTT Remark 2.4.7.4, first assertion, "only if" direction: if `T` is a point, a bifibration
`p : X ⟶ S × T` is a left fibration. Every edge of `T` is degenerate, so the first condition of
Definition 2.4.7.2 lifts every horn `Λⁿ₀`. -/
theorem IsBifibration.isLeftFibration_of_isTerminal (hp : IsBifibration p) (hT : IsTerminal T) :
    IsLeftFibration p := by
  intro n i hi
  constructor
  intro a f sq
  by_cases h0 : i = 0
  · subst h0
    exact hp.2.1 n sq (isDegenerateEdge_of_isTerminal hT _)
  · have := hp.innerFibration
    exact (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions
      (Fin.pos_iff_ne_zero.2 h0) hi)).sq_hasLift sq

/-- HTT Remark 2.4.7.4, second assertion, "only if" direction: if `S` is a point, a bifibration
`p : X ⟶ S × T` is a right fibration. -/
theorem IsBifibration.isRightFibration_of_isTerminal (hp : IsBifibration p) (hS : IsTerminal S) :
    IsRightFibration p := by
  intro n i hi
  constructor
  intro a f sq
  by_cases hl : i = Fin.last (n + 1)
  · subst hl
    exact hp.2.2 n sq (isDegenerateEdge_of_isTerminal hS _)
  · have := hp.innerFibration
    exact (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions hi
      (Fin.lt_last_iff_ne_last.2 hl))).sq_hasLift sq

open SSet.HomotopyCategory (homMk) in
/-- A left fibration `q : Z ⟶ Y` over an ∞-category lifts every horn `Λⁿₙ ⟶ Z`, `n ≥ 1`, over a
simplex of `Y` whose final edge `Δ^{n-1,n}` is degenerate. For `n = 1` the degenerate edge at the
vertex is a lift. For `n ≥ 2` the final edge of the horn lies over an identity, so it is an
equivalence of the ∞-category `Z` (HTT Proposition 2.1.1.5), and Joyal's lifting theorem for the
inner fibration `q` extends the horn. -/
theorem hasLift_lastHorn_of_isLeftFibration {Y Z : SSet.{u}} [Y.Quasicategory] {q : Z ⟶ Y}
    (hq : IsLeftFibration q) {n : ℕ} {a : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ Z}
    {g : Δ[n + 1] ⟶ Y} (sq : CommSq a (horn (n + 1) (Fin.last (n + 1))).ι q g)
    (hg : IsDegenerateEdge (stdSimplexFinalEdge n ≫ g)) : sq.HasLift := by
  have : InnerFibration q := innerFibration_of_isLeftFibration hq
  have : Z.Quasicategory := quasicategory_of_innerFibration q
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [stdSimplexFinalEdge_zero, Category.id_comp] at hg
    exact hasLift_hornOneOne_of_isDegenerateEdge sq hg
  · obtain ⟨m, rfl⟩ : ∃ m, n = 0 + m + 1 := ⟨n - 1, by omega⟩
    let E := Edge.mk'
      (yonedaEquiv (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge m ≫ a))
    have hE : IsIso (homMk (E.map q)) := by
      have h := (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isDegenerateEdge hg)
      refine (isIso_homMk_iff_of_edge_eq _ _ ?_).1 h
      rw [Edge.mk'_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        sq.w, ← Category.assoc, ← stdSimplexLastEdge, stdSimplexLastEdge_eq]
    exact LeanFormalizations.Quasicategories.hasLift_lastOuterHorn_of_invStruct q m sq
      ((isIso_homMk_iff_nonempty_invStruct E).1 (isIso_homMk_of_isLeftFibration q hq E hE))

open SSet.HomotopyCategory (homMk) in
/-- A right fibration `q : Z ⟶ Y` over an ∞-category lifts every horn `Λⁿ₀ ⟶ Z`, `n ≥ 1`, over a
simplex of `Y` whose initial edge `Δ^{0,1}` is degenerate. This is dual to
`hasLift_lastHorn_of_isLeftFibration`. -/
theorem hasLift_firstHorn_of_isRightFibration {Y Z : SSet.{u}} [Y.Quasicategory] {q : Z ⟶ Y}
    (hq : IsRightFibration q) {n : ℕ} {a : (Λ[n + 1, 0] : SSet.{u}) ⟶ Z}
    {g : Δ[n + 1] ⟶ Y} (sq : CommSq a (horn (n + 1) 0).ι q g)
    (hg : IsDegenerateEdge (stdSimplexInitialEdge n ≫ g)) : sq.HasLift := by
  have : InnerFibration q := innerFibration_of_isRightFibration hq
  have : Z.Quasicategory := quasicategory_of_innerFibration q
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [stdSimplexInitialEdge_zero, Category.id_comp] at hg
    exact hasLift_hornOneZero_of_isDegenerateEdge sq hg
  · obtain ⟨m, rfl⟩ : ∃ m, n = 0 + m + 1 := ⟨n - 1, by omega⟩
    let E := Edge.mk'
      (yonedaEquiv (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge m ≫ a))
    have hE : IsIso (homMk (E.map q)) := by
      have h := (isIso_homMk_iff_nonempty_invStruct _).2
        (nonempty_invStruct_of_isDegenerateEdge hg)
      refine (isIso_homMk_iff_of_edge_eq _ _ ?_).1 h
      rw [Edge.mk'_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        sq.w, ← Category.assoc, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
    exact LeanFormalizations.Quasicategories.hasLift_firstOuterHorn_of_invStruct q m sq
      ((isIso_homMk_iff_nonempty_invStruct E).1 (isIso_homMk_of_isRightFibration q hq E hE))

/-- HTT Remark 2.4.7.4, first assertion, "if" direction, when `S` is an ∞-category. If `T` is a
point, a left fibration `p : X ⟶ S × T` is a bifibration. The final edge of the base simplex in
the second condition is degenerate in `S × T`, so `hasLift_lastHorn_of_isLeftFibration`
applies. -/
theorem isBifibration_of_isLeftFibration [S.Quasicategory] (hT : IsTerminal T)
    (hp : IsLeftFibration p) : IsBifibration p := by
  have : T.Quasicategory := quasicategory_of_isTerminal hT
  have : (S ⊗ T).Quasicategory := quasicategory_tensor S T
  refine ⟨innerFibration_of_isLeftFibration hp,
    fun n a f sq _ ↦ (hp n 0 Fin.last_pos').sq_hasLift sq, fun n a f sq hf ↦ ?_⟩
  exact hasLift_lastHorn_of_isLeftFibration hp sq
    (isDegenerateEdge_of_fst hT (stdSimplexFinalEdge n ≫ f) (by rw [Category.assoc]; exact hf))

/-- HTT Remark 2.4.7.4, second assertion, "if" direction, when `T` is an ∞-category. If `S` is a
point, a right fibration `p : X ⟶ S × T` is a bifibration. -/
theorem isBifibration_of_isRightFibration [T.Quasicategory] (hS : IsTerminal S)
    (hp : IsRightFibration p) : IsBifibration p := by
  have : S.Quasicategory := quasicategory_of_isTerminal hS
  have : (S ⊗ T).Quasicategory := quasicategory_tensor S T
  refine ⟨innerFibration_of_isRightFibration hp, fun n a f sq hf ↦ ?_,
    fun n a f sq _ ↦ (hp n (Fin.last (n + 1)) Fin.last_pos').sq_hasLift sq⟩
  exact hasLift_firstHorn_of_isRightFibration hp sq
    (isDegenerateEdge_of_snd hS (stdSimplexInitialEdge n ≫ f) (by rw [Category.assoc]; exact hf))

/-- HTT Remark 2.4.7.4, first assertion, when `S` is an ∞-category: if `T` is a point, then `p`
is a bifibration if and only if it is a left fibration. -/
theorem isBifibration_iff_isLeftFibration [S.Quasicategory] (hT : IsTerminal T) :
    IsBifibration p ↔ IsLeftFibration p :=
  ⟨fun hp ↦ hp.isLeftFibration_of_isTerminal hT, isBifibration_of_isLeftFibration hT⟩

/-- HTT Remark 2.4.7.4, second assertion, when `T` is an ∞-category: if `S` is a point, then `p`
is a bifibration if and only if it is a right fibration. -/
theorem isBifibration_iff_isRightFibration [T.Quasicategory] (hS : IsTerminal S) :
    IsBifibration p ↔ IsRightFibration p :=
  ⟨fun hp ↦ hp.isRightFibration_of_isTerminal hS, isBifibration_of_isRightFibration hS⟩

end

end HigherToposTheory
