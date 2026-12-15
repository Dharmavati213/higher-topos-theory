module

public import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn

/-!
# Consequences of the locally Cartesian criterion

HTT Corollary 2.4.2.10, Proposition 2.4.2.11 and Remarks 2.4.2.13 and 2.4.2.14
(April 9, 2017, printed pp. 125–127,
[PDF pp. 143–145](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=143)).

## Triangles on Cartesian and locally Cartesian edges

Remark 2.4.1.4 in dimension two says that a horn `Λ²₂` whose final edge `g` is `p`-Cartesian
extends over every 2-simplex of the base (`IsCartesianEdge.exists_triangle`). After base change
along `p(g)`, a locally Cartesian edge `g` and an edge `f` with the same target and image span
a 2-simplex over `s₀(p(g))` (`IsLocallyCartesianEdge.exists_triangle`).

## Corollary 2.4.2.10

Following the source, the base changes along edges make `p` a locally Cartesian fibration.
The base changes along 2-simplices give condition (2) of Proposition 2.4.2.8, by Remark
2.4.1.12 (`isCartesianFibration_iff_forall_stdSimplex`).

## Proposition 2.4.2.11

For `r : X ⟶ Y` over `S`, `baseChangeMap w g : X ×_S T ⟶ Y ×_S T` is the map induced by `r`
on base changes along `g : T ⟶ S`. It is a base change of `r` (`isPullback_baseChangeMap`).
Over a vertex `s` of `S` it is the map of fibers `r_s : X_s ⟶ Y_s`, and over `p(e)` it is the
base change along `Δ¹` of the source proof.

Let `σ` be a 2-simplex of `X` over `s₀(p(e))`, with `e = d₁σ`, whose last edge `e'' = d₀σ` is
locally `p`-Cartesian with `r(e'')` locally `q`-Cartesian. Following the source, after base
change along `p(e)` the edge `e''` is Cartesian for `p = q ∘ r` and `r(e'')` is Cartesian for
`q`, so `e''` is `r`-Cartesian by Proposition 2.4.1.3 (3). By Lemma 2.4.2.7 (1) ⇒ (2) and
Remark 2.4.1.12, `d₂σ` is locally `r`-Cartesian if and only if `e` is
(`isLocallyCartesianEdge_first_iff_long_of_fiberwise`). The "if" direction of the
characterization and the construction of locally `r`-Cartesian lifts follow as in the source
(`isLocallyCartesianFibration_of_fiberwise`).

For the "only if" direction the source uses that locally `r`-Cartesian lifts are unique up to
equivalence. We use the same equivalence instead: for a locally `r`-Cartesian edge `e`, a locally
`p`-Cartesian edge `e''` with the target and image of `e` gives a 2-simplex `σ` over `s₀(p(e))`
with `d₀σ = e''` and `d₁σ = e`, and then `d₂σ` is locally `r`-Cartesian
(`isLocallyCartesianEdge_iff_exists_fiberwise`).

The source assumes that `q` is a locally Cartesian fibration. The proof does not use it: over
`Δ¹`, an edge over the identity is Cartesian as soon as it is locally Cartesian. The
characterization also holds without hypothesis (3) on the maps of fibers.

## Remarks 2.4.2.13 and 2.4.2.14

Remark 2.4.2.13 is proved over a quasicategory base as in the source, and over an arbitrary
base by testing Remark 2.4.1.4 after base change to standard simplices. The edge `f` factors as
`f̃ ∘ g` over `s₀(p(f))`. In the base change along `p(f)`, the edge `g` is Cartesian by
Proposition 2.4.1.7 and lies over a degenerate edge, so it is an equivalence
(Proposition 2.4.1.5). Its image `g` in `X` is then an equivalence, hence `p`-Cartesian, and
`f` is `p`-Cartesian by Proposition 2.4.1.7 over the simplex. The source cites
Proposition 2.4.2.8 for this last step. This argument is shared with Proposition 2.4.2.8
(1) ⇒ (3) (`isCartesianEdge_of_isLocallyCartesianEdge_of_triangle`).

For Remark 2.4.2.14, Lemma 2.4.2.7 (1) ⇒ (2) holds for every inner fibration
(`isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last`), so the source's reduction
to `X ×_S Δ² ⟶ Δ²` is not needed. Its final sentence, for a Cartesian fibration, is
`IsCartesianFibration.isCartesianEdge_first_iff_long`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Simplicial identities -/

private theorem stdSimplex_δ_zero_comp_σ_zero :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ from
    SimplexCategory.δ_comp_σ_self' rfl, CategoryTheory.Functor.map_id]

private theorem stdSimplex_δ_one_comp_σ_zero :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ from
    SimplexCategory.δ_comp_σ_succ' rfl, CategoryTheory.Functor.map_id]

private theorem stdSimplex_δ_two_comp_σ_zero :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide))

/-- The middle vertex of `Δ²`, as the target of `δ 2` and the source of `δ 0`. -/
private theorem stdSimplex_δ_zero_comp_δ_two :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

/-- The final vertex of `Δ²`, as the target of `δ 1` and of `δ 0`. -/
private theorem stdSimplex_δ_zero_comp_δ_one :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

/-! ### Triangles on Cartesian and locally Cartesian edges -/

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

/-- A locally `p`-Cartesian edge `g` and an edge `f` with the same target and the same image
span a 2-simplex `σ` with `d₀σ = g` and `d₁σ = f` over the degenerate 2-simplex `s₀(p(g))`.
Its first edge `d₂σ` lies over the degenerate edge at the source of `p(g)`. This is
`IsCartesianEdge.exists_triangle` in the base change along `p(g)`. -/
theorem IsLocallyCartesianEdge.exists_triangle {X S : SSet.{u}} {p : X ⟶ S}
    {g : (Δ[1] : SSet.{u}) ⟶ X} (hg : IsLocallyCartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) (hp : f ≫ p = g ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧
      σ ≫ p = stdSimplex.σ 0 ≫ g ≫ p := by
  let f₁ : (Δ[1] : SSet.{u}) ⟶ pullback p (g ≫ p) :=
    pullback.lift f (𝟙 _) (by rw [Category.id_comp, hp])
  obtain ⟨σ₁, h₀, h₁, h₂⟩ := IsCartesianEdge.exists_triangle (p := pullback.snd p (g ≫ p)) hg f₁
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hfg]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd])
    (stdSimplex.σ 0) (by rw [pullback.lift_snd, stdSimplex_δ_zero_comp_σ_zero])
    (by rw [pullback.lift_snd, stdSimplex_δ_one_comp_σ_zero])
  refine ⟨σ₁ ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, pullback.lift_fst]
  · rw [← Category.assoc, h₁, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₂]

/-! ### Corollary 2.4.2.10 -/

/-- HTT Corollary 2.4.2.10. An inner fibration `p : X ⟶ S` is a Cartesian fibration if and
only if every base change `X ×_S Δⁿ ⟶ Δⁿ` along a simplex `Δ[n] ⟶ S` with `n ≤ 2` is a
Cartesian fibration. As in the source, the base changes along edges make `p` a locally
Cartesian fibration, and those along 2-simplices give condition (2) of Proposition 2.4.2.8 by
Remark 2.4.1.12. -/
theorem isCartesianFibration_iff_forall_stdSimplex {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] :
    IsCartesianFibration p ↔
      ∀ n ≤ 2, ∀ c : Δ[n] ⟶ S, IsCartesianFibration (pullback.snd p c) := by
  refine ⟨fun hp n _ c ↦ isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p c) hp,
    fun h ↦ ?_⟩
  have hloc : IsLocallyCartesianFibration p := ⟨inferInstance, fun e ↦ h 1 (by omega) e⟩
  refine (hloc.isCartesianFibration_tfae.out 1 2).2 fun σ h₂ h₀ ↦ ?_
  have pb := IsPullback.of_hasPullback p (σ ≫ p)
  let σ₂ : (Δ[2] : SSet.{u}) ⟶ pullback p (σ ≫ p) :=
    pullback.lift σ (𝟙 _) (Category.id_comp _).symm
  have key (i : Fin 3) : IsLocallyCartesianEdge p (stdSimplex.δ i ≫ σ) ↔
      IsLocallyCartesianEdge (pullback.snd p (σ ≫ p)) (stdSimplex.δ i ≫ σ₂) := by
    rw [isLocallyCartesianEdge_iff_of_isPullback pb, Category.assoc, pullback.lift_fst]
  rw [key] at h₂ h₀ ⊢
  exact (h 2 le_rfl (σ ≫ p)).isLocallyCartesianEdge_long σ₂ h₂ h₀

/-! ### Proposition 2.4.2.11 -/

section Fiberwise

variable {X Y S : SSet.{u}} {r : X ⟶ Y} {q : Y ⟶ S} {p : X ⟶ S}

/-- For `r : X ⟶ Y` over `S`, with `r ≫ q = p`, the map `X ×_S T ⟶ Y ×_S T` induced by `r` on
the base changes along `g : T ⟶ S`. For a vertex `s : Δ[0] ⟶ S` it is the map of fibers
`r_s : X_s ⟶ Y_s` of HTT Proposition 2.4.2.11 (3). -/
def baseChangeMap (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S) : pullback p g ⟶ pullback q g :=
  pullback.lift (pullback.fst p g ≫ r) (pullback.snd p g) (by
    rw [Category.assoc, w, pullback.condition])

@[reassoc (attr := simp)]
theorem baseChangeMap_fst (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S) :
    baseChangeMap w g ≫ pullback.fst q g = pullback.fst p g ≫ r :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeMap_snd (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S) :
    baseChangeMap w g ≫ pullback.snd q g = pullback.snd p g :=
  pullback.lift_snd _ _ _

/-- The map `X ×_S T ⟶ Y ×_S T` induced by `r` is a base change of `r`, by pasting. -/
theorem isPullback_baseChangeMap (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S) :
    IsPullback (pullback.fst p g) (baseChangeMap w g) r (pullback.fst q g) :=
  IsPullback.of_bot (by
      rw [baseChangeMap_snd, w]
      exact IsPullback.of_hasPullback p g)
    (baseChangeMap_fst w g).symm (IsPullback.of_hasPullback q g)

/-- The map `X ×_S T ⟶ Y ×_S T` induced by an inner fibration `r` is an inner fibration. -/
theorem innerFibration_baseChangeMap (w : r ≫ q = p) [InnerFibration r] {T : SSet.{u}}
    (g : T ⟶ S) : InnerFibration (baseChangeMap w g) :=
  (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_baseChangeMap w g)
      ((innerFibration_iff r).1 inferInstance))

/-- Remark 2.4.1.12 for `X ×_S T ⟶ Y ×_S T`: an edge is locally Cartesian for the induced map
if and only if its image in `X` is locally `r`-Cartesian. For the fibers `r_s`, this identifies
condition (iii) of HTT Proposition 2.4.2.11 with being locally `r`-Cartesian. -/
theorem isLocallyCartesianEdge_baseChangeMap_iff (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ pullback p g) :
    IsLocallyCartesianEdge (baseChangeMap w g) e ↔
      IsLocallyCartesianEdge r (e ≫ pullback.fst p g) :=
  isLocallyCartesianEdge_iff_of_isPullback (isPullback_baseChangeMap w g) e

/-- The main step of the proof of HTT Proposition 2.4.2.11. Let `σ` be a 2-simplex of `X` with
`p(σ) = s₀(p(e))` for its long edge `e = d₁σ`. Suppose that its last edge `e'' = d₀σ` is locally
`p`-Cartesian and that `r(e'')` is locally `q`-Cartesian. Then its first edge `e' = d₂σ` is
locally `r`-Cartesian if and only if `e` is.

After base change along `p(e)`, the edge `e''` lies over the identity of `Δ¹`, so it is
Cartesian for `p` and `r(e'')` is Cartesian for `q`. Hence `e''` is Cartesian for the base
change of `r` (Proposition 2.4.1.3 (3)), and Lemma 2.4.2.7 (1) ⇒ (2) and Remark 2.4.1.12
apply. -/
theorem isLocallyCartesianEdge_first_iff_long_of_fiberwise (w : r ≫ q = p) [InnerFibration r]
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hσ : σ ≫ p = stdSimplex.σ 0 ≫ (stdSimplex.δ 1 ≫ σ) ≫ p)
    (h₀ : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ))
    (h₀r : IsLocallyCartesianEdge q ((stdSimplex.δ 0 ≫ σ) ≫ r)) :
    IsLocallyCartesianEdge r (stdSimplex.δ 2 ≫ σ) ↔
      IsLocallyCartesianEdge r (stdSimplex.δ 1 ≫ σ) := by
  let b := (stdSimplex.δ 1 ≫ σ) ≫ p
  let r₁ := baseChangeMap w b
  have : InnerFibration r₁ := innerFibration_baseChangeMap w b
  let σ₁ : (Δ[2] : SSet.{u}) ⟶ pullback p b := pullback.lift σ (stdSimplex.σ 0) hσ
  have key (i : Fin 3) : IsLocallyCartesianEdge r (stdSimplex.δ i ≫ σ) ↔
      IsLocallyCartesianEdge r₁ (stdSimplex.δ i ≫ σ₁) := by
    rw [isLocallyCartesianEdge_baseChangeMap_iff, Category.assoc, pullback.lift_fst]
  have hσ₀ : (stdSimplex.δ 0 ≫ σ₁) ≫ pullback.snd p b = 𝟙 _ := by
    rw [Category.assoc, pullback.lift_snd, stdSimplex_δ_zero_comp_σ_zero]
  have hp₁ : IsCartesianEdge (pullback.snd p b) (stdSimplex.δ 0 ≫ σ₁) :=
    isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ _ hσ₀ (by
      rw [isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p b),
        Category.assoc, pullback.lift_fst]
      exact h₀)
  have hq₁ : IsCartesianEdge (pullback.snd q b) ((stdSimplex.δ 0 ≫ σ₁) ≫ r₁) :=
    isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ _
      (by rw [Category.assoc, baseChangeMap_snd, hσ₀]) (by
        rw [isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q b),
          Category.assoc, baseChangeMap_fst, ← Category.assoc, Category.assoc _ σ₁,
          pullback.lift_fst]
        exact h₀r)
  have hr₁ : IsCartesianEdge r₁ (stdSimplex.δ 0 ≫ σ₁) :=
    isCartesianEdge_of_isCartesianEdge_comp r₁ (pullback.snd q b) _ hq₁ (by
      rw [baseChangeMap_snd]
      exact hp₁)
  rw [key, key]
  exact isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last r₁ σ₁ hr₁

/-- HTT Proposition 2.4.2.11, the 2-simplex characterization of locally `r`-Cartesian edges.
Let `r : X ⟶ Y` be an inner fibration over `S`, with `r ≫ q = p`, where `p` is a locally
Cartesian fibration and `r` carries locally `p`-Cartesian edges to locally `q`-Cartesian edges.
An edge `e : x ⟶ x''` of `X` is locally `r`-Cartesian if and only if there is a 2-simplex `σ`
with `d₁σ = e` such that
1. `p(σ) = s₀(p(e))`;
2. `e'' = d₀σ` is locally `p`-Cartesian;
3. `d₂σ` is locally `r_{p(x)}`-Cartesian, where `r_{p(x)} : X_{p(x)} ⟶ Y_{p(x)}` is the map of
   fibers over the source `p(x)` of `p(e)`. By (1), `d₂σ` lies over the degenerate edge at
   `p(x)`, so it is the image of an edge `e'` of the fiber `X_{p(x)}`; condition (3) asks that
   `e'` be locally `r_{p(x)}`-Cartesian.

The source assumes in addition that `q` is a locally Cartesian fibration and that each `r_s` is
a locally Cartesian fibration. The characterization does not need these hypotheses. -/
theorem isLocallyCartesianEdge_iff_exists_fiberwise (w : r ≫ q = p)
    (hp : IsLocallyCartesianFibration p) [InnerFibration r]
    (h2 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e →
      IsLocallyCartesianEdge q (e ≫ r))
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCartesianEdge r e ↔
      ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ σ = e ∧
        σ ≫ p = stdSimplex.σ 0 ≫ e ≫ p ∧ IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) ∧
        ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ 1 ≫ e ≫ p),
          e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
            IsLocallyCartesianEdge (baseChangeMap w (stdSimplex.δ 1 ≫ e ≫ p)) e' := by
  have := hp.innerFibration
  constructor
  · intro he
    obtain ⟨e'', h0, h1, he''⟩ :=
      (isLocallyCartesianFibration_iff p).1 hp (e ≫ p) (stdSimplex.δ 0 ≫ e) (Category.assoc _ _ _)
    obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := IsLocallyCartesianEdge.exists_triangle he'' e h0.symm h1.symm
    have hσ : σ ≫ p = stdSimplex.σ 0 ≫ (stdSimplex.δ 1 ≫ σ) ≫ p := by rw [hσp, hσ₁, h1]
    have h₂ : IsLocallyCartesianEdge r (stdSimplex.δ 2 ≫ σ) := by
      refine (isLocallyCartesianEdge_first_iff_long_of_fiberwise w σ hσ ?_ ?_).2 (by rwa [hσ₁])
      · rw [hσ₀]
        exact he''
      · rw [hσ₀]
        exact h2 _ he''
    refine ⟨σ, hσ₁, by rw [hσp, h1], by rw [hσ₀]; exact he'',
      pullback.lift (stdSimplex.δ 2 ≫ σ) (stdSimplex.σ 0) ?_, pullback.lift_fst _ _ _, ?_⟩
    · rw [Category.assoc, hσp, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, h1,
        Category.assoc]
    · rw [isLocallyCartesianEdge_baseChangeMap_iff, pullback.lift_fst]
      exact h₂
  · rintro ⟨σ, rfl, hσ, h₀, e', he', h₃⟩
    rw [isLocallyCartesianEdge_baseChangeMap_iff, he'] at h₃
    exact (isLocallyCartesianEdge_first_iff_long_of_fiberwise w σ hσ h₀ (h2 _ h₀)).1 h₃

/-- HTT Proposition 2.4.2.11, first assertion. Let `r : X ⟶ Y` be an inner fibration over `S`,
with `r ≫ q = p`, such that `p` is a locally Cartesian fibration, `r` carries locally
`p`-Cartesian edges to locally `q`-Cartesian edges, and every map of fibers
`r_s : X_s ⟶ Y_s` is a locally Cartesian fibration. Then `r` is a locally Cartesian fibration.

Following the source, let `e₀ : y ⟶ r(x'')` be an edge of `Y`. Choose a locally `p`-Cartesian
lift `e'' : x' ⟶ x''` of `q(e₀)`, a 2-simplex `τ` of `Y` over `s₀(q(e₀))` with `d₀τ = r(e'')` and
`d₁τ = e₀`, and a locally `r_s`-Cartesian lift `e' : x ⟶ x'` of `d₂τ` in the fiber over the
source `s` of `q(e₀)`. A 2-simplex `σ` of `X` over `τ` with `d₂σ = e'` and `d₀σ = e''` exists
because `r` is an inner fibration, and `d₁σ` is a locally `r`-Cartesian lift of `e₀`. The
source writes `e₀ : y ⟶ p(x'')` and asks for `σ` with `p(d₁σ) = q(e₀)`; a lift of `e₀` needs
`r(d₁σ) = e₀`, which this construction gives.

The source also assumes that `q` is a locally Cartesian fibration; the proof does not use it. -/
theorem isLocallyCartesianFibration_of_fiberwise (w : r ≫ q = p)
    (hp : IsLocallyCartesianFibration p) [InnerFibration r]
    (h2 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e →
      IsLocallyCartesianEdge q (e ≫ r))
    (h3 : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, IsLocallyCartesianFibration (baseChangeMap w s)) :
    IsLocallyCartesianFibration r := by
  have := hp.innerFibration
  refine (isLocallyCartesianFibration_iff r).2 fun e₀ x hx ↦ ?_
  -- A locally `p`-Cartesian lift `e''` of `q(e₀)` with target `x`.
  obtain ⟨e'', he''₀, he''₁, he''⟩ := (isLocallyCartesianFibration_iff p).1 hp (e₀ ≫ q) x (by
    rw [← w, ← Category.assoc, hx, Category.assoc])
  -- A 2-simplex `τ` of `Y` over `s₀(q(e₀))` with `d₀τ = r(e'')` and `d₁τ = e₀`.
  obtain ⟨τ, hτ₀, hτ₁, hτq⟩ := IsLocallyCartesianEdge.exists_triangle (h2 e'' he'') e₀
    (by rw [← Category.assoc, he''₀, hx]) (by rw [Category.assoc, w, he''₁])
  -- The fiber over the source `s` of `q(e₀)`.
  let s : (Δ[0] : SSet.{u}) ⟶ S := stdSimplex.δ 1 ≫ e₀ ≫ q
  have : InnerFibration (baseChangeMap w s) := (h3 s).innerFibration
  let u : (Δ[1] : SSet.{u}) ⟶ pullback q s := pullback.lift (stdSimplex.δ 2 ≫ τ) (stdSimplex.σ 0)
    (by
      rw [Category.assoc, hτq, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc,
        Category.assoc, w, he''₁])
  let x' : (Δ[0] : SSet.{u}) ⟶ pullback p s := pullback.lift (stdSimplex.δ 1 ≫ e'') (𝟙 _) (by
    rw [Category.id_comp, Category.assoc, he''₁])
  obtain ⟨e', he'₀, he'₁, he'⟩ := (isLocallyCartesianFibration_iff (baseChangeMap w s)).1 (h3 s)
    u x' (by
      apply pullback.hom_ext
      · simp only [Category.assoc, baseChangeMap_fst, u, x', pullback.lift_fst,
          pullback.lift_fst_assoc]
        rw [← hτ₀, ← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_comp_δ_two]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- A 2-simplex `σ` of `X` over `τ` with `d₂σ = e'` and `d₀σ = e''`.
  have he'x : stdSimplex.δ 0 ≫ e' ≫ pullback.fst p s = stdSimplex.δ 1 ≫ e'' := by
    rw [← Category.assoc, he'₀, pullback.lift_fst]
  have he'r : (e' ≫ pullback.fst p s) ≫ r = stdSimplex.δ 2 ≫ τ := by
    rw [Category.assoc, ← baseChangeMap_fst w s, ← Category.assoc, he'₁, pullback.lift_fst]
  let H := horn₂₁.isPushout.{u}
  let d := H.desc (e' ≫ pullback.fst p s) e'' he'x
  have sq : CommSq d (horn 2 1).ι r τ := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, he'r, ← Category.assoc, horn.ι_ι]
    · rw [← Category.assoc, H.inr_desc, ← hτ₀, ← Category.assoc, horn.ι_ι]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations r) _ (horn_ι_mem_innerHornInclusions
    (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2))).sq_hasLift sq
    |>.exists_lift
  have hl₂ : stdSimplex.δ 2 ≫ l.l = e' ≫ pullback.fst p s := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left, H.inl_desc]
  have hl₀ : stdSimplex.δ 0 ≫ l.l = e'' := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left, H.inr_desc]
  have hl₁ : (stdSimplex.δ 1 ≫ l.l) ≫ r = e₀ := by rw [Category.assoc, l.fac_right, hτ₁]
  have hσ : l.l ≫ p = stdSimplex.σ 0 ≫ (stdSimplex.δ 1 ≫ l.l) ≫ p := by
    have h₁ : (stdSimplex.δ 1 ≫ l.l) ≫ p = e₀ ≫ q := by rw [← w, ← Category.assoc, hl₁]
    rw [h₁, ← w, ← Category.assoc, l.fac_right, hτq, Category.assoc, w, he''₁]
  refine ⟨stdSimplex.δ 1 ≫ l.l, ?_, hl₁, ?_⟩
  · rw [← Category.assoc, stdSimplex_δ_zero_comp_δ_one, Category.assoc, hl₀, he''₀]
  · refine (isLocallyCartesianEdge_first_iff_long_of_fiberwise w l.l hσ ?_ ?_).1 ?_
    · rw [hl₀]
      exact he''
    · rw [hl₀]
      exact h2 _ he''
    · rw [hl₂, ← isLocallyCartesianEdge_baseChangeMap_iff]
      exact he'

/-- HTT Proposition 2.4.2.11. Let `r : X ⟶ Y` be an inner fibration over `S`, with `r ≫ q = p`,
such that `p` is a locally Cartesian fibration, `r` carries locally `p`-Cartesian edges to locally
`q`-Cartesian edges, and every map of fibers `r_s : X_s ⟶ Y_s` over a vertex `s` of `S` is a
locally Cartesian fibration. Then `r` is a locally Cartesian fibration, and an edge `e` of `X` is
locally `r`-Cartesian if and only if it is the long edge of a 2-simplex `σ` with
`p(σ) = s₀(p(e))` whose last edge is locally `p`-Cartesian and whose first edge is locally
`r_{p(x)}`-Cartesian in the fiber over the source `p(x)` of `p(e)`.

The source also assumes that `q` is a locally Cartesian fibration; the proof does not use it. -/
theorem isLocallyCartesianFibration_and_isLocallyCartesianEdge_iff_of_fiberwise
    (w : r ≫ q = p) (hp : IsLocallyCartesianFibration p) [InnerFibration r]
    (h2 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e →
      IsLocallyCartesianEdge q (e ≫ r))
    (h3 : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, IsLocallyCartesianFibration (baseChangeMap w s)) :
    IsLocallyCartesianFibration r ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X,
      (IsLocallyCartesianEdge r e ↔
        ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ σ = e ∧
          σ ≫ p = stdSimplex.σ 0 ≫ e ≫ p ∧ IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) ∧
          ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ 1 ≫ e ≫ p),
            e' ≫ pullback.fst _ _ = stdSimplex.δ 2 ≫ σ ∧
              IsLocallyCartesianEdge (baseChangeMap w (stdSimplex.δ 1 ≫ e ≫ p)) e') :=
  ⟨isLocallyCartesianFibration_of_fiberwise w hp h2 h3,
    isLocallyCartesianEdge_iff_exists_fiberwise w hp h2⟩

end Fiberwise

/-! ### Remark 2.4.2.13 -/

/-- HTT Remark 2.4.2.13 over a quasicategory base, following the source: `f` factors as `f̃ ∘ g`
by a 2-simplex over `s₀(p(f))`, and `isCartesianEdge_of_isLocallyCartesianEdge_of_triangle`
applies. -/
theorem isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge_of_quasicategory
    {X D : SSet.{u}} [D.Quasicategory] {p : X ⟶ D} [InnerFibration p]
    {f f' : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsLocallyCartesianEdge p f)
    (hf' : IsCartesianEdge p f') (h₀ : stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ f)
    (h₁ : f' ≫ p = f ≫ p) : IsCartesianEdge p f := by
  obtain ⟨t, ht₀, ht₁, htq⟩ := hf'.exists_triangle f h₀.symm (stdSimplex.σ 0 ≫ f ≫ p)
    (by rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp, h₁])
    (by rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp])
  exact isCartesianEdge_of_isLocallyCartesianEdge_of_triangle p hf t (by rw [ht₀]; exact hf')
    ht₁ htq

/-- HTT Remark 2.4.2.13. Let `p : X ⟶ S` be an inner fibration and `f : x ⟶ y` a locally
`p`-Cartesian edge. If some `p`-Cartesian edge `f̃ : x̃ ⟶ y` satisfies `p(f̃) = p(f)`, then `f` is
`p`-Cartesian. As in the source we reduce to a simplex as base: by Remark 2.4.1.4 it suffices to
test base changes along standard simplices (`isCartesianEdge_of_forall_stdSimplex`), and both
hypotheses are stable under base change. -/
theorem isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge {X S : SSet.{u}}
    {p : X ⟶ S} [InnerFibration p] {f f' : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsLocallyCartesianEdge p f) (hf' : IsCartesianEdge p f')
    (h₀ : stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ f) (h₁ : f' ≫ p = f ≫ p) :
    IsCartesianEdge p f := by
  apply isCartesianEdge_of_forall_stdSimplex
  intro n c hc
  have pb := IsPullback.of_hasPullback p c
  refine isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge_of_quasicategory
    (f' := pullback.lift f' (stdSimplexLastEdge n) (by rw [h₁, hc])) ?_ ?_ ?_ ?_
  · rw [isLocallyCartesianEdge_iff_of_isPullback pb, pullback.lift_fst]
    exact hf
  · refine isCartesianEdge_of_isPullback pb _ ?_
    rw [pullback.lift_fst]
    exact hf'
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact h₀
    · simp only [Category.assoc, pullback.lift_snd]
  · simp only [pullback.lift_snd]

/-! ### Remark 2.4.2.14 -/

section Triangle

variable {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)

/-- HTT Remark 2.4.2.14 (a). Let `p` be an inner fibration and `σ` a 2-simplex with edges
`f = d₂σ : x ⟶ y`, `g = d₀σ : y ⟶ z` and `h = d₁σ : x ⟶ z`, where `g` is `p`-Cartesian. If `h` is
locally `p`-Cartesian and some `p`-Cartesian edge `f̃ : x̃ ⟶ y` satisfies `p(f̃) = p(f)`, then `f`
is `p`-Cartesian. By Lemma 2.4.2.7 (1) ⇒ (2) `f` is locally `p`-Cartesian, and Remark 2.4.2.13
applies. -/
theorem isCartesianEdge_first_of_isLocallyCartesianEdge_long
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ))
    (hh : IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) {f' : (Δ[1] : SSet.{u}) ⟶ X}
    (hf' : IsCartesianEdge p f') (h₀ : stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ)
    (h₁ : f' ≫ p = (stdSimplex.δ 2 ≫ σ) ≫ p) :
    IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge
    ((isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last p σ hg).2 hh) hf' h₀ h₁

/-- HTT Remark 2.4.2.14 (b). Let `p` be an inner fibration and `σ` a 2-simplex with edges
`f = d₂σ : x ⟶ y`, `g = d₀σ : y ⟶ z` and `h = d₁σ : x ⟶ z`, where `g` is `p`-Cartesian. If `f` is
locally `p`-Cartesian and some `p`-Cartesian edge `h̃ : x̃ ⟶ z` satisfies `p(h̃) = p(h)`, then `h`
is `p`-Cartesian. By Lemma 2.4.2.7 (1) ⇒ (2) `h` is locally `p`-Cartesian, and Remark 2.4.2.13
applies. -/
theorem isCartesianEdge_long_of_isLocallyCartesianEdge_first
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ))
    (hf : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ)) {h' : (Δ[1] : SSet.{u}) ⟶ X}
    (hh' : IsCartesianEdge p h') (h₀ : stdSimplex.δ 0 ≫ h' = stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ σ)
    (h₁ : h' ≫ p = (stdSimplex.δ 1 ≫ σ) ≫ p) :
    IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge
    ((isLocallyCartesianEdge_first_iff_long_of_isCartesianEdge_last p σ hg).1 hf) hh' h₀ h₁

end Triangle

end

end HigherToposTheory
