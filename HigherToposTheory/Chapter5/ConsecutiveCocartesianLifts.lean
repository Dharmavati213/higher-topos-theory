module

public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

/-!
# CoCartesian lifts over consecutive edges

The proof of HTT Proposition 5.2.2.6 propagates coCartesian lifts from the
two short edges of a triangle to its long edge. Over any standard simplex,
the same argument shows that coCartesian lifts over consecutive edges
suffice. For a Cartesian fibration, the consecutive-edge tests can be
made in the actual edge pullbacks by HTT Corollary 5.2.2.4
(April 2017, printed pp. 341–342,
[PDF pp. 359–360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=359)).
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Each vertex over the source of the given edge admits a coCartesian lift
of that edge with the chosen source. -/
abbrev HasCocartesianLiftsOver {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) : Prop :=
  ∀ x : (Δ[0] : SSet.{u}) ⟶ X, x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ e →
    ∃ l : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ (1 : Fin 2) ≫ l = x ∧ l ≫ p = e ∧ IsCocartesianEdge p l

private theorem hasCocartesianLiftsOver_degenerate {X S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p]
    (v : (Δ[0] : SSet.{u}) ⟶ S) : HasCocartesianLiftsOver p (stdSimplex.σ 0 ≫ v) := by
  intro x hx
  have hδσ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have hx' : x ≫ p = v := by simpa only [← Category.assoc, hδσ, Category.id_comp] using hx
  let y := SSet.yonedaEquiv x
  have hy : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) = x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨SSet.const y, (SSet.comp_const _ _).trans hy, ?_, ?_⟩
  · rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) y, Category.assoc, hy, hx']
  · exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p y)

private theorem hasCocartesianLiftsOver_long {X S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ S)
    (h01 : HasCocartesianLiftsOver p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h12 : HasCocartesianLiftsOver p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    HasCocartesianLiftsOver p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  intro x hx
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
    CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)
  have hMiddle : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)
  obtain ⟨l, hlx, hlp, hl⟩ := h01 x (by
    rw [← Category.assoc, ← hSource, Category.assoc]
    exact hx)
  obtain ⟨r, hry, hrp, hr⟩ := h12 (stdSimplex.δ 0 ≫ l) (by
    rw [Category.assoc, hlp, ← Category.assoc, ← Category.assoc, hMiddle])
  let a := horn₂₁.isPushout.desc l r hry.symm
  have ha₀ : horn₂₁.ι₀₁ ≫ a = l := horn₂₁.isPushout.inl_desc _ _ _
  have ha₁ : horn₂₁.ι₁₂ ≫ a = r := horn₂₁.isPushout.inr_desc _ _ _
  have hδ₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq a (horn 2 1).ι p σ := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₀, ← Category.assoc, hδ₂, hlp]
    · rw [← Category.assoc, ha₁, ← Category.assoc, hδ₀, hrp]⟩
  have hi := innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)
  obtain ⟨T⟩ := ((hi p (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  have hT₂ : stdSimplex.δ (2 : Fin 3) ≫ T.l = l := by
    rw [← hδ₂, Category.assoc, T.fac_left, ha₀]
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T.l = r := by
    rw [← hδ₀, Category.assoc, T.fac_left, ha₁]
  refine ⟨stdSimplex.δ 1 ≫ T.l, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hSource, Category.assoc, hT₂, hlx]
  · rw [Category.assoc, T.fac_right]
  · apply (isCocartesianEdge_iff_shared _ _).2
    exact (LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
      p T.l (by rw [hT₂]; exact (isCocartesianEdge_iff_shared _ _).1 hl)).1
        (by rw [hT₀]; exact (isCocartesianEdge_iff_shared _ _).1 hr)

/-- The edge from vertex `i` to its successor in a standard simplex. -/
abbrev consecutiveSimplexEdge {n : ℕ} (i : Fin n) : (Δ[1] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.mkOfLe i.castSucc i.succ (Fin.castSucc_le_succ i))

private abbrev ordinalEdge {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) : (Δ[1] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.mkOfLe a b h)

private def ordinalTriangle {n : ℕ} {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    (Δ[2] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.mkHom
    { toFun := ![a, b, c]
      monotone' := by
        apply Fin.monotone_iff_le_succ.2
        intro i
        fin_cases i
        · exact hab
        · exact hbc })

private theorem ordinalTriangle_face_two {n : ℕ} {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    stdSimplex.δ (2 : Fin 3) ≫ ordinalTriangle hab hbc = ordinalEdge hab := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem ordinalTriangle_face_zero {n : ℕ} {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    stdSimplex.δ (0 : Fin 3) ≫ ordinalTriangle hab hbc = ordinalEdge hbc := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem ordinalTriangle_face_one {n : ℕ} {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    stdSimplex.δ (1 : Fin 3) ≫ ordinalTriangle hab hbc = ordinalEdge (hab.trans hbc) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

private theorem hasCocartesianLiftsOver_ordinal_refl {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    [InnerFibration p] (a : Fin (n + 1)) : HasCocartesianLiftsOver p (ordinalEdge (le_rfl : a ≤ a)) := by
  have h : ordinalEdge (le_rfl : a ≤ a) = stdSimplex.σ 0 ≫
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a) := by
    change stdSimplex.map (SimplexCategory.mkOfLe a a _) =
      stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, SimplexCategory.mkOfLe_refl,
      SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1)),
      SimplexCategory.const_comp]
    rfl
  rw [h]
  exact hasCocartesianLiftsOver_degenerate p _

/-- An inner fibration over a standard simplex is coCartesian once
coCartesian lifts exist over all of its consecutive edges. -/
theorem isCocartesianFibration_of_consecutive_lifts {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) [InnerFibration p]
    (h : ∀ i : Fin n, HasCocartesianLiftsOver p (consecutiveSimplexEdge i)) :
    IsCocartesianFibration p := by
  have lifts (b : Fin (n + 1)) : ∀ (a : Fin (n + 1)) (hab : a ≤ b),
      HasCocartesianLiftsOver p (ordinalEdge hab) := by
    induction b using Fin.induction with
    | zero =>
      intro a hab
      obtain rfl : a = 0 := le_antisymm hab (Fin.zero_le a)
      exact hasCocartesianLiftsOver_ordinal_refl p _
    | succ b ih =>
      intro a hab
      rcases eq_or_lt_of_le hab with rfl | hab'
      · exact hasCocartesianLiftsOver_ordinal_refl p _
      · have hToPred : a ≤ b.castSucc := by
          change a.val < b.val + 1 at hab'
          change a.val ≤ b.val
          omega
        have hPred : b.castSucc ≤ b.succ := Fin.castSucc_le_succ b
        let σ := ordinalTriangle hToPred hPred
        have h01 : HasCocartesianLiftsOver p (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
          rw [ordinalTriangle_face_two]
          exact ih a hToPred
        have h12 : HasCocartesianLiftsOver p (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
          rw [ordinalTriangle_face_zero]
          exact h b
        have hLong := hasCocartesianLiftsOver_long p σ h01 h12
        rw [ordinalTriangle_face_one] at hLong
        exact hLong
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge p).2 ⟨inferInstance, fun e ↦ ?_⟩
  rw [stdSimplex_edge_eq_mkOfLe e]
  apply lifts

/-- A Cartesian fibration over a standard simplex is coCartesian exactly when
its pullback to each consecutive edge is coCartesian. This supplies the
long-edge lift argument of HTT Proposition 5.2.2.6. -/
theorem IsCartesianFibration.isCocartesianFibration_iff_consecutive_pullbacks
    {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]} (hp : IsCartesianFibration p) :
    IsCocartesianFibration p ↔
      ∀ i : Fin n, IsCocartesianFibration (pullback.snd p (consecutiveSimplexEdge i)) := by
  constructor
  · intro hc i
    exact (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p (consecutiveSimplexEdge i))
        ((isCocartesianFibration_iff_shared p).1 hc))
  · intro h
    let : InnerFibration p := hp.innerFibration
    apply isCocartesianFibration_of_consecutive_lifts p
    intro i x hx
    let t := consecutiveSimplexEdge i
    let y := pullback.lift x (stdSimplex.δ (1 : Fin 2)) hx
    have hy : y ≫ pullback.snd p t = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _ := by
      rw [pullback.lift_snd, Category.comp_id]
    obtain ⟨l, hlx, hlp, hl⟩ :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 (h i)).2 (𝟙 _) y hy
    refine ⟨l ≫ pullback.fst p t, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hlx, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hlp, Category.id_comp]
    · exact (hp.isCocartesianEdge_iff_isLocallyCocartesianEdge _).2
        ((isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p t) l).1
          hl.isLocallyCocartesianEdge)

end HigherToposTheory
