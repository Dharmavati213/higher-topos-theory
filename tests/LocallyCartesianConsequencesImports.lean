import HigherToposTheory.Chapter2.LocallyCartesianConsequences

/-!
Narrow-import regressions for HTT Corollary 2.4.2.10, Proposition 2.4.2.11 and Remarks 2.4.2.13
and 2.4.2.14. Run with
`lake env lean -DwarningAsError=true tests/LocallyCartesianConsequencesImports.lean` after
building the Book.
-/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianConsequencesImportTests

noncomputable section

/-! Triangles on Cartesian and locally Cartesian edges. -/

example {X S : SSet.{u}} {p : X ⟶ S} {g : (Δ[1] : SSet.{u}) ⟶ X} (hg : IsCartesianEdge p g)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hfg : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g)
    (c : (Δ[2] : SSet.{u}) ⟶ S) (hc₀ : stdSimplex.δ 0 ≫ c = g ≫ p)
    (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 0 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧ σ ≫ p = c :=
  hg.exists_triangle f hfg c hc₀ hc₁

example {X S : SSet.{u}} {p : X ⟶ S} {g : (Δ[1] : SSet.{u}) ⟶ X}
    (hg : IsLocallyCartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) (hp : f ≫ p = g ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧
      σ ≫ p = stdSimplex.σ 0 ≫ g ≫ p :=
  hg.exists_triangle f hfg hp

/-! Corollary 2.4.2.10. -/

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    IsCartesianFibration p ↔
      ∀ n ≤ 2, ∀ c : Δ[n] ⟶ S, IsCartesianFibration (pullback.snd p c) :=
  isCartesianFibration_iff_forall_stdSimplex p

/-! Proposition 2.4.2.11. -/

section Fiberwise

variable {X Y S : SSet.{u}} {r : X ⟶ Y} {q : Y ⟶ S} {p : X ⟶ S}

example (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S) :
    IsPullback (pullback.fst p g) (baseChangeMap w g) r (pullback.fst q g) :=
  isPullback_baseChangeMap w g

example (w : r ≫ q = p) [InnerFibration r] {T : SSet.{u}} (g : T ⟶ S) :
    InnerFibration (baseChangeMap w g) :=
  innerFibration_baseChangeMap w g

example (w : r ≫ q = p) {T : SSet.{u}} (g : T ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ pullback p g) :
    IsLocallyCartesianEdge (baseChangeMap w g) e ↔
      IsLocallyCartesianEdge r (e ≫ pullback.fst p g) :=
  isLocallyCartesianEdge_baseChangeMap_iff w g e

example (w : r ≫ q = p) [InnerFibration r] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hσ : σ ≫ p = stdSimplex.σ 0 ≫ (stdSimplex.δ 1 ≫ σ) ≫ p)
    (h₀ : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ))
    (h₀r : IsLocallyCartesianEdge q ((stdSimplex.δ 0 ≫ σ) ≫ r)) :
    IsLocallyCartesianEdge r (stdSimplex.δ 2 ≫ σ) ↔
      IsLocallyCartesianEdge r (stdSimplex.δ 1 ≫ σ) :=
  isLocallyCartesianEdge_first_iff_long_of_fiberwise w σ hσ h₀ h₀r

example (w : r ≫ q = p) (hp : IsLocallyCartesianFibration p) [InnerFibration r]
    (h2 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e →
      IsLocallyCartesianEdge q (e ≫ r))
    (h3 : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, IsLocallyCartesianFibration (baseChangeMap w s)) :
    IsLocallyCartesianFibration r :=
  isLocallyCartesianFibration_of_fiberwise w hp h2 h3

-- The full statement, with the source's hypothesis that `q` is a locally Cartesian fibration.
example (w : r ≫ q = p) (hp : IsLocallyCartesianFibration p)
    (_hq : IsLocallyCartesianFibration q) [InnerFibration r]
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
  isLocallyCartesianFibration_and_isLocallyCartesianEdge_iff_of_fiberwise w hp h2 h3

end Fiberwise

/-! Remark 2.4.2.13. -/

example {X D : SSet.{u}} [D.Quasicategory] (p : X ⟶ D) [InnerFibration p]
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsLocallyCartesianEdge p e) (t : (Δ[2] : SSet.{u}) ⟶ X)
    (ht₀ : IsCartesianEdge p (stdSimplex.δ 0 ≫ t)) (ht₁ : stdSimplex.δ 1 ≫ t = e)
    (htq : t ≫ p = stdSimplex.σ 0 ≫ e ≫ p) : IsCartesianEdge p e :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_triangle p he t ht₀ ht₁ htq

example {X D : SSet.{u}} [D.Quasicategory] {p : X ⟶ D} [InnerFibration p]
    {f f' : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsLocallyCartesianEdge p f)
    (hf' : IsCartesianEdge p f') (h₀ : stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ f)
    (h₁ : f' ≫ p = f ≫ p) : IsCartesianEdge p f :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge_of_quasicategory hf hf' h₀ h₁

example {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p] {f f' : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsLocallyCartesianEdge p f) (hf' : IsCartesianEdge p f')
    (h₀ : stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ f) (h₁ : f' ≫ p = f ≫ p) :
    IsCartesianEdge p f :=
  isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge hf hf' h₀ h₁

/-! Remark 2.4.2.14. -/

example {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ))
    (hh : IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) {f' : (Δ[1] : SSet.{u}) ⟶ X}
    (hf' : IsCartesianEdge p f') (h₀ : stdSimplex.δ 0 ≫ f' = stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ)
    (h₁ : f' ≫ p = (stdSimplex.δ 2 ≫ σ) ≫ p) :
    IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) :=
  isCartesianEdge_first_of_isLocallyCartesianEdge_long σ hg hh hf' h₀ h₁

example {X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ))
    (hf : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ)) {h' : (Δ[1] : SSet.{u}) ⟶ X}
    (hh' : IsCartesianEdge p h') (h₀ : stdSimplex.δ 0 ≫ h' = stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ σ)
    (h₁ : h' ≫ p = (stdSimplex.δ 1 ≫ σ) ≫ p) :
    IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  isCartesianEdge_long_of_isLocallyCartesianEdge_first σ hg hf hh' h₀ h₁

-- The final sentence of the remark.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔ IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  hp.isCartesianEdge_first_iff_long σ hg

end

end LocallyCartesianConsequencesImportTests
