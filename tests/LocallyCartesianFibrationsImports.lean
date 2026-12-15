import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
Narrow-import regressions for HTT Corollary 2.4.2.5, Definition 2.4.2.6 and Lemma 2.4.2.7. Run
with `lake env lean -DwarningAsError=true tests/LocallyCartesianFibrationsImports.lean` after
building the Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCartesianFibrationsImportTests

noncomputable section

/-! Cartesian edges over standard simplices. -/

example (n : ℕ) : (Δ[n] : SSet.{u}).Quasicategory := inferInstance

-- Remark 2.4.1.4 localized: it suffices to test the base changes along simplices of `S`.
example {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : ∀ (n : ℕ) (c : Δ[0 + n + 2] ⟶ S) (hc : stdSimplexLastEdge n ≫ c = e ≫ p),
      IsCartesianEdge (pullback.snd p c) (pullback.lift e (stdSimplexLastEdge n) hc.symm)) :
    IsCartesianEdge p e :=
  isCartesianEdge_of_forall_stdSimplex p e h

-- Proposition 2.4.2.8, (1) ⇒ (3), over an arbitrary base.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCartesianEdge p e ↔ IsCartesianEdge p e :=
  hp.isLocallyCartesianEdge_iff e

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (x : X _⦋0⦌) :
    IsLocallyCartesianEdge p (SSet.const (X := Δ[1]) x) :=
  isLocallyCartesianEdge_const p x

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (x : X _⦋0⦌) :
    IsCartesianEdge p (SSet.const (X := Δ[1]) x) :=
  hp.isCartesianEdge_const x

-- Proposition 2.4.1.7 for a Cartesian fibration over an arbitrary base.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔ IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  hp.isCartesianEdge_first_iff_long σ hg

/-! Corollary 2.4.2.5. -/

-- `X⁰` consists of the simplices all of whose edges are `p`-Cartesian.
example {X S : SSet.{u}} (p : X ⟶ S) {n : ℕ} (s : X _⦋n⦌) :
    s ∈ (cartesianEdgeSubcomplex p).obj (op ⦋n⦌) ↔
      ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[n], IsCartesianEdge p (a ≫ yonedaEquiv.symm s) :=
  mem_cartesianEdgeSubcomplex_iff s

-- For a Cartesian fibration, the edges `Δ^{i,j}` with `i < j` suffice.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) {n : ℕ} (s : X _⦋n⦌) :
    s ∈ (cartesianEdgeSubcomplex p).obj (op ⦋n⦌) ↔
      ∀ (i j : Fin (n + 1)) (h : i < j), IsCartesianEdge p
        (stdSimplex.map (SimplexCategory.mkOfLe i j h.le) ≫ yonedaEquiv.symm s) :=
  hp.mem_cartesianEdgeSubcomplex_iff s

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsRightFibration ((cartesianEdgeSubcomplex p).ι ≫ p) :=
  hp.isRightFibration_cartesianEdgeSubcomplex

/-! Definition 2.4.2.6. -/

example {X S : SSet.{u}} (p : X ⟶ S) :
    IsLocallyCartesianFibration p ↔
      InnerFibration p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCartesianFibration (pullback.snd p e) :=
  Iff.rfl

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    IsLocallyCartesianFibration p ↔
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X),
        x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ e →
        ∃ e' : (Δ[1] : SSet.{u}) ⟶ X,
          stdSimplex.δ (0 : Fin 2) ≫ e' = x ∧ e' ≫ p = e ∧ IsLocallyPCartesianEdge p e' :=
  isLocallyCartesianFibration_iff p

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsLocallyCartesianFibration p :=
  hp.isLocallyCartesianFibration

/-! Lemma 2.4.2.7. -/

-- Over `Δ²`, the edges out of the initial vertex are locally Cartesian exactly when they are
-- Cartesian.
example {X S : SSet.{u}} (p : X ⟶ S) (σ : (Δ[2] : SSet.{u}) ⟶ X) {i : Fin 3} (hi : i ≠ 0) :
    IsLocallyCartesianEdge p (stdSimplex.δ i ≫ σ) ↔
      IsCartesianEdge (pullback.snd p (σ ≫ p))
        (stdSimplex.δ i ≫ pullback.lift σ (𝟙 _) (Category.id_comp _).symm) :=
  isLocallyCartesianEdge_iff_isCartesianEdge_pullback p σ hi

-- (1) ⇒ (2).
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsCartesianEdge p f) (σ : (Δ[2] : SSet.{u}) ⟶ X) (hσ : stdSimplex.δ 0 ≫ σ = f) :
    IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
      IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  hf.isLocallyCartesianEdge_first_iff_long σ hσ

-- (2) ⇒ (3).
example {X S : SSet.{u}} (p : X ⟶ S) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      (IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ))) :
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  isLocallyCartesianEdge_long_of_first_of_forall_iff h

-- Partial (3) ⇒ (1): (3) gives a locally Cartesian edge, and a Cartesian one for a Cartesian
-- fibration.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsLocallyCartesianEdge p f :=
  isLocallyCartesianEdge_of_forall_long_of_first p h

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge p f :=
  hp.isCartesianEdge_of_forall_long_of_first h

-- Proposition 2.4.2.8: (3) ⇒ (1), (1) ⇒ (2) and (3) ⇒ (2).
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    (h3 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e → IsCartesianEdge p e) :
    IsCartesianFibration p :=
  hp.isCartesianFibration h3

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h2 : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ))
    (h0 : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  hp.isLocallyCartesianEdge_long σ h2 h0

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    (h3 : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e → IsCartesianEdge p e)
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (h2 : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ))
    (h0 : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) :=
  hp.isLocallyCartesianEdge_long h3 σ h2 h0

end

end LocallyCartesianFibrationsImportTests
