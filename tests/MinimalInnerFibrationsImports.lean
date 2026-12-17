import HigherToposTheory.Chapter2.MinimalInnerFibrations

/-!
Import checks for the homotopy relation before HTT Definition 2.3.3.1,
Remark 2.3.3.3 and Lemma 2.3.3.6.
See `Examples/MinimalInnerFibrations.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MinimalInnerFibrationsImportTests
noncomputable section

-- Fiber equivalences over a terminal simplicial set are the equivalences of `X`.
example {X : SSet.{u}} (e : X _⦋1⦌) :
    IsFiberEquivalence (terminal.from X) e ↔ Nonempty (Edge.mk' e).InvStruct :=
  isFiberEquivalence_iff_of_isTerminal _ terminalIsTerminal e

-- Over `Δⁿ`, every equivalence of `X` lies in a fiber, and its endpoints have the same image.
example {X : SSet.{u}} {n : ℕ} (p : X ⟶ Δ[n]) (e : X _⦋1⦌)
    (h : Nonempty (Edge.mk' e).InvStruct) : p.app _ (X.δ 1 e) = p.app _ (X.δ 0 e) :=
  ((isFiberEquivalence_iff_of_stdSimplex p e).2 h).app_δ_one_eq

-- Over `Δⁿ`, a homotopy relative to `A` need not be checked over the projection.
example {X A B : SSet.{u}} {n : ℕ} (p : X ⟶ Δ[n]) (i : A ⟶ B) (u : A ⟶ X) (f f' : B ⟶ X)
    (h : IsHomotopicRelOver (terminal.from X) i u (f ≫ terminal.from X) f f') :
    IsHomotopicRelOver p i u (f ≫ p) f f' :=
  (isHomotopicRelOver_stdSimplex_iff p i u f f').2 h

-- A degenerate edge is a fiber equivalence for every map.
example {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) : IsFiberEquivalence p (X.σ 0 x) :=
  isFiberEquivalence_σ p x

end
end MinimalInnerFibrationsImportTests
