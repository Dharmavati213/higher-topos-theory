import HigherToposTheory.Chapter2.MinimalInnerFibrations

/-!
Narrow-import witnesses for the homotopy relation before HTT Definition 2.3.3.1,
Remark 2.3.3.3 and Lemma 2.3.3.6.
Run with `lake env lean -DwarningAsError=true tests/MinimalInnerFibrationsImports.lean`
after building the Book.

Over the point, a fiber equivalence is an equivalence of the total simplicial set. Over a
standard simplex, the fiber condition and the projection condition of a homotopy are automatic.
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

-- Lemma 2.3.3.6 on `Δ¹`: a functor naturally equivalent to the identity is an isomorphism.
example {f : (Δ[1] : SSet.{u}) ⟶ Δ[1]} (hf : NaturallyEquivalent (𝟙 _) f) : IsIso f :=
  (isMinimalQuasicategory_stdSimplex 1).isIso_of_naturallyEquivalent hf

end
end MinimalInnerFibrationsImportTests
