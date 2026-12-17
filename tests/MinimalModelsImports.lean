import HigherToposTheory.Chapter2.MinimalModels

/-!
Import checks for HTT Proposition 2.3.3.8.
See `Examples/MinimalModelAtPoint.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MinimalModelsImportTests
noncomputable section

-- The relation `σ ∼ σ'` is an equivalence relation.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (n : ℕ) :
    Equivalence (fun σ σ' : Δ[n] ⟶ X ↦ IsHomotopicRelBoundary p σ σ') :=
  isHomotopicRelBoundary_equivalence p n

-- Every simplex is related to its representative, and a degenerate simplex is its own.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] {n : ℕ} (σ : Δ[n] ⟶ X) :
    IsHomotopicRelBoundary p σ (minimalModelRep p σ) :=
  isHomotopicRelBoundary_minimalModelRep σ

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] {n : ℕ} {σ : Δ[n] ⟶ X}
    (hσ : yonedaEquiv σ ∈ X.degenerate n) : minimalModelRep p σ = σ :=
  minimalModelRep_eq_self_of_mem_degenerate hσ

-- Part (1): `p|X′` is a minimal inner fibration.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    IsMinimalInnerFibration ((minimalModel p).ι ≫ p) :=
  isMinimalInnerFibration_minimalModel p

-- Part (2): `p ∘ r = p`, where `r` restricts to the identity of `X′`.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    minimalModelRetraction p ≫ (minimalModel p).ι ≫ p = p ∧
      (minimalModel p).ι ≫ minimalModelRetraction p = 𝟙 _ :=
  ⟨minimalModelRetraction_comp p, ι_minimalModelRetraction p⟩

-- Part (3): `r` is homotopic over `S` to the identity relative to `X′`.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    IsHomotopicRelOver p (minimalModel p).ι (minimalModel p).ι p (𝟙 X)
      (minimalModelRetraction p ≫ (minimalModel p).ι) :=
  isHomotopicRelOver_minimalModelRetraction p

-- An invertible cylinder identifies its ends in the function ∞-category.
example {A Q : SSet.{u}} [Q.Quasicategory] (H : A ⊗ Δ[1] ⟶ Q)
    (hH : ∀ a, Nonempty (Edge.mk' (cylinderEdge H a)).InvStruct) :
    functionSpaceIsoClass (ι₀ ≫ H) = functionSpaceIsoClass (ι₁ ≫ H) :=
  functionSpaceIsoClass_eq_of_cylinder H hH

-- Hence restriction along its two ends agrees on isomorphism classes, for any target `B`.
example {A B Q : SSet.{u}} [Q.Quasicategory] (H : A ⊗ Δ[1] ⟶ B)
    (hH : ∀ a, Nonempty (Edge.mk' (cylinderEdge H a)).InvStruct) :
    (hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre (ι₀ ≫ H)).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre (ι₁ ≫ H)).app Q) :=
  isomorphismClasses_pre_eq_of_cylinder H hH Q

end
end MinimalModelsImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.isomorphismClasses_pre_eq_of_cylinder]
