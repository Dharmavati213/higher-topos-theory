import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
Narrow-import regressions for HTT Proposition 2.3.1.5, Proposition 2.3.2.1
and Corollaries 2.3.2.2, 2.3.2.4 and 2.3.2.5. Run with
`lake env lean -DwarningAsError=true tests/InnerFibrationsJoyalImports.lean`
after building the Book.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v

namespace InnerFibrationsJoyalImportTests

/-! ### Proposition 2.3.1.5 -/

/-! ### Proposition 2.3.2.1 -/

-- The class `A₂` consists of the inclusions `(Δᵐ × Λ²₁) ∪ (∂Δᵐ × Δ²) ⊆ Δᵐ × Δ²`.
example (m : ℕ) : innerPrism.{u} m = (boundary m).unionProd (horn 2 1) := rfl

example (m : ℕ) : innerPrismInclusions.{u} (innerPrism m).ι := ⟨m⟩

-- The class `A₃` consists of the inclusions `(S′ × Λ²₁) ∪ (S × Δ²) ⊆ S′ × Δ²`.
example {X : SSet.{u}} (S : X.Subcomplex) :
    relativeInnerPrismInclusions.{u} (S.unionProd (horn 2 1)).ι :=
  ⟨(⟨X, S⟩ : Σ X : SSet.{u}, X.Subcomplex)⟩

-- The retraction in the source proof.
noncomputable example {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i) (hₙ : i < Fin.last n) :
    RetractArrow (horn n i).ι ((horn n i).unionProd (horn.{u} 2 1)).ι :=
  innerHornPrismRetract h₀ hₙ

example {X Y : SSet.{u}} (p : X ⟶ Y) :
    InnerFibration p ↔
      ∀ {A B : SSet.{u}} (f : A ⟶ B) [Mono f],
        HasLiftingProperty (Arrow.mk f □ Arrow.mk (horn.{u} 2 1).ι).hom p :=
  innerFibration_iff_innerHorn_pushoutProduct p

/-! ### Corollary 2.3.2.2 -/

-- The restriction is a map `Fun(Δ², C) ⟶ Fun(Λ²₁, C)`.
example (C : SSet.{u}) : (ihom Δ[2]).obj C ⟶ (ihom (Λ[2, 1] : SSet.{u})).obj C :=
  (MonoidalClosed.pre (horn.{u} 2 1).ι).app C

/-! ### Corollary 2.3.2.4 -/

/-! ### Corollary 2.3.2.5 -/

end InnerFibrationsJoyalImportTests

example : List Lean.Name := [
  ``HigherToposTheory.innerFibration_nerve_iff_quasicategory,
  ``HigherToposTheory.innerFibration_iff_innerPrism,
  ``HigherToposTheory.innerFibrations_eq_rlp_innerPrismInclusions,
  ``HigherToposTheory.innerFibrations_eq_rlp_relativeInnerPrismInclusions,
  ``SSet.innerAnodyneExtensions_eq_retracts_transfiniteCompositions,
  ``HigherToposTheory.innerAnodyneExtensions_eq_saturation_innerPrismInclusions,
  ``HigherToposTheory.innerAnodyneExtensions_eq_saturation_relativeInnerPrismInclusions,
  ``HigherToposTheory.quasicategory_iff_trivialKanFibrations_pre_horn,
  ``HigherToposTheory.innerAnodyneExtensions_pushoutProduct,
  ``HigherToposTheory.innerFibration_pullbackHom,
  ``HigherToposTheory.trivialKanFibrations_pullbackHom_of_innerAnodyne,
  ``HigherToposTheory.quasicategory_ihom]
