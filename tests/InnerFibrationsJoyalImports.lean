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

example {C : Type u} [Category.{v} C] {X : SSet.{max u v}} (p : X ⟶ nerve C) :
    InnerFibration p ↔ Quasicategory X :=
  innerFibration_nerve_iff_quasicategory p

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

-- Lifting forms.
example {X Y : SSet.{u}} (p : X ⟶ Y) :
    InnerFibration p ↔ ∀ m : ℕ, HasLiftingProperty (innerPrism.{u} m).ι p :=
  innerFibration_iff_innerPrism p

example {X Y : SSet.{u}} (p : X ⟶ Y) :
    InnerFibration p ↔
      ∀ {A B : SSet.{u}} (f : A ⟶ B) [Mono f],
        HasLiftingProperty (Arrow.mk f □ Arrow.mk (horn.{u} 2 1).ι).hom p :=
  innerFibration_iff_innerHorn_pushoutProduct p

-- Right orthogonals.
example : innerFibrations.{u} = innerPrismInclusions.{u}.rlp :=
  innerFibrations_eq_rlp_innerPrismInclusions

example : innerFibrations.{u} = relativeInnerPrismInclusions.{u}.rlp :=
  innerFibrations_eq_rlp_relativeInnerPrismInclusions

-- Generated classes. The first is Mathlib's form for the inner horns.
example : innerAnodyneExtensions.{u} =
    (transfiniteCompositions.{u} (coproducts.{u} innerHornInclusions.{u}).pushouts).retracts :=
  innerAnodyneExtensions_eq_retracts_transfiniteCompositions

example : innerAnodyneExtensions.{u} =
    (transfiniteCompositions.{u} (coproducts.{u} innerPrismInclusions.{u}).pushouts).retracts :=
  innerAnodyneExtensions_eq_saturation_innerPrismInclusions

example : innerAnodyneExtensions.{u} =
    (transfiniteCompositions.{u}
      (coproducts.{u} relativeInnerPrismInclusions.{u}).pushouts).retracts :=
  innerAnodyneExtensions_eq_saturation_relativeInnerPrismInclusions

/-! ### Corollary 2.3.2.2 -/

example (C : SSet.{u}) :
    Quasicategory C ↔ trivialKanFibrations ((MonoidalClosed.pre (horn.{u} 2 1).ι).app C) :=
  quasicategory_iff_trivialKanFibrations_pre_horn C

-- The restriction is a map `Fun(Δ², C) ⟶ Fun(Λ²₁, C)`.
example (C : SSet.{u}) : (ihom Δ[2]).obj C ⟶ (ihom (Λ[2, 1] : SSet.{u})).obj C :=
  (MonoidalClosed.pre (horn.{u} 2 1).ι).app C

/-! ### Corollary 2.3.2.4 -/

example {A A' B B' : SSet.{u}} {i : A ⟶ A'} (hi : innerAnodyneExtensions i)
    (j : B ⟶ B') [Mono j] : innerAnodyneExtensions (Arrow.mk i □ Arrow.mk j).hom :=
  innerAnodyneExtensions_pushoutProduct hi j

/-! ### Corollary 2.3.2.5 -/

example {A B X S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ S) [InnerFibration p] :
    InnerFibration ((op (Arrow.mk i)) ⋔ Arrow.mk p).hom :=
  innerFibration_pullbackHom i p

example {A B X S : SSet.{u}} {i : A ⟶ B} (hi : innerAnodyneExtensions i) (p : X ⟶ S)
    [InnerFibration p] : trivialKanFibrations ((op (Arrow.mk i)) ⋔ Arrow.mk p).hom :=
  trivialKanFibrations_pullbackHom_of_innerAnodyne hi p

example (B X : SSet.{u}) [Quasicategory X] : Quasicategory ((ihom B).obj X) :=
  quasicategory_ihom B X

end InnerFibrationsJoyalImportTests
