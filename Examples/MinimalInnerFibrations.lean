import HigherToposTheory.Chapter2.MinimalInnerFibrations

/-!
Examples for HTT Definition 2.3.3.1, Remarks 2.3.3.3 and 2.3.3.4,
Lemmas 2.3.3.5 and 2.3.3.6 and Proposition 2.3.3.7.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MinimalInnerFibrationsTests
noncomputable section

/-! ### Definition 2.3.3.1 -/

-- A minimal ∞-category is one whose map to the point is a minimal inner fibration.
example (C : SSet.{u}) :
    IsMinimalQuasicategory C ↔ IsMinimalInnerFibration (terminal.from C) :=
  Iff.rfl

-- Minimal: the nerve of the partial order `Fin 3`, and the standard simplex `Δ²`.
example : IsMinimalQuasicategory (nerve (Fin 3)) := isMinimalQuasicategory_nerve _
example : IsMinimalQuasicategory (Δ[2] : SSet.{u}) := isMinimalQuasicategory_stdSimplex 2

-- Not minimal: the two distinct vertices of the walking isomorphism are homotopic
-- relative to `∂Δ⁰ = ∅` over the point.
example : coherentIso.x₀.{u} ≠ coherentIso.x₁ := coherentIso_x₀_ne_x₁
example : IsHomotopicRelOver (terminal.from coherentIso.{u}) (boundary 0).ι
    ((boundary 0).ι ≫ SSet.const coherentIso.x₀) (SSet.const coherentIso.x₀ ≫ terminal.from _)
    (SSet.const coherentIso.x₀) (SSet.const coherentIso.x₁) :=
  isHomotopicRelOver_coherentIso
example : ¬ IsMinimalQuasicategory coherentIso.{u} := not_isMinimalQuasicategory_coherentIso

/-! ### Remarks 2.3.3.3 and 2.3.3.4 -/

example (n : ℕ) : IsMinimalInnerFibration (𝟙 (Δ[n] : SSet.{u})) :=
  have : InnerFibration (𝟙 (Δ[n] : SSet.{u})) := ⟨MorphismProperty.id_mem _ _⟩
  (isMinimalInnerFibration_iff_isMinimalQuasicategory _).2 (isMinimalQuasicategory_stdSimplex n)

-- Base change: the product projection `nerve (Fin 3) × T ⟶ T` is a minimal inner fibration.
example (T : SSet.{0}) (g : T ⟶ ⊤_ SSet.{0}) :
    IsMinimalInnerFibration (pullback.snd (terminal.from (nerve (Fin 3))) g) :=
  (isMinimalQuasicategory_nerve (Fin 3)).of_isPullback (IsPullback.of_hasPullback _ _)

/-! ### Cylinders with invertible vertex edges -/

-- The first outer horn `Λ²₀ × B` with invertible initial edges fills.
example {B C : SSet.{u}} [C.Quasicategory] (H₁ H₂ : B ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hinv : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct) :
    ∃ T : B ⊗ Δ[2] ⟶ C, (B ◁ stdSimplex.δ 2) ≫ T = H₁ ∧ (B ◁ stdSimplex.δ 1) ≫ T = H₂ :=
  InvertibleCylinder.exists_triangle H₁ H₂ h₀ hinv

-- Relative to `∂Δⁿ ⊆ Δⁿ`, it fills `Λ²₀ × Δⁿ ∪ Δ² × ∂Δⁿ`.
example {C : SSet.{u}} [C.Quasicategory] (n : ℕ) (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) (K : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ C)
    (hK₂ : (_ ◁ stdSimplex.δ 2) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₁)
    (hK₁ : (_ ◁ stdSimplex.δ 1) ≫ K = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (hinv : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct) :
    ∃ T : Δ[n] ⊗ Δ[2] ⟶ C, (Δ[n] ◁ stdSimplex.δ 2) ≫ T = H₁ ∧
      (Δ[n] ◁ stdSimplex.δ 1) ≫ T = H₂ ∧ ((boundary n).ι ▷ Δ[2]) ≫ T = K :=
  InvertibleCylinder.exists_relative_triangle n H₁ H₂ h₀ K hK₂ hK₁ hinv

-- A cylinder on `∂Δⁿ` with invertible vertex edges extends from `{0} × Δⁿ ∪ Δ¹ × ∂Δⁿ`.
example {C : SSet.{u}} [C.Quasicategory] (n : ℕ) (σ : Δ[n] ⟶ C)
    (K : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hK : ι₀ ≫ K = (boundary n).ι ≫ σ)
    (hinv : ∀ b, Nonempty (Edge.mk' (cylinderEdge K b)).InvStruct) :
    ∃ G : Δ[n] ⊗ Δ[1] ⟶ C, ι₀ ≫ G = σ ∧ ((boundary n).ι ▷ Δ[1]) ≫ G = K ∧
      ∀ b, Nonempty (Edge.mk' (cylinderEdge G b)).InvStruct :=
  InvertibleCylinder.exists_extension n σ K hK hinv

-- In a minimal ∞-category, such cylinders with a common source and boundary share their target.
example {C : SSet.{u}} (hC : IsMinimalQuasicategory C) (n : ℕ) (H₁ H₂ : Δ[n] ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hbd : ((boundary n).ι ▷ Δ[1]) ≫ H₁ = ((boundary n).ι ▷ Δ[1]) ≫ H₂)
    (hinv₁ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₁ b)).InvStruct)
    (hinv₂ : ∀ b, Nonempty (Edge.mk' (cylinderEdge H₂ b)).InvStruct) :
    ι₁ ≫ H₁ = ι₁ ≫ H₂ :=
  hC.eq_of_common_source n H₁ H₂ h₀ hbd hinv₁ hinv₂

/-! ### Lemmas 2.3.3.5 and 2.3.3.6 and Proposition 2.3.3.7 -/

-- Lemma 2.3.3.5 and Lemma 2.3.3.6 on the nerve of `Fin 3`.
example {f : nerve (Fin 3) ⟶ nerve (Fin 3)} (hf : NaturallyEquivalent (𝟙 _) f) : Mono f :=
  (isMinimalQuasicategory_nerve _).mono_of_naturallyEquivalent hf
example {f : nerve (Fin 3) ⟶ nerve (Fin 3)} (hf : NaturallyEquivalent (𝟙 _) f) : IsIso f :=
  (isMinimalQuasicategory_nerve _).isIso_of_naturallyEquivalent hf

-- Lemma 2.3.3.6 applied to the identity of `Δ²`.
example : IsIso (𝟙 (Δ[2] : SSet.{u})) :=
  (isMinimalQuasicategory_stdSimplex 2).isIso_of_naturallyEquivalent (NaturallyEquivalent.refl _)

-- A natural equivalence into an ∞-category reverses.
example {C D : SSet.{u}} [D.Quasicategory] {f g : C ⟶ D} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent g f :=
  h.symm

end
end MinimalInnerFibrationsTests

namespace MinimalInnerFibrationsImportTests
noncomputable section

-- Lemma 2.3.3.6 on `Δ¹`: a functor naturally equivalent to the identity is an isomorphism.
example {f : (Δ[1] : SSet.{u}) ⟶ Δ[1]} (hf : NaturallyEquivalent (𝟙 _) f) : IsIso f :=
  (isMinimalQuasicategory_stdSimplex 1).isIso_of_naturallyEquivalent hf

end
end MinimalInnerFibrationsImportTests
