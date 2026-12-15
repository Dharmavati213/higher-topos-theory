import HigherToposTheory

/-!
Root-import regressions for HTT Definition 2.3.3.1, Remarks 2.3.3.3 and 2.3.3.4,
Lemmas 2.3.3.5 and 2.3.3.6 and Proposition 2.3.3.7.
Run with `lake env lean -DwarningAsError=true tests/MinimalInnerFibrations.lean`
after building the Book.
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

-- The homotopy relation is reflexive on fillers of the square.
example {X S A B : SSet.{u}} (p : X ⟶ S) (i : A ⟶ B) (f : B ⟶ X) :
    IsHomotopicRelOver p i (i ≫ f) (f ≫ p) f f :=
  IsHomotopicRelOver.refl p i f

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

-- Over `Δⁿ` the source is an ∞-category, and minimality is that of the source.
example {X : SSet.{u}} {n : ℕ} (p : X ⟶ Δ[n]) [InnerFibration p] : X.Quasicategory :=
  quasicategory_of_innerFibration_stdSimplex p
example (n : ℕ) : IsMinimalInnerFibration (𝟙 (Δ[n] : SSet.{u})) :=
  have : InnerFibration (𝟙 (Δ[n] : SSet.{u})) := ⟨MorphismProperty.id_mem _ _⟩
  (isMinimalInnerFibration_iff_isMinimalQuasicategory _).2 (isMinimalQuasicategory_stdSimplex n)

-- Base change: the product projection `nerve (Fin 3) × T ⟶ T` is a minimal inner fibration.
example (T : SSet.{0}) (g : T ⟶ ⊤_ SSet.{0}) :
    IsMinimalInnerFibration (pullback.snd (terminal.from (nerve (Fin 3))) g) :=
  (isMinimalQuasicategory_nerve (Fin 3)).of_isPullback (IsPullback.of_hasPullback _ _)

-- Minimality is detected by base changes to simplices.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    IsMinimalInnerFibration p ↔
      ∀ (n : ℕ) (σ : Δ[n] ⟶ S), IsMinimalInnerFibration (pullback.snd p σ) :=
  isMinimalInnerFibration_iff_forall_stdSimplex p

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

-- Proposition 2.3.3.7 with a homotopy inverse, and for the shared categorical-equivalence test.
example {C D : SSet.{u}} (hC : IsMinimalQuasicategory C) (hD : IsMinimalQuasicategory D)
    {f : C ⟶ D} {g : D ⟶ C} (hfg : NaturallyEquivalent (f ≫ g) (𝟙 C))
    (hgf : NaturallyEquivalent (g ≫ f) (𝟙 D)) : IsIso f :=
  hC.isIso_of_naturallyEquivalent_comp hD hfg hgf
example {C D : SSet.{u}} (hC : IsMinimalQuasicategory C) (hD : IsMinimalQuasicategory D)
    {f : C ⟶ D} (hf : categoricalEquivalences f) : IsIso f :=
  hC.isIso_of_categoricalEquivalences hD hf

end
end MinimalInnerFibrationsTests
