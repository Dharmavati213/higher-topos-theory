module

import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms

/-!
Narrow public import for HTT Remark 6.1.1.5. The hypotheses below use only what the module
exports: kernel pairs, Mathlib's effective epimorphisms, and its equivalence relations.
-/

open CategoryTheory Limits HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] {R X Y : C} {f : X ⟶ Y} {p₁ p₂ : R ⟶ X}

/-- An effective epimorphism with a chosen pullback of its kernel pair is the quotient map of an
effective equivalence relation. -/
example (h : IsKernelPair f p₁ p₂) [HasPullback p₂ p₁] [EffectiveEpi f] :
    ∃ (S : C) (q₁ q₂ : S ⟶ X), IsEquivalenceRelation q₁ q₂ ∧ IsKernelPair f q₁ q₂ ∧
      IsPushout q₁ q₂ f f :=
  (exists_effectiveEquivalenceRelation_iff_precomp h).2 ((effectiveEpi_iff_precomp h).1 ‹_›)

example : List Lean.Name :=
  [ ``range_precomp_subset,
    ``nonempty_isColimit_cofork_iff_precomp,
    ``exists_effectiveEquivalenceRelation_iff_precomp,
    ``effectiveEpi_iff_nonempty_isColimit_cofork,
    ``effectiveEpi_iff_precomp,
    ``effectiveEpi_iff_epi_and_range_precomp]
