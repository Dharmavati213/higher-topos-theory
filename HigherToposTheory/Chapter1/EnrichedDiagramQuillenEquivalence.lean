module

public import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence

/-!
# Restriction on the localizations of chosen diagram models

HTT Proposition A.3.3.8, printed pp. 872–873, is
`RestrictionEquivalence.restrictionLocalization_isEquivalence` (Book PR #1863). It is stated on
the localization at the componentwise weak equivalences. A model structure on enriched
diagrams whose weak equivalences are the componentwise ones has an isomorphic localization.
This file transports the statement to the localization of such a chosen model.

Ported from Book PR #1343 (box A), adapted to `main`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v w a h

section ModelLocalization

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  (f : EnrichedFunctor V C D)

local notation "Source" => EnrichedFunctorCategory V C A
local notation "Target" => EnrichedFunctorCategory V D A
local notation "R" => restriction A f

/-- The literal restriction preserves the common weak equivalences of the native
enriched diagram structures. -/
theorem restriction_mem_diagramWeakEquivalences {F G : Target} (g : F ⟶ G)
    (hg : diagramWeakEquivalences g) :
    diagramWeakEquivalences ((R).map g) := fun x ↦ by
  simpa only [restriction_map_component] using hg (f.obj x)

variable [ModelCategory (EnrichedFunctorCategory V C A)]
  [ModelCategory (EnrichedFunctorCategory V D A)]

theorem modelRestriction_inverts
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (weakEquivalences Target).IsInvertedBy ((R) ⋙ (weakEquivalences Source).Q) := by
  intro X Y g hg
  change IsIso ((weakEquivalences Source).Q.map ((R).map g))
  apply Localization.inverts (weakEquivalences Source).Q (weakEquivalences Source)
  rw [wd] at hg
  rw [wc]
  exact restriction_mem_diagramWeakEquivalences f g hg

/-- On the actual weak-equivalence localizations of the chosen original models. -/
def modelLocalizedRestriction
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (weakEquivalences Target).Localization ⥤ (weakEquivalences Source).Localization :=
  Localization.lift ((R) ⋙ (weakEquivalences Source).Q) (modelRestriction_inverts f wc wd)
    (weakEquivalences Target).Q

/-- The comparison with literal restriction before localization at the model
weak equivalences. -/
def modelLocalizedRestrictionComparison
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (weakEquivalences Target).Q ⋙ modelLocalizedRestriction f wc wd ≅
      (R) ⋙ (weakEquivalences Source).Q :=
  Localization.fac ((R) ⋙ (weakEquivalences Source).Q)
    (modelRestriction_inverts f wc wd) (weakEquivalences Target).Q

end ModelLocalization

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  (f : EnrichedFunctor V C D)
  [ModelCategory (EnrichedFunctorCategory V C A)] [ModelCategory (EnrichedFunctorCategory V D A)]

local notation "Source" => EnrichedFunctorCategory V C A
local notation "Target" => EnrichedFunctorCategory V D A
local notation "R" => restriction A f

/-- The model localization uses the same morphism property and literal restriction
as the localization of HTT Proposition A.3.3.8 in `RestrictionQuillenEquivalence`. -/
theorem modelLocalizedRestriction_isEquivalence_iff
    (wc : weakEquivalences Source = diagramWeakEquivalences)
    (wd : weakEquivalences Target = diagramWeakEquivalences) :
    (modelLocalizedRestriction f wc wd).IsEquivalence ↔
      (RestrictionEquivalence.restrictionLocalization (A := A) f).IsEquivalence := by
  let P (W : MorphismProperty Source) (W' : MorphismProperty Target)
      (h : W'.IsInvertedBy ((R) ⋙ W.Q)) :=
    (Localization.lift ((R) ⋙ W.Q) h W'.Q).IsEquivalence
  have go (W : MorphismProperty Source) (W' : MorphismProperty Target)
      (e : W = diagramWeakEquivalences) (e' : W' = diagramWeakEquivalences)
      (h : W'.IsInvertedBy ((R) ⋙ W.Q)) : P W W' h ↔
        (RestrictionEquivalence.restrictionLocalization (A := A) f).IsEquivalence := by
    subst W W'
    rfl
  exact go _ _ wc wd (modelRestriction_inverts f wc wd)

end HigherToposTheory.EnrichedFunctorCategory
