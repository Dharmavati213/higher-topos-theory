module

import HigherToposTheory.Chapter1.ChangeOfEnrichment

/-!
The single-object enriched category of Boolean endomorphisms detects the
order of the two tensor factors. Composing the constant false function
with negation gives the constant true function. The opposite composite
is the constant false function.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalOpposite

private instance : EnrichedCategory (Type)ᴹᵒᵖ Unit where
  Hom _ _ := mop (Bool → Bool)
  id _ := (↾fun _ ↦ id).mop
  comp _ _ _ := (↾fun p ↦ p.1 ∘ p.2).mop
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

private abbrev obj : ForgetEnrichment (Type)ᴹᵒᵖ Unit :=
  ForgetEnrichment.of _ ()

private def constFalse : obj ⟶ obj :=
  (changeEnrichmentUnderlyingHomEquiv (Type) () ()).symm (↾fun _ _ ↦ false)

private def negate : obj ⟶ obj :=
  (changeEnrichmentUnderlyingHomEquiv (Type) () ()).symm (↾fun _ ↦ Bool.not)

example :
    changeEnrichmentUnderlyingHomEquiv (Type) () () (constFalse ≫ negate) PUnit.unit false = true ∧
    changeEnrichmentUnderlyingHomEquiv (Type) () () (negate ≫ constFalse) PUnit.unit false = false := by
  constructor <;> rw [← changeEnrichmentUnderlyingHomEquiv_comp_eq_transport] <;> rfl
