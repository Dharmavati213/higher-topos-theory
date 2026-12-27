module

import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalization
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! # Comparing localized Homs across a universe lift -/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace ImageModelLocalizationExamples

noncomputable section

attribute [local instance] trivialModelStructure

private abbrev lift : (Type) ⥤ (Type 1) := uliftFunctor.{1, 0}

private theorem liftWeakEquivalences :
    weakEquivalences (Type) ≤ (weakEquivalences (Type 1)).inverseImage lift := by
  intro X Y f hf
  let : IsIso f := (trivialModelStructure_weakEquivalence_iff (Type) f).1 ((weakEquivalence_iff _).2 hf)
  exact (weakEquivalence_iff _).1
    ((trivialModelStructure_weakEquivalence_iff (Type 1) (lift.map f)).2 inferInstance)

private theorem liftCofibrations :
    cofibrations (Type) ≤ (cofibrations (Type 1)).inverseImage lift :=
  fun _ _ f _ ↦ (cofibration_iff _).1 (trivialModelStructure_cofibration (Type 1) (lift.map f))

private theorem liftFibrations :
    fibrations (Type) ≤ (fibrations (Type 1)).inverseImage lift :=
  fun _ _ f _ ↦ (fibration_iff _).1 (trivialModelStructure_fibration (Type 1) (lift.map f))

private theorem lift_mk_bijective (X Y : Type) :
    Function.Bijective (fun f : localizedHom X Y ↦ (modelLocalizationComparison lift liftWeakEquivalences).map f) :=
  modelLocalizationComparison_map_bijective lift liftWeakEquivalences liftCofibrations liftFibrations
    fullyFaithfulULiftFunctor X Y

/-- The comparison keeps the two distinct points of a lifted Boolean type distinct. -/
example :
    let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ false
    let g : (PUnit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ true
    let Q := (weakEquivalences (Type)).Q
    let L := modelLocalizationComparison lift liftWeakEquivalences
    L.map (Q.map f) ≠ L.map (Q.map g) := by
  intro f g Q L eq
  have hInverts : weakEquivalences (Type) ≤ isomorphisms (Type) :=
    fun _ _ a h ↦ (trivialModelStructure_weakEquivalence_iff (Type) a).1 ((weakEquivalence_iff _).2 h)
  let := Functor.IsLocalization.for_id (weakEquivalences (Type)) hInverts
  let : Q.Faithful := Functor.Faithful.of_iso
    (Localization.compUniqFunctor (𝟭 (Type)) Q (weakEquivalences (Type)))
  have h : f = g := Q.map_injective ((lift_mk_bijective PUnit Bool).1 eq)
  have he := congrArg (fun a : (PUnit : Type) ⟶ Bool ↦ a PUnit.unit) h
  cases he

end

end ImageModelLocalizationExamples
