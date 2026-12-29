module

import HigherToposTheory.Chapter5.CompactSets

/-!
# Compact sets on the finite subsets of `Nat`

The colimit of the finite subsets of `Nat` is preserved by the hom functors of
`Empty` and `Bool`. The hom functor of `Nat` fails to preserve this colimit because
its identity map cannot factor through any finite subset.
-/

open CategoryTheory Limits Opposite HigherToposTheory

namespace CompactSetsExamples

private abbrev FiniteSubsets := HasCardinalLT.Set Nat Cardinal.aleph0
private abbrev subsetDiagram := HasCardinalLT.Set.functor Nat Cardinal.aleph0
private abbrev subsetCocone := HasCardinalLT.Set.cocone Nat Cardinal.aleph0

local instance : IsFiltered FiniteSubsets :=
  HasCardinalLT.Set.isFiltered_of_aleph0_le Nat Cardinal.aleph0 le_rfl

private noncomputable def subsetCoconeIsColimit : IsColimit subsetCocone :=
  HasCardinalLT.Set.isColimitCocone Nat Cardinal.aleph0 le_rfl

example : Nonempty (IsColimit ((coyoneda.obj (op Empty)).mapCocone subsetCocone)) := by
  let := (preservesFilteredColimits_coyoneda_type_iff_finite Empty).2 inferInstance
  exact ⟨isColimitOfPreserves _ subsetCoconeIsColimit⟩

private def boolValues : Bool ⟶ Nat :=
  TypeCat.ofHom fun b ↦ if b then 2 else 0

example : ∃ (A : FiniteSubsets) (f : Bool ⟶ subsetDiagram.obj A),
    f ≫ subsetCocone.ι.app A = boolValues := by
  let := (preservesFilteredColimits_coyoneda_type_iff_finite Bool).2 inferInstance
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op Bool)) subsetCoconeIsColimit) boolValues

example : ¬ PreservesColimit subsetDiagram (coyoneda.obj (op Nat)) := by
  intro h
  obtain ⟨A, f, hf⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op Nat)) subsetCoconeIsColimit) (𝟙 Nat)
  change Nat ⟶ subsetDiagram.obj A at f
  change f ≫ subsetCocone.ι.app A = 𝟙 Nat at hf
  have hleft : Function.LeftInverse (subsetCocone.ι.app A) f :=
    ConcreteCategory.congr_hom hf
  let _ : Finite (subsetDiagram.obj A) := (hasCardinalLT_aleph0_iff _).1 A.prop
  let _ : Finite Nat := Finite.of_injective f hleft.injective
  exact not_finite Nat

end CompactSetsExamples
