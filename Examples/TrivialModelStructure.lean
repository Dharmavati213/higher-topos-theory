module

import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# The trivial model structure on types
-/

open CategoryTheory HomotopicalAlgebra

namespace HigherToposTheory.Examples

private def collapse : (Bool : Type) ⟶ PUnit :=
  TypeCat.ofHom (fun _ ↦ PUnit.unit)

/-- Collapsing the two Boolean points is both a cofibration and a fibration.
It is not a weak equivalence. -/
example :
    letI := trivialModelStructure (Type 0)
    Cofibration collapse ∧ Fibration collapse ∧ ¬ WeakEquivalence collapse := by
  let := trivialModelStructure (Type 0)
  refine ⟨trivialModelStructure_cofibration _ _, trivialModelStructure_fibration _ _, ?_⟩
  intro h
  let : IsIso collapse := (trivialModelStructure_weakEquivalence_iff _ _).mp h
  have hinj := (mono_iff_injective collapse).mp (inferInstance : Mono collapse)
  have hfalse : false = true := hinj rfl
  cases hfalse

end HigherToposTheory.Examples
