module

import HigherToposTheory
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory CategoryTheory.Limits HigherToposTheory Cardinal Opposite

-- Recover the Mathlib instance from the literal source fields and use the
-- resulting compactness of Bool on the actual two-stage poset diagram.
example : Function.Bijective
    (colimit.post ((Functor.const (Fin 2)).obj Bool) (uliftCoyoneda.{0}.obj (op Bool))) := by
  have h := (isOrdinaryPresentable_iff_isLocallyPresentable.{0} (Type)).2 inferInstance
  let := (isOrdinaryPresentable_iff_isLocallyPresentable.{0} (Type)).1 h
  obtain ⟨κ, _, hκ⟩ := Functor.IsAccessible.exists_cardinal.{0} (coyoneda.obj (op Bool))
  have : IsCardinalFiltered (Fin 2) κ :=
    isCardinalFiltered_preorder _ _ (fun _ f _ ↦ ⟨Fin.last 1, fun j ↦ Fin.le_last (f j)⟩)
  exact ((isPosetCompact_iff_isCardinalPresentable Bool κ).2 hκ).bijective_colimit_post _
