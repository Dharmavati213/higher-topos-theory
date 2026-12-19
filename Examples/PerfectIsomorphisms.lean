module

import HigherToposTheory.Chapter1.PerfectIsomorphisms
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits HigherToposTheory

private def boolSwap : Bool ≅ Bool :=
  (Equiv.swap false true).toIso

/-- The arrow colimit presenting Boolean negation has a stage point over `false`
on the source and over `true` on the target. The same stage arrow belongs to the
fixed small generating set for all isomorphisms of types. -/
example :
    ∃ (Q : ObjectProperty (Arrow (Type))) (_ : ObjectProperty.Small.{0} Q)
      (J : Type) (_ : PartialOrder J) (_ : IsFiltered J)
      (p : Q.ColimitOfShape J (Arrow.mk boolSwap.hom)) (j : J)
      (x : (p.diag.obj j).left),
      (p.ι.app j).left x = false ∧
        (p.ι.app j).right ((p.diag.obj j).hom x) = true := by
  have h := isPerfectMorphismClass_isomorphisms (Type)
  obtain ⟨Q, _, _, hQ⟩ := h.smallGenerator
  obtain ⟨J, _, _, ⟨p⟩⟩ := hQ (Arrow.mk boolSwap.hom) (inferInstanceAs (IsIso boolSwap.hom))
  have hc := isColimitOfPreserves (Arrow.leftFunc : Arrow (Type) ⥤ Type) p.isColimit
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hc false
  change (p.ι.app j).left x = false at hx
  have hw := ConcreteCategory.congr_hom (Arrow.w (p.ι.app j)) x
  change boolSwap.hom ((p.ι.app j).left x) =
    (p.ι.app j).right ((p.diag.obj j).hom x) at hw
  rw [hx] at hw
  exact ⟨Q, inferInstance, J, inferInstance, inferInstance, p, j, x, hx, hw.symm⟩
