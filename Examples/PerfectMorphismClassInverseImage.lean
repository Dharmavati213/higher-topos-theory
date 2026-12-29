module

import HigherToposTheory.Chapter1.PerfectMorphismClassInverseImage
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
The coordinate swap on `Bool × ℕ` is the colimit of its restrictions
to `Bool × Fin n`. The inverse image of isomorphisms along product with
`Bool` contains that colimit arrow. The extra Boolean coordinate is
preserved by the image of the colimit arrow.
-/

open CategoryTheory Limits MonoidalCategory HigherToposTheory

namespace HigherToposTheory.Examples.PerfectMorphismClassInverseImage

private noncomputable abbrev productBool : Type ⥤ Type := tensorLeft (Bool : Type)

private def stages : ℕ ⥤ Type where
  obj n := Bool × Fin n
  map f := ↾fun x ↦ (x.1, Fin.castLE (leOfHom f) x.2)

private def stageCone : Cocone stages where
  pt := Bool × ℕ
  ι := { app n := ↾fun x ↦ (x.1, x.2.val), naturality := by intros; rfl }

private noncomputable def stageColimit : IsColimit stageCone := by
  apply Types.FilteredColimit.isColimitOf
  · rintro ⟨b, n⟩
    exact ⟨n + 1, (b, ⟨n, Nat.lt_succ_self n⟩), rfl⟩
  · intro i j x y h
    refine ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
    change (x.1, x.2.val) = (y.1, y.2.val) at h
    have hfst : x.1 = y.1 := congrArg Prod.fst h
    have hsnd : x.2.val = y.2.val := congrArg Prod.snd h
    exact Prod.ext hfst (Fin.ext hsnd)

private def swap (X : Type) : (Bool × X) ≅ (Bool × X) :=
  (Equiv.prodCongr (Equiv.swap false true) (Equiv.refl X)).toIso

private def swaps : ℕ ⥤ Arrow (Type) where
  obj n := Arrow.mk (swap (Fin n)).hom
  map f := Arrow.homMk (stages.map f) (stages.map f) rfl
  map_id n := Arrow.hom_ext _ _ (stages.map_id n) (stages.map_id n)
  map_comp f g := Arrow.hom_ext _ _ (stages.map_comp f g) (stages.map_comp f g)

private def swapCone : Cocone swaps where
  pt := Arrow.mk (swap ℕ).hom
  ι :=
    { app n := Arrow.homMk (stageCone.ι.app n) (stageCone.ι.app n) rfl
      naturality _ _ f := Arrow.hom_ext _ _ (stageCone.ι.naturality f) (stageCone.ι.naturality f) }

private noncomputable def swapColimit : IsColimit swapCone :=
  Comma.fstSndJointlyReflectColimit stageColimit stageColimit

/-- Apply the colimit clause to the actual infinite system of finite swaps and
check the literal map of its colimit arrow under product with `Bool`. -/
example :
    (MorphismProperty.isomorphisms (Type)).inverseImage productBool swapCone.pt.hom ∧
      (productBool.map swapCone.pt.hom) (true, (false, 5)) = (true, (true, 5)) := by
  have h := (isPerfectMorphismClass_isomorphisms (Type)).inverseImage productBool
  refine ⟨h.filteredColimits swapColimit (fun n ↦ ?_), rfl⟩
  exact inferInstanceAs (IsIso (productBool.map (swap (Fin n)).hom))

/-- A presentation from the small generating family already contains a
stage point mapping to the original colimit source point `(false, 5)`. -/
example :
    ∃ (Q : ObjectProperty (Arrow (Type))) (_ : ObjectProperty.Small.{0} Q)
      (J : Type) (_ : PartialOrder J) (_ : IsFiltered J)
      (p : Q.ColimitOfShape J swapCone.pt) (j : J) (x : (p.diag.obj j).left),
      (p.ι.app j).left x = (false, 5) ∧
        (p.ι.app j).right ((p.diag.obj j).hom x) = (true, 5) := by
  have h := (isPerfectMorphismClass_isomorphisms (Type)).inverseImage productBool
  obtain ⟨Q, _, _, hQ⟩ := h.smallGenerator
  obtain ⟨J, _, _, ⟨p⟩⟩ := hQ swapCone.pt (inferInstanceAs (IsIso (productBool.map (swap ℕ).hom)))
  have hc := isColimitOfPreserves (Arrow.leftFunc : Arrow (Type) ⥤ Type) p.isColimit
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hc (false, 5)
  change (p.ι.app j).left x = (false, 5) at hx
  have hw := ConcreteCategory.congr_hom (Arrow.w (p.ι.app j)) x
  change (swap ℕ).hom ((p.ι.app j).left x) =
    (p.ι.app j).right ((p.diag.obj j).hom x) at hw
  rw [hx] at hw
  exact ⟨Q, inferInstance, J, inferInstance, inferInstance, p, j, x, hx, hw.symm⟩

end HigherToposTheory.Examples.PerfectMorphismClassInverseImage
