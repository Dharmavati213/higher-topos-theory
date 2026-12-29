module

import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter4.OrdinaryNerveCocones

/-!
# A binary coproduct preserved by swapping coordinates

In the nerve of the product of two two-element chains, the vertices
`(0, 0)` and `(1, 0)` have coproduct `(1, 0)`. The coordinate swap
preserves the actual coproduct cone at `κ = ℵ₀` and changes its apex to
`(0, 1)`.
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsFinal PreservesKappaSmallColimits joinExtensionsArrow)
open scoped Simplicial

namespace KappaSmallColimitPreservationExamples

private abbrev Square := Fin 2 × Fin 2

local instance : SmallCategory Square := Preorder.smallCategory Square

private def swap : nerve Square ≅ nerve Square :=
  PartOrd.nerveFunctor.mapIso
    (PartOrd.Iso.mk (α := PartOrd.of Square) (β := PartOrd.of Square) OrderIso.prodComm)

private theorem swap_preserves : PreservesKappaSmallColimits swap.hom Cardinal.aleph0.{0} := by
  intro K _ p c hc
  let e : Under.mk p ≅ Under.mk (p ≫ swap.hom) :=
    Under.isoMk swap (by simp)
  let e' := (joinExtensionsArrow K ⋙ Arrow.leftFunc).mapIso e
  exact IsFinal.map_iso hc (SSet.opFunctor.mapIso e')

private def objects : Discrete (Fin 2) ⥤ Square :=
  Discrete.functor fun i ↦ (i, 0)

private def coproduct : Cocone objects where
  pt := (1, 0)
  ι :=
    { app := fun i ↦ homOfLE (show ((i.as, 0) : Square) ≤ (1, 0) from
        ⟨Fin.le_last i.as, le_rfl⟩)
      naturality := by intros; apply Subsingleton.elim }

private def coproduct_isColimit : IsColimit coproduct where
  desc s := s.ι.app ⟨1⟩
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

example : IsCoproductDiagram (nerveCoconeDiagram coproduct ≫ swap.hom) :=
  isCoproductDiagram_postcomp_of_preservesKappaSmallColimits swap_preserves
    ((hasCardinalLT_aleph0_iff (Fin 2)).2 inferInstance)
    ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨coproduct_isColimit⟩)

example : objects.obj ⟨0⟩ ≠ objects.obj ⟨1⟩ := by decide

example : simplicialJoinInr _ _ ≫ (nerveCoconeDiagram coproduct ≫ swap.hom) =
    SSet.yonedaEquiv.symm (nerveEquiv.symm ((0, 1) : Square)) := by
  rw [nerveCoconeDiagram_inr_assoc]
  apply (SSet.yonedaEquiv (X := nerve Square) (n := ⦋0⦌)).injective
  simp only [SSet.yonedaEquiv_comp]
  exact nerveMap_app_mk₀ _ _

end KappaSmallColimitPreservationExamples
