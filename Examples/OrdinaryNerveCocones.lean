module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones

/-!
# Cocones on a walking arrow

For the inclusion `0 → 1` in the three-element chain, the cocone with apex
`1` is colimiting and the cocone with apex `2` fails to be colimiting.
Their nonidentity cocone morphism projects to the edge `1 → 2`.
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open scoped Simplicial

namespace OrdinaryNerveCoconesExamples

private def walkingInclusion : Fin 2 ⥤ Fin 3 :=
  Fin.castSuccFunctor 2

private theorem included_le_one (i : Fin 2) : walkingInclusion.obj i ≤ 1 := by
  fin_cases i <;> decide

private def atVertex (k : Fin 3) (hk : 1 ≤ k) : Cocone walkingInclusion where
  pt := k
  ι :=
    { app := fun i ↦ homOfLE ((included_le_one i).trans hk)
      naturality := by intros; apply Subsingleton.elim }

private abbrev atOne : Cocone walkingInclusion := atVertex 1 (by decide)
private abbrev atTwo : Cocone walkingInclusion := atVertex 2 (by decide)

private def atOne_isColimit : IsColimit atOne where
  desc s := s.ι.app (1 : Fin 2)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

example : walkingInclusion.obj (0 : Fin 2) ≠ walkingInclusion.obj (1 : Fin 2) := by
  decide

example : IsColimitDiagram (nerveCoconeDiagram atOne) :=
  (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨atOne_isColimit⟩

example : ¬ IsColimitDiagram (nerveCoconeDiagram atTwo) := by
  intro h
  obtain ⟨hc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1 h
  have hle : (2 : Fin 3) ≤ 1 := leOfHom (hc.desc atOne)
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) hle

example : SSet.yonedaEquiv (ordinaryNerveCoconeLeg 0 ≫ nerveCoconeDiagram atOne) =
    ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
  nerveCoconeDiagram_leg atOne 0

private def oneToTwo : atOne ⟶ atTwo where
  hom := homOfLE (by decide : (1 : Fin 3) ≤ 2)
  w _ := Subsingleton.elim _ _

example :
    (simplicialUndercategoryProjection (nerveMap walkingInclusion)).app (op ⦋1⦌)
      ((nerveCoconeComparison walkingInclusion).app (op ⦋1⦌)
        (ComposableArrows.mk₁ oneToTwo)) =
      ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
  change ((nerveCoconeComparison walkingInclusion ≫
      simplicialUndercategoryProjection (nerveMap walkingInclusion)).app (op ⦋1⦌))
      (ComposableArrows.mk₁ oneToTwo) = _
  rw [nerveCoconeComparison_projection, nerveMap_app_mk₁]
  rfl

end OrdinaryNerveCoconesExamples
