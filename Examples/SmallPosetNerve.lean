module

import HigherToposTheory.Chapter5.SmallPosetNerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-! A nonconstant finite-poset diagram and its right cone for HTT Remark 5.3.1.12. -/

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

private def chainInclusion : Fin 2 →o Fin 3 where
  toFun i := Fin.castLE (by decide) i
  monotone' := fun _ _ h ↦ h

private def chainDiagram : nerve (Fin 2) ⟶ nerve (Fin 3) :=
  nerveMap chainInclusion.toFunctor

private def sourceEdge : (nerve (Fin 2)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

private def targetEdge : (nerve (Fin 3)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 1 by decide))

-- The diagram includes the first two vertices of a three-element chain. Its cone
-- restricts exactly to the diagram and keeps its nondegenerate edge on the base.
-- The regular cardinal and the nerve live in different universes.
example : ∃ g : simplicialRightCone (nerve (Fin 2)) ⟶ nerve (Fin 3),
    simplicialRightConeDiagram.app (nerve (Fin 2)) ≫ g = chainDiagram ∧
      ((simplicialRightConeDiagram.app (nerve (Fin 2)) ≫ g).app (op ⦋1⦌)) sourceEdge ∈
        (nerve (Fin 3)).nonDegenerate 1 := by
  have hC : IsKappaFiltered (nerve (Fin 3)) Cardinal.aleph0.{1} :=
    (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
      fun _ _ ↦ ⟨⊤, fun _ _ ↦ le_top⟩
  have hA : HasCardinalLT (Fin 2) Cardinal.aleph0.{1} :=
    hasCardinalLT_of_finite _ _ le_rfl
  obtain ⟨g, hg⟩ := hC.extend_posetNerve hA chainDiagram
  have he : chainDiagram.app (op ⦋1⦌) sourceEdge = targetEdge := by
    unfold chainDiagram sourceEdge targetEdge
    rw [nerveMap_app_mk₁]
    rfl
  refine ⟨g, hg, ?_⟩
  rw [hg, he, PartialOrder.mem_nerve_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (0 : Fin 3) < 1
  decide
