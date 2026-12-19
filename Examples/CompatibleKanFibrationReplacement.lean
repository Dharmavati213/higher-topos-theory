module

import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

open CategoryTheory HigherToposTheory HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace CompatibleKanFibrationReplacementExamples

private def growingPath : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ coherentIso.sourceInclusion.{0}

private def constantPath : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (𝟙 coherentIso.{0})

private def toConstantPath : growingPath ⟶ constantPath :=
  ComposableArrows.homMk₁ coherentIso.sourceInclusion (𝟙 _) (by
    change coherentIso.sourceInclusion ≫ 𝟙 _ = coherentIso.sourceInclusion ≫ 𝟙 _
    rfl)

private theorem coherentIso_kan : coherentIso.{0}.KanComplex := by
  apply (isFibrant_iff _).2
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)

private def transition : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

-- The inclusion of the source vertex is replaced compatibly with the
-- transition from the point to the walking isomorphism.
example : ∃ (W : Fin 2 ⥤ SSet.{0}) (i : growingPath ⟶ W) (p : W ⟶ constantPath),
    growingPath.map transition ≫ i.app 1 = i.app 0 ≫ W.map transition ∧
    W.map transition ≫ p.app 1 = p.app 0 ≫ constantPath.map transition ∧
    i.app 0 ≫ p.app 0 = coherentIso.sourceInclusion ∧
    HasSimplicialHomotopyInverse (i.app 0) ∧ Fibration (p.app 0) := by
  have hGrowing (j : Fin 2) : (growingPath.obj j).KanComplex := by
    fin_cases j
    · exact kanComplex_standardPoint
    · exact coherentIso_kan
  have hConstant (j : Fin 2) : (constantPath.obj j).KanComplex := by
    fin_cases j <;> exact coherentIso_kan
  obtain ⟨W, i, p, fac, hW⟩ :=
    exists_compatibleKanFibrationReplacement toConstantPath hGrowing hConstant
  exact ⟨W, i, p, i.naturality transition, p.naturality transition,
    NatTrans.congr_app fac 0, (hW 0).2.2.1, (hW 0).2.2.2⟩

end CompatibleKanFibrationReplacementExamples
