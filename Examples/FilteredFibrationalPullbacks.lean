module

import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial SSet.modelCategoryQuillen

namespace FilteredFibrationalPullbacksExamples

-- The transition grows from the point to the actual walking isomorphism.
private def growingPath : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ coherentIso.sourceInclusion.{0}

private noncomputable abbrev pointDiagram : Fin 2 ⥤ SSet.{0} := (Functor.const (Fin 2)).obj (⊤_ SSet.{0})

private noncomputable def collapsePath : growingPath ⟶ pointDiagram where
  app _ := terminal.from _
  naturality _ _ _ := terminal.hom_ext _ _

private theorem growingPath_kan (j : Fin 2) : (growingPath.obj j).KanComplex := by
  fin_cases j
  · exact kanComplex_standardPoint
  · change coherentIso.{0}.KanComplex
    apply (isFibrant_iff _).2
    exact (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)

private theorem collapsePath_fibration (j : Fin 2) : Fibration (collapsePath.app j) := by
  let := growingPath_kan j
  exact (isFibrant_iff _).1 inferInstance

-- Both copies of the path diagram grow, and the strict pullback at each stage
-- maps to the homotopy pullback square of the two colimit maps.
example : IsHomotopyCartesian (colimMap (pullback.fst collapsePath collapsePath))
    (colimMap (pullback.snd collapsePath collapsePath))
    (colimMap collapsePath) (colimMap collapsePath) := by
  let pb := IsPullback.of_hasPullback collapsePath collapsePath
  have stage (j : Fin 2) : IsPullback ((pullback.fst collapsePath collapsePath).app j)
      ((pullback.snd collapsePath collapsePath).app j) (collapsePath.app j) (collapsePath.app j) :=
    pb.map ((evaluation (Fin 2) SSet.{0}).obj j)
  have hPoint (j : Fin 2) : (pointDiagram.obj j).KanComplex := by
    change (⊤_ SSet.{0}).KanComplex
    let : IsIso (terminal.from (⊤_ SSet.{0})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    exact (isFibrant_iff _).2 inferInstance
  have hPullback (j : Fin 2) : ((pullback collapsePath collapsePath).obj j).KanComplex := by
    let := growingPath_kan j
    let : Fibration ((pullback.snd collapsePath collapsePath).app j) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (SSet.modelCategoryQuillen.J.rlp.of_isPullback (stage j)
          ((SSet.modelCategoryQuillen.fibration_iff _).1 (collapsePath_fibration j)))
    exact isFibrant_of_fibration ((pullback.snd collapsePath collapsePath).app j)
  refine isHomotopyCartesian_colimMap_of_filtered_of_fibration pb.toCommSq hPullback
    growingPath_kan growingPath_kan hPoint collapsePath_fibration (fun j ↦ ?_)
  let := collapsePath_fibration j
  exact isHomotopyCartesian_of_isPullback (stage j)

end FilteredFibrationalPullbacksExamples
