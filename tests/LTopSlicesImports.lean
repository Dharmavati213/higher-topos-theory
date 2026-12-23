module

import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import HigherToposTheory.Chapter6.LTopSlicePushouts

/-!
Narrow import test for slices in `LTop`: the public names, seen from a module that imports only the
two final files.
-/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``SimplicialSubcategory.toSimplicialCategory,
  ``SimplicialSubcategory.mono_nerve_inclusion,
  ``isLimitDiagram_strictKanCone_iff_of_natTrans,
  ``isLimitDiagram_strictKanCone_square_of_homotopyPullback,
  ``lTopSubcategory,
  ``lTopSimplicial,
  ``lTopNerveIso,
  ``lTopNerveIso_hom_ι,
  ``lTopHomIso,
  ``kanComplex_lTopSimplicial_hom,
  ``lTopArrow,
  ``lTopArrow_ι,
  ``lTopArrow_eComp_lTopHomIso,
  ``lTopHomIso_lTopArrow,
  ``isPushoutSquare_iff_isPullbackSquare_op,
  ``isPushoutSquare_of_homotopyPullback,
  ``isPushoutSquare_commSquareDiagram,
  ``LTopStrict.eHomWhiskerRight_hom,
  ``lTopSquare,
  ``isPushoutSquare_lTopSquare,
  ``lTopEdge,
  ``homMk_lTopEdge_comp,
  ``isIso_homMk_lTopEdge,
  ``isSquareWithSides_lTopSquare,
  ``IsSquareWithSides.exists_replace_corner,
  ``exists_isPushoutSquare_slice,
  ``exists_isPushoutSquare_lTop_slice,
  ``exists_mappingSpace_equivalence_sectionPairs_fiber,
  ``lTopSectionPairs,
  ``lTopSectionPairsProjection,
  ``lTopSectionEvaluation,
  ``lTopSectionEvaluation_projection,
  ``fibration_lTopSectionPairsProjection,
  ``exists_mappingSpace_equivalence_lTopSectionPairs_fiber,
  ``categoricalEquivalences_lTopSectionEvaluation_slice]

/-- The evaluation at a section determines the composition with `p` on every mapping space. -/
example {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1} (hp : IsInverseImageFunctor p)
    {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U))
    (ho : LeanFormalizations.Quasicategories.IsFinal A.val.1 o) (Z : LTopStrict.{u})
    (k l : (A ⟶[SSet.{u + 2}] Z) _⦋0⦌)
    (h : (lTopSectionEvaluation hp α ho Z).app _ k = (lTopSectionEvaluation hp α ho Z).app _ l) :
    (eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hp) Z).app _ k =
      (eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hp) Z).app _ l := by
  rw [← lTopSectionEvaluation_projection hp α ho Z]
  exact congrArg ((lTopSectionPairsProjection U Z).app _) h
