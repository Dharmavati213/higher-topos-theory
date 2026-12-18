module

import HigherToposTheory.Chapter3.CartesianFibrantNaturalMarking
import HigherToposTheory.Chapter3.MarkedPushoutProducts

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace CartesianFibrantNaturalMarkingExamples

private abbrev interval := (Δ[1] : SSet.{0})

-- Every lift into the maximally marked identity over the interval is the
-- structure map of the source of the extension.
example : IsCartesianFibrant (Over.mk (𝟙 (sharp.obj interval))) := by
  intro A B i _ _ a
  refine ⟨Over.homMk B.hom (Category.comp_id _), Over.OverMorphism.ext ?_⟩
  change i.left ≫ B.hom = a.left
  have ha := Over.w a
  change a.left ≫ 𝟙 _ = A.hom at ha
  exact (Over.w i).trans ((Category.comp_id a.left).symm.trans ha).symm

-- The flat marking omits the nondegenerate edge even though the underlying
-- structure map is the identity Cartesian fibration.
example : ¬ IsCartesianFibrant (MarkedSSetOver.mk (flat.obj interval) (𝟙 interval)) := by
  intro h
  obtain ⟨hp, hMark⟩ := h.exists_eq_natural
  change flat.obj interval = natural (𝟙 interval) hp at hMark
  have hEdge : IsCartesianEdge (𝟙 interval) (𝟙 interval) := isCartesianEdge_of_isIso _ _
  have hNatural : (𝟙 interval) ∈ (natural (𝟙 interval) hp).marked := hEdge
  have hMarks : (flat.obj interval).marked = (natural (𝟙 interval) hp).marked := by
    change MarkedSSet.mk interval (flat.obj interval).marked (flat.obj interval).const_mem =
      MarkedSSet.mk interval (natural (𝟙 interval) hp).marked (natural (𝟙 interval) hp).const_mem
      at hMark
    exact eq_of_heq (MarkedSSet.mk.inj hMark).2
  have hFlat : (𝟙 interval) ∈ (flat.obj interval).marked := hMarks.symm ▸ hNatural
  exact Fin.zero_ne_one ((mem_flat_stdSimplex_one_marked_iff _).1 hFlat)

end CartesianFibrantNaturalMarkingExamples
