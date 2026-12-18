module

import HigherToposTheory.Chapter3.MarkedAnodyneReplacement

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace MarkedAnodyneReplacementExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev source := MarkedSSetOver.mk (flat.obj interval) (𝟙 interval)
private noncomputable abbrev replacement := (markedAnodyneReplacement interval).obj source
private noncomputable abbrev unit := (markedAnodyneReplacementUnit interval).app source

-- The chosen replacement of the flat-marked interval has a marked lift of
-- the nondegenerate edge ending at the image of the specified vertex.
example : markedAnodyne unit.left ∧ ∃ e : (Δ[1] : SSet.{0}) ⟶ replacement.left.obj,
    e ∈ replacement.left.marked ∧ e ≫ replacement.hom.hom = 𝟙 interval ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ unit.left.hom := by
  refine ⟨markedAnodyneReplacementUnit_markedAnodyne source, ?_⟩
  have hUnit : unit.left.hom ≫ replacement.hom.hom = 𝟙 interval :=
    congrArg MarkedSSet.Hom.hom (Over.w unit)
  obtain ⟨hp, hMarked⟩ := (rlp_markedAnodyne_toSharp_iff replacement.left replacement.hom.hom).1
    (markedAnodyneReplacement_rlp source)
  obtain ⟨e, hEnd, hBase, hCart⟩ := hp.2 (𝟙 interval)
    (stdSimplex.δ (0 : Fin 2) ≫ unit.left.hom) (by rw [Category.assoc, hUnit])
  exact ⟨e, (hMarked e).2 hCart, hBase, hEnd⟩

end MarkedAnodyneReplacementExamples
