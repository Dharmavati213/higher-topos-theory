module

import HigherToposTheory.Chapter4.CartesianPrismExtension

/-!
Import checks for HTT Lemma 4.2.2.3.
See `Examples/PrismExtensionAtPoint.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
  HigherToposTheory HigherToposTheory.MarkedSSet HigherToposTheory.LastHornPrism
open scoped Simplicial

universe u

namespace CartesianPrismExtensionImportTests

noncomputable section

/-! ### The marked anodyne inclusion -/

example (n : ℕ) (A : SSet.{u}) : markedAnodyne.{u}
    (flat.obj A ◁ (lastHornPrismMarked n).comapHom (lastHornBoundaryPrism (n + 1)).ι) :=
  markedAnodyne_whiskerLeft (markedAnodyne_lastHornPrismMarked n) _

/-! ### The steps of the filtration -/

example (m : ℕ) : (innerStage.{u} m).preimage (prismSimplex 0) = Λ[m + 2, Fin.last (m + 2)] := by
  rw [innerStage_eq_collapseHorn, collapseHorn_preimage]

example : List Lean.Name := [
  ``HigherToposTheory.exists_lift_lastHornBoundaryPrism,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_lastHornPrismMarked,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_comapHomOfLE,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_collapseHorn_le_top,
  ``HigherToposTheory.LastHornPrism.innerAnodyne_attachStage,
  ``HigherToposTheory.LastHornPrism.attachStage_preimage,
  ``HigherToposTheory.LastHornPrism.innerStage_eq_collapseHorn,
  ``HigherToposTheory.LastHornPrism.collapseHorn_sup_range,
  ``HigherToposTheory.LastHornPrism.innerAnodyne_innerStage,
  ``HigherToposTheory.finalEdge_comp_prismSimplex_zero]

end

end CartesianPrismExtensionImportTests
