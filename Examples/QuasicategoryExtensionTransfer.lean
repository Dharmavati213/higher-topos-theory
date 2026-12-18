module

import HigherToposTheory.Chapter2.QuasicategoryExtensionTransfer
import LeanFormalizations.Quasicategories.CoherentCylinder
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

namespace HigherToposTheory

-- Project the coherent cylinders on a vertex and on the interval to their
-- bases. The extension upstairs gives an exact extension of the endpoint map.
example :
    ∃ g : (Δ[1] : SSet.{0}) ⟶ Δ[1],
      stdSimplex.δ (1 : Fin 2) ≫ g = stdSimplex.δ (1 : Fin 2) := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := ⟨innerFibrations.of_isIso _⟩
  let : Quasicategory (Δ[1] : SSet.{0}) := quasicategory_of_innerFibration e.hom
  let j : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let a := fst (Δ[0] : SSet.{0}) coherentIso.{0}
  let b := fst (Δ[1] : SSet.{0}) coherentIso.{0}
  have sq : CommSq (j ▷ coherentIso.{0}) a b j := ⟨
    CartesianMonoidalCategory.whiskerRight_fst _ _⟩
  exact (exists_extension_iff_of_categoricalEquivalences sq
    (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst Δ[0]))
    (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst Δ[1]))
    j).2 ⟨b, sq.w⟩

end HigherToposTheory
