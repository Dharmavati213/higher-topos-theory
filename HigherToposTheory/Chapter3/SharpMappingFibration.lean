module

public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter3.SharpRightAnodyne

/-!
# Fibrations of sharp mapping spaces

[HTT Lemma 3.1.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)
(April 9, 2017, printed p. 157).

The marked pushout-product comparison supplies lifts against marked anodyne maps.
On marked cores it gives a right fibration. Its target is the equivalence core
of the flat mapping quasicategory, so it is a Kan fibration.
-/

public section

open CategoryTheory SSet
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- Precomposition with a cofibration into a marked fibration induces a Kan fibration
on sharp mapping spaces. -/
theorem fibration_sharpMapOverPrecomp {X Y Z : MarkedSSetOver S} (i : X ⟶ Y)
    (hi : cofibrations i.left) (hZ : markedAnodyne.rlp Z.hom) :
    Fibration (sharpMapOverPrecomp i Z) := by
  let : (sharpMapOver X Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver X hZ).1
  apply fibration_of_isRightFibration_of_kanComplex
  apply (isRightFibration_iff_rightFibrations _).2
  have h : sharpMapOverPrecomp i Z = markedCoreMap (markedMapOverPrecomp i Z) := by
    apply (cancel_mono (sharpMapOver X Z).ι).1
    rw [sharpMapOverPrecomp_ι, markedCoreMap_ι]
  rw [h]
  exact rightFibrations_markedCoreMap (rlp_markedAnodyne_markedMapOverPrecomp i hi hZ)

/-- HTT Lemma 3.1.3.6. Restriction along a cofibration of marked simplicial sets over
`S` gives a Kan fibration of sharp mapping spaces into a Cartesian fibration with
its Cartesian marking. -/
theorem fibration_sharpMapOverPrecomp_natural {X Y : MarkedSSetOver S} (i : X ⟶ Y)
    (hi : cofibrations i.left) {Z : SSet.{u}} {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    Fibration (sharpMapOverPrecomp i (MarkedSSetOver.mk (natural p hp) p)) :=
  fibration_sharpMapOverPrecomp i hi (rlp_markedAnodyne_naturalHom hp)

end HigherToposTheory.MarkedSSet
