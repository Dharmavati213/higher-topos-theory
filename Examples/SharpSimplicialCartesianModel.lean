module

import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter3.SharpMarkingOverPoint

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SharpSimplicialCartesianModel

private abbrev S : SSet.{0} := Δ[2]
private abbrev hornParameter : (Λ[1, 0] : SSet.{0}) ⟶ Δ[1] := (horn 1 0).ι

private def boundaryOverTriangle :
    MarkedSSetOver.mk (flat.obj (boundary 2 : SSet.{0})) (boundary 2).ι ⟶
      MarkedSSetOver.mk (flat.obj S) (𝟙 S) :=
  Over.homMk (flat.map (boundary 2).ι) (MarkedSSet.hom_ext (Category.comp_id _))

private def innerHornOverTriangle :
    MarkedSSetOver.mk (flat.obj (Λ[2, 1] : SSet.{0})) (horn 2 1).ι ⟶
      MarkedSSetOver.mk (flat.obj S) (𝟙 S) :=
  Over.homMk (flat.map (horn 2 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

-- A nonidentity marked boundary inclusion over the triangle and an outer horn
-- parameter. Both exterior coprojections survive the change of base literally.
example :
    let P := sharpTensorPushoutProduct hornParameter boundaryOverTriangle
    let Q := exteriorPushoutProduct (sharpOverPointMap hornParameter) boundaryOverTriangle
    P.inl.left = Q.inl.left ∧ P.inr.left = Q.inr.left ∧
      cofibrations P.ι.left ∧ IsCartesianEquivalence P.ι := by
  have h := cartesian_sharpTensorPushoutProduct hornParameter boundaryOverTriangle
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (boundary.{0} 2).ι))) inferInstance
  exact ⟨rfl, rfl, h.1, h.2 (Or.inr
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences hornParameter).1
      (anodyneExtensions.horn_ι 0)).2)⟩

-- A boundary parameter uses the other acyclicity clause. Its target is the
-- actual tensor over the triangle, with the underlying second projection.
example :
    let Q := sharpTensorPushoutProduct (boundary.{0} 1).ι innerHornOverTriangle
    (((sharpTensorBifunctor S).obj Δ[1]).obj (MarkedSSetOver.mk (flat.obj S) (𝟙 S))).hom.hom =
      snd (Δ[1] : SSet.{0}) S ≫ 𝟙 S ∧
        cofibrations Q.ι.left ∧ IsCartesianEquivalence Q.ι := by
  have h := cartesian_sharpTensorPushoutProduct (boundary.{0} 1).ι innerHornOverTriangle
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (horn.{0} 2 1).ι))) inferInstance
  exact ⟨sharpTensor_obj_hom _ _, h.1, h.2 (Or.inl
    (isCartesianEquivalence_of_markedAnodyne innerHornOverTriangle
      (markedAnodyne_flat_map_horn_ι (by decide) (by decide))))⟩

end HigherToposTheory.Examples.SharpSimplicialCartesianModel
