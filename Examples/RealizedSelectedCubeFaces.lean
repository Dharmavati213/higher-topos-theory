module

import HigherToposTheory.Chapter1.RealizedSelectedCubeFaces

open HigherToposTheory.RealizedBooleanCube SSet Simplicial
open scoped unitInterval Topology

namespace RealizedSelectedCubeFacesExamples

noncomputable section

private def midpoint : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem midpoint_ne_zero : midpoint ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  norm_num [midpoint] at he

private theorem midpoint_ne_one : midpoint ≠ 1 := by
  intro h
  have he := congrArg Subtype.val h
  norm_num [midpoint] at he

private def sideMidpoint : Fin 2 → I :=
  Fin.snoc (fun _ : Fin 1 ↦ 0) midpoint

private def squarePoint (t : I) : Fin 2 → I :=
  Fin.snoc (fun _ : Fin 1 ↦ midpoint) t

private theorem squarePoint_earlier_not_boundary (t : I) :
    Fin.init (squarePoint t) ∉ Cube.boundary (Fin 1) := by
  simp [Cube.boundary, squarePoint, midpoint_ne_zero, midpoint_ne_one]

-- Taking the inverse of the restricted homeomorphism gives a point whose
-- actual realized inclusion has coordinates (1/2, 0).
example :
    ∃ y : |(boundaryCylinderWithLowerFace.{0} 1 : SSet)|,
      toTop.map (boundaryCylinderWithLowerFace 1).ι y = (homeo 2).symm (squarePoint 0) := by
  let t : ↥(Set.ofPred fun x : Fin 2 → I ↦ Fin.init x ∈ Cube.boundary (Fin 1) ∨ x (Fin.last 1) = 0) :=
    ⟨squarePoint 0, Or.inr (Fin.snoc_last _ _)⟩
  let e := boundaryCylinderWithLowerFaceHomeo.{0} 1
  refine ⟨e.symm t, (homeo 2).injective ?_⟩
  rw [← boundaryCylinderWithLowerFaceHomeo_apply, (homeo 2).apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply t)

-- The lower midpoint is outside the earlier-coordinate boundary cylinder.
example :
    (homeo.{0} 2).symm (squarePoint 0) ∉ Set.range (toTop.map (boundaryCylinder 1).ι) := by
  rw [range_boundaryCylinder, Set.mem_preimage, Homeomorph.apply_symm_apply]
  exact squarePoint_earlier_not_boundary 0

-- The point directly above it is outside the union with the lower face.
example :
    (homeo.{0} 2).symm (squarePoint 1) ∉
      Set.range (toTop.map (boundaryCylinderWithLowerFace 1).ι) := by
  rw [range_boundaryCylinderWithLowerFace, Set.mem_preimage, Homeomorph.apply_symm_apply]
  rintro (h | h)
  · exact squarePoint_earlier_not_boundary 1 h
  · have he : (1 : I) = 0 := by simpa only [squarePoint, Fin.snoc_last] using h
    exact one_ne_zero he

-- The cylinder inclusion into the enlarged union preserves the side midpoint.
example :
    ∃ y : |(boundaryCylinder.{0} 1 : SSet)|,
      (boundaryCylinderWithLowerFaceHomeo 1
        (toTop.map (Subcomplex.homOfLE (boundaryCylinder_le_boundaryCylinderWithLowerFace 1))
          y)).val = sideMidpoint := by
  let t : ↥(Set.ofPred fun x : Fin 2 → I ↦ Fin.init x ∈ Cube.boundary (Fin 1)) :=
    ⟨sideMidpoint, ⟨0, Or.inl rfl⟩⟩
  let e := boundaryCylinderHomeo.{0} 1
  refine ⟨e.symm t, ?_⟩
  rw [boundaryCylinderWithLowerFaceHomeo_on_cylinder]
  exact congrArg Subtype.val (e.apply_symm_apply t)

-- There are no earlier coordinate faces when the earlier cube has dimension zero.
example : Set.range (toTop.map (boundaryCylinder.{0} 0).ι) = ∅ := by
  rw [range_boundaryCylinder]
  ext z
  simp [Cube.boundary]

end

end RealizedSelectedCubeFacesExamples
