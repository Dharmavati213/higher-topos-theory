module

public import HigherToposTheory.Chapter1.CubeBoundarySphere
public import HigherToposTheory.Chapter1.SphereExtendsToBall

/-!
# Extending a map on the actual cube boundary

In the converse proof of
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403),
the freely nullhomotopic map on the boundary of the earlier-coordinate cube
extends over that cube. Its boundary sphere has dimension `n - 2` for the
source's `(n - 1)`-cube. The homeomorphisms of the boundary and the cube
identify the actual inclusions, so the extension agrees with the prescribed
map along the cube boundary.
-/

public section

open scoped Topology unitInterval

universe u

namespace HigherToposTheory.CubeBoundarySphere

open SphereExtendsToBall

/-- The homeomorphisms of the cube and its boundary identify the actual
boundary inclusion with the inclusion of the unit sphere in the closed ball. -/
theorem cubeToBall_comp_subtypeVal (d : ℕ) :
    (ContinuousMap.ofClass (cubeToBall d)).comp (ContinuousMap.subtypeVal _) =
      (sphereInclusion d).comp (ContinuousMap.ofClass (cubeBoundaryToSphere d)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (cubeToBall d x.val).val = (sphereInclusion d (cubeBoundaryToSphere d x)).val
  rw [sphereInclusion_val, cubeBoundaryToSphere_val]

/-- A map on the actual boundary of the `(d + 1)`-cube extends over the cube
exactly when its transport to the Euclidean `d`-sphere is freely nullhomotopic. -/
theorem homotopic_const_iff_exists_cube_extension (d : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f : C(Cube.boundary (Fin (d + 1)), Y)) :
    (∃ y : Y, (f.comp (ContinuousMap.ofClass (cubeBoundaryToSphere d).symm)).Homotopic
      (ContinuousMap.const _ y)) ↔
      ∃ g : C(I^(Fin (d + 1)), Y), g.comp (ContinuousMap.subtypeVal _) = f := by
  rw [homotopic_const_iff_exists_extension]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.comp (ContinuousMap.ofClass (cubeToBall d)), ContinuousMap.ext fun x ↦ ?_⟩
    change g (cubeToBall d x.val) = f x
    rw [show cubeToBall d x.val = sphereInclusion d (cubeBoundaryToSphere d x) from
      DFunLike.congr_fun (cubeToBall_comp_subtypeVal d) x]
    have h := DFunLike.congr_fun hg (cubeBoundaryToSphere d x)
    change g (sphereInclusion d (cubeBoundaryToSphere d x)) =
      f ((cubeBoundaryToSphere d).symm (cubeBoundaryToSphere d x)) at h
    simpa only [Homeomorph.symm_apply_apply] using h
  · rintro ⟨g, hg⟩
    refine ⟨g.comp (ContinuousMap.ofClass (cubeToBall d).symm), ContinuousMap.ext fun x ↦ ?_⟩
    change g ((cubeToBall d).symm (sphereInclusion d x)) = f ((cubeBoundaryToSphere d).symm x)
    have h := DFunLike.congr_fun (cubeToBall_comp_subtypeVal d) ((cubeBoundaryToSphere d).symm x)
    change cubeToBall d ((cubeBoundaryToSphere d).symm x).val =
      sphereInclusion d (cubeBoundaryToSphere d ((cubeBoundaryToSphere d).symm x)) at h
    rw [Homeomorph.apply_symm_apply] at h
    rw [← h, Homeomorph.symm_apply_apply]
    exact DFunLike.congr_fun hg ((cubeBoundaryToSphere d).symm x)

end HigherToposTheory.CubeBoundarySphere
