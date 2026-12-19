module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The boundary of a cube as a Euclidean sphere

The hom-space calculation in
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403)
uses the boundary of the `(n + 1)`-cube as an `n`-sphere. The same
homeomorphism identifies the ambient cube with the closed unit ball and the
actual cube boundary with its unit sphere.
-/

public section

open Set
open scoped Topology unitInterval

namespace HigherToposTheory.CubeBoundarySphere

noncomputable section

private abbrev box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc 0 1

private theorem box_compact (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem box_interior (d : ℕ) :
    interior (box d) = Set.univ.pi (fun _ ↦ Set.Ioo 0 1) := by
  rw [interior_pi_set (Set.toFinite _)]
  simp only [interior_Icc]

private def cubeToBox (d : ℕ) : (I^(Fin d)) ≃ₜ box d where
  toFun x := ⟨fun i ↦ (x i).val, fun i _ ↦ (x i).property⟩
  invFun x i := ⟨x.val i, x.property i (Set.mem_univ i)⟩
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  continuous_toFun := (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  continuous_invFun := continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

private theorem mem_box_frontier_iff {d : ℕ} (x : I^(Fin d)) :
    (cubeToBox d x).val ∈ frontier (box d) ↔ x ∈ Cube.boundary (Fin d) := by
  rw [← closure_sdiff_interior, (box_compact d).isClosed.closure_eq, box_interior]
  constructor
  · intro hx
    by_contra h
    apply hx.2
    intro i _
    refine ⟨lt_of_le_of_ne (x i).property.1 (fun e ↦ h ⟨i, Or.inl (Subtype.ext e.symm)⟩),
      lt_of_le_of_ne (x i).property.2 (fun e ↦ h ⟨i, Or.inr (Subtype.ext e)⟩)⟩
  · rintro ⟨i, e | e⟩
    · refine ⟨(cubeToBox d x).property, ?_⟩
      intro h
      exact (h i (Set.mem_univ i)).1.ne' (congrArg Subtype.val e)
    · refine ⟨(cubeToBox d x).property, ?_⟩
      intro h
      exact (h i (Set.mem_univ i)).2.ne (congrArg Subtype.val e)

private abbrev euclideanBall (d : ℕ) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

private abbrev euclideanSphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private theorem ambient_exists (d : ℕ) :
    ∃ e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d),
      e '' box d = euclideanBall d ∧ e '' frontier (box d) = euclideanSphere d := by
  let coords := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let s := coords '' box d
  have hBox : Convex ℝ (box d) := convex_pi fun _ _ ↦ convex_Icc _ _
  have hc : Convex ℝ s := hBox.linear_image coords.toLinearMap
  have hi : (interior s).Nonempty := by
    change (interior (coords.toHomeomorph '' box d)).Nonempty
    rw [← coords.toHomeomorph.image_interior]
    apply Set.Nonempty.image
    rw [box_interior]
    exact ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num⟩
  have hCompact : IsCompact s := (box_compact d).image coords.continuous
  obtain ⟨radial, _, hball, hsphere⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hCompact.isBounded
  refine ⟨coords.toHomeomorph.trans radial, ?_, ?_⟩
  · change (fun x ↦ radial (coords x)) '' box d = _
    rw [← Set.image_image radial coords (box d)]
    simpa only [hCompact.isClosed.closure_eq] using hball
  · change (fun x ↦ radial (coords x)) '' frontier (box d) = _
    rw [← Set.image_image radial coords (frontier (box d))]
    have he : coords '' frontier (box d) = frontier s := coords.toHomeomorph.image_frontier _
    rw [he]
    exact hsphere

private def ambient (d : ℕ) : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (ambient_exists d).choose

private theorem ambient_ball (d : ℕ) : ambient d '' box d = euclideanBall d :=
  (ambient_exists d).choose_spec.1

private theorem ambient_sphere (d : ℕ) : ambient d '' frontier (box d) = euclideanSphere d :=
  (ambient_exists d).choose_spec.2

/-- The `(n + 1)`-cube is homeomorphic to the Euclidean closed unit ball. -/
def cubeToBall (n : ℕ) : (I^(Fin (n + 1))) ≃ₜ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (cubeToBox (n + 1)).trans (((ambient (n + 1)).image (box (n + 1))).trans
    (Homeomorph.setCongr (ambient_ball (n + 1))))

/-- A point of the actual cube boundary maps to the unit sphere, and every
point of the cube that maps to the sphere lies on its boundary. -/
theorem cubeToBall_mem_sphere_iff (n : ℕ) (x : I^(Fin (n + 1))) :
    (cubeToBall n x).val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔
      x ∈ Cube.boundary (Fin (n + 1)) := by
  change ambient (n + 1) (cubeToBox (n + 1) x).val ∈ euclideanSphere (n + 1) ↔ _
  rw [← ambient_sphere, (ambient (n + 1)).injective.mem_set_image]
  exact mem_box_frontier_iff x

private def sphereInBall (d : ℕ) :
    {x : euclideanBall d // x.val ∈ euclideanSphere d} ≃ₜ euclideanSphere d where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, Metric.sphere_subset_closedBall x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The homeomorphism of the actual cube boundary with the Euclidean unit sphere. -/
def cubeBoundaryToSphere (n : ℕ) : Cube.boundary (Fin (n + 1)) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  let restriction : Cube.boundary (Fin (n + 1)) ≃ₜ
      {x : euclideanBall (n + 1) // x.val ∈ euclideanSphere (n + 1)} :=
    (cubeToBall n).subtype
      (p := fun x : I^(Fin (n + 1)) ↦ x ∈ Cube.boundary (Fin (n + 1)))
      (q := fun x : euclideanBall (n + 1) ↦ x.val ∈ euclideanSphere (n + 1))
      (fun x ↦ (cubeToBall_mem_sphere_iff n x).symm)
  restriction.trans (sphereInBall (n + 1))

/-- The boundary homeomorphism is the restriction of the ambient cube
homeomorphism to the actual inclusion of the boundary. -/
@[simp] theorem cubeBoundaryToSphere_val (n : ℕ) (x : Cube.boundary (Fin (n + 1))) :
    (cubeBoundaryToSphere n x).val = (cubeToBall n x.val).val := by rfl

end

end HigherToposTheory.CubeBoundarySphere
