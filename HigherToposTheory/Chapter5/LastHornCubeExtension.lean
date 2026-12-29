module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import HigherToposTheory.Chapter1.RealizedSelectedCubeFaces

/-!
# The lower face extension in the last-horn cube

In the endpoint coordinates of HTT Proposition 5.3.1.15 (April 2017
edition, printed p. 385), the boundary cylinder is obtained by allowing
the last coordinate to vary while the earlier coordinates lie on their
cube boundary. The penultimate coface supplies the face with last
coordinate zero.

A boundary map pulled back to the cylinder extends over the union with
that face exactly when it extends over the earlier cube. The extension
on the union is given by the same projection of coordinates as the
original cylinder map. The realized face charts transport this criterion
to the actual inclusion of the two realized subcomplexes. See the
[coordinate correction](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2379).
-/

public section

open scoped Topology unitInterval

universe u v

namespace HigherToposTheory.LastHornCubeExtension

/-- The cylinder over the boundary in the earlier coordinates. -/
@[expose]
def boundaryCylinder (d : ℕ) : Set (I^(Fin (d + 1))) :=
  {x | Fin.init x ∈ Cube.boundary (Fin d)}

/-- The cylinder together with the last-coordinate-zero face. -/
@[expose]
def cylinderWithLowerFace (d : ℕ) : Set (I^(Fin (d + 1))) :=
  boundaryCylinder d ∪ {x | x (Fin.last d) = 0}

/-- The actual inclusion of the boundary cylinder into the union. -/
def cylinderInclusion (d : ℕ) : C(boundaryCylinder d, cylinderWithLowerFace d) :=
  ContinuousMap.inclusion Set.subset_union_left

@[simp]
theorem cylinderInclusion_val {d : ℕ} (x : boundaryCylinder d) :
    (cylinderInclusion d x).val = x.val := by
  unfold cylinderInclusion
  rfl

/-- Projection of the cylinder to the boundary in the earlier coordinates. -/
def cylinderProjection (d : ℕ) : C(boundaryCylinder d, Cube.boundary (Fin d)) :=
  ⟨fun x ↦ ⟨Fin.init x.val, x.property⟩,
    (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_subtype_val).subtype_mk _⟩

/-- The lower face inserts zero as the last coordinate. -/
@[expose]
def lowerFace (d : ℕ) : C(I^(Fin d), cylinderWithLowerFace d) :=
  ⟨fun x ↦ ⟨Fin.snoc x 0, Or.inr (@Fin.snoc_last d (fun _ ↦ I) 0 x)⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using (continuous_const : Continuous fun _ : I^(Fin d) ↦ (0 : I))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous fun x : I^(Fin d) ↦ x j)⟩

/-- In cube coordinates the lower-face map appends zero. -/
theorem lowerFace_val {d : ℕ} (x : I^(Fin d)) :
    (lowerFace d x).val = Fin.snoc x 0 := rfl

/-- The underlying lower-face inclusion has exactly the claimed coordinate image. -/
theorem range_lowerFace (d : ℕ) :
    Set.range (fun x ↦ (lowerFace d x).val) = {x | x (Fin.last d) = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact @Fin.snoc_last d (fun _ ↦ I) 0 y
  · intro hx
    refine ⟨Fin.init x, ?_⟩
    change (lowerFace d (Fin.init x)).val = x
    rw [lowerFace_val, ← hx, Fin.snoc_init_self]

/-- Along the boundary of the earlier cube, the lower face factors through
the cylinder at height zero. -/
def lowerBoundary (d : ℕ) : C(Cube.boundary (Fin d), boundaryCylinder d) :=
  ⟨fun x ↦ ⟨(lowerFace d x.val).val, by
    change Fin.init (Fin.snoc (α := fun _ : Fin (d + 1) ↦ I) x.val 0) ∈ Cube.boundary (Fin d)
    simpa only [Fin.init_snoc] using x.property⟩,
    (continuous_subtype_val.comp ((lowerFace d).continuous.comp continuous_subtype_val)).subtype_mk _⟩

@[simp]
theorem cylinderProjection_lowerBoundary {d : ℕ} (x : Cube.boundary (Fin d)) :
    cylinderProjection d (lowerBoundary d x) = x := by
  apply Subtype.ext
  exact @Fin.init_snoc d (fun _ ↦ I) 0 x.val

@[simp]
theorem cylinderInclusion_lowerBoundary {d : ℕ} (x : Cube.boundary (Fin d)) :
    cylinderInclusion d (lowerBoundary d x) = lowerFace d x.val :=
  Subtype.ext rfl

variable {Y : Type v} [TopologicalSpace Y]

/-- Extend a map on the earlier cube to the union by forgetting the last coordinate. -/
@[expose]
def extend (d : ℕ) (F : C(I^(Fin d), Y)) : C(cylinderWithLowerFace d, Y) :=
  ⟨fun z ↦ F (Fin.init z.val),
    F.continuous.comp (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_subtype_val)⟩

/-- Pointwise values depend only on the earlier coordinates. -/
theorem extend_apply {d : ℕ} (F : C(I^(Fin d), Y)) (z : cylinderWithLowerFace d) :
    extend d F z = F (Fin.init z.val) := rfl

@[simp]
theorem extend_lowerFace {d : ℕ} (F : C(I^(Fin d), Y)) (x : I^(Fin d)) :
    extend d F (lowerFace d x) = F x := by
  rw [extend_apply, lowerFace_val, Fin.init_snoc]

/-- If `F` extends the original boundary map, the pulled back map extends
the prescribed cylinder values along the actual inclusion. -/
theorem extend_comp_cylinderInclusion {d : ℕ} {f : C(Cube.boundary (Fin d), Y)}
    {F : C(I^(Fin d), Y)} (hF : F.comp (ContinuousMap.subtypeVal _) = f) :
    (extend d F).comp (cylinderInclusion d) = f.comp (cylinderProjection d) := by
  ext x
  exact congrArg (fun g : C(Cube.boundary (Fin d), Y) ↦ g (cylinderProjection d x)) hF

/-- Extending the cylinder map over the added face is equivalent to
extending the original boundary map over the earlier cube. -/
theorem exists_extension_iff {d : ℕ} (f : C(Cube.boundary (Fin d), Y)) :
    (∃ G : C(cylinderWithLowerFace d, Y),
      G.comp (cylinderInclusion d) = f.comp (cylinderProjection d)) ↔
    (∃ F : C(I^(Fin d), Y), F.comp (ContinuousMap.subtypeVal _) = f) := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.comp (lowerFace d), ?_⟩
    ext x
    change G (lowerFace d x.val) = f x
    have h := congrArg (fun g : C(boundaryCylinder d, Y) ↦ g (lowerBoundary d x)) hG
    change G (cylinderInclusion d (lowerBoundary d x)) =
      f (cylinderProjection d (lowerBoundary d x)) at h
    simpa only [cylinderInclusion_lowerBoundary, cylinderProjection_lowerBoundary] using h
  · rintro ⟨F, hF⟩
    exact ⟨extend d F, extend_comp_cylinderInclusion hF⟩

open CategoryTheory SSet Simplicial
open RealizedBooleanCube (boundaryCylinderHomeo boundaryCylinderWithLowerFace
  boundaryCylinderWithLowerFaceHomeo boundaryCylinder_le_boundaryCylinderWithLowerFace
  boundaryCylinderWithLowerFaceHomeo_on_cylinder)

noncomputable section

private abbrev cylinderChart (d : ℕ) :
    |(RealizedBooleanCube.boundaryCylinder.{u} d : SSet)| ≃ₜ boundaryCylinder d :=
  boundaryCylinderHomeo d

private abbrev enlargedCylinderChart (d : ℕ) :
    |(boundaryCylinderWithLowerFace.{u} d : SSet)| ≃ₜ cylinderWithLowerFace d :=
  boundaryCylinderWithLowerFaceHomeo d

/-- The realized inclusion of the earlier-coordinate boundary cylinder into the enlarged union. -/
abbrev realizedCylinderInclusion (d : ℕ) :
    C(|(RealizedBooleanCube.boundaryCylinder.{u} d : SSet)|,
      |(boundaryCylinderWithLowerFace.{u} d : SSet)|) :=
  (toTop.map (Subcomplex.homOfLE (boundaryCylinder_le_boundaryCylinderWithLowerFace d))).hom

/-- The two realization charts identify the actual realized inclusion with the coordinate
inclusion. -/
theorem realizedCylinderInclusion_coordinates (d : ℕ)
    (y : |(RealizedBooleanCube.boundaryCylinder.{u} d : SSet)|) :
    (boundaryCylinderWithLowerFaceHomeo d (realizedCylinderInclusion d y) :
        cylinderWithLowerFace d) =
      cylinderInclusion d (boundaryCylinderHomeo d y) :=
  Subtype.ext (boundaryCylinderWithLowerFaceHomeo_on_cylinder d y)

/-- The boundary map on the realized cylinder, pulled back through the earlier coordinates. -/
def realizedBoundaryMap (d : ℕ) (f : C(Cube.boundary (Fin d), Y)) :
    C(|(RealizedBooleanCube.boundaryCylinder.{u} d : SSet)|, Y) :=
  (f.comp (cylinderProjection d)).comp (cylinderChart d)

/-- The map on the realized enlarged union obtained from a map on the earlier cube. -/
def realizedExtend (d : ℕ) (F : C(I^(Fin d), Y)) :
    C(|(boundaryCylinderWithLowerFace.{u} d : SSet)|, Y) :=
  (extend d F).comp (enlargedCylinderChart d)

/-- The realized extension reads the earlier coordinates of the point in the enlarged union. -/
theorem realizedExtend_apply {d : ℕ} (F : C(I^(Fin d), Y))
    (z : |(boundaryCylinderWithLowerFace.{u} d : SSet)|) :
    realizedExtend d F z = F (Fin.init (boundaryCylinderWithLowerFaceHomeo d z).val) :=
  extend_apply F _

/-- The realized map from the earlier cube restricts to the prescribed map along the
actual realized inclusion. -/
theorem realizedExtend_comp_realizedCylinderInclusion {d : ℕ}
    {f : C(Cube.boundary (Fin d), Y)} {F : C(I^(Fin d), Y)}
    (hF : F.comp (ContinuousMap.subtypeVal _) = f) :
    (realizedExtend.{u} d F).comp (realizedCylinderInclusion d) = realizedBoundaryMap d f := by
  apply ContinuousMap.ext
  intro y
  change extend d F (boundaryCylinderWithLowerFaceHomeo d (realizedCylinderInclusion d y)) =
    f (cylinderProjection d (boundaryCylinderHomeo d y))
  rw [realizedCylinderInclusion_coordinates]
  exact DFunLike.congr_fun (extend_comp_cylinderInclusion hF) (boundaryCylinderHomeo d y)

/-- The map on the realized boundary cylinder extends over the actual realized union
exactly when the boundary map extends over the earlier cube. -/
theorem exists_realized_extension_iff {d : ℕ} (f : C(Cube.boundary (Fin d), Y)) :
    (∃ G : C(|(boundaryCylinderWithLowerFace.{u} d : SSet)|, Y),
      G.comp (realizedCylinderInclusion d) = realizedBoundaryMap d f) ↔
    (∃ F : C(I^(Fin d), Y), F.comp (ContinuousMap.subtypeVal _) = f) := by
  constructor
  · rintro ⟨G, hG⟩
    apply (exists_extension_iff f).1
    let e := cylinderChart.{u} d
    let E := enlargedCylinderChart.{u} d
    refine ⟨G.comp E.symm, ?_⟩
    apply ContinuousMap.ext
    intro x
    change G (E.symm (cylinderInclusion d x)) = f (cylinderProjection d x)
    have hx : E (realizedCylinderInclusion d (e.symm x)) = cylinderInclusion d (e (e.symm x)) :=
      realizedCylinderInclusion_coordinates d (e.symm x)
    rw [e.apply_symm_apply] at hx
    rw [← hx, E.symm_apply_apply]
    have h := DFunLike.congr_fun hG (e.symm x)
    change G (realizedCylinderInclusion d (e.symm x)) = f (cylinderProjection d (e (e.symm x))) at h
    simpa only [e.apply_symm_apply] using h
  · rintro ⟨F, hF⟩
    exact ⟨realizedExtend d F, realizedExtend_comp_realizedCylinderInclusion hF⟩

end

end HigherToposTheory.LastHornCubeExtension
