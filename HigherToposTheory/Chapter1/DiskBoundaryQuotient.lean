module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Collapsing the boundary of a disk

For a positive-dimensional Euclidean disk, collapsing the whole boundary
gives the one-point compactification of the open ball. The open ball is
homeomorphic to Euclidean space, whose one-point compactification is the
sphere of the same dimension as the disk. The exact descent statement is
used for a single cell attachment in
[HTT Remark 5.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400).
-/

public section

open Metric Set Topology
open scoped OnePoint

namespace HigherToposTheory.DiskBoundaryQuotient

noncomputable section

section ClosedBall

variable {E : Type*} [NormedAddCommGroup E]

private abbrev interiorInclusion :
    ball (0 : E) 1 → closedBall (0 : E) 1 :=
  Set.inclusion ball_subset_closedBall

private def collapseToOnePoint (x : closedBall (0 : E) 1) : OnePoint (ball (0 : E) 1) := by
  classical
  exact if h : (x : E) ∈ ball (0 : E) 1 then (↑(⟨(x : E), h⟩ : ball (0 : E) 1)) else ∞

private theorem collapseToOnePoint_interior (x : ball (0 : E) 1) :
    collapseToOnePoint (interiorInclusion x) = ↑x := by
  rw [collapseToOnePoint, dite_eq_left x.property]

private theorem mem_sphere_of_not_mem_ball {x : closedBall (0 : E) 1}
    (h : (x : E) ∉ ball (0 : E) 1) : (x : E) ∈ sphere (0 : E) 1 :=
  mem_sphere.2 (le_antisymm (mem_closedBall.1 x.property) (le_of_not_gt (mt mem_ball.2 h)))

private theorem collapseToOnePoint_boundary (x : sphere (0 : E) 1) :
    collapseToOnePoint ⟨(x : E), sphere_subset_closedBall x.property⟩ = ∞ :=
  dite_eq_right (fun h ↦ ((mem_sphere.1 x.property).not_lt (mem_ball.1 h)))

private theorem collapseToOnePoint_preimage {U : Set (OnePoint (ball (0 : E) 1))}
    (hU : ∞ ∉ U) :
    collapseToOnePoint ⁻¹' U = interiorInclusion '' ((↑) ⁻¹' U : Set (ball (0 : E) 1)) := by
  ext x
  constructor
  · intro hx
    by_cases hb : (x : E) ∈ ball (0 : E) 1
    · refine ⟨⟨(x : E), hb⟩, ?_, rfl⟩
      simpa only [mem_preimage, collapseToOnePoint, dite_eq_left hb] using hx
    · exact (hU (by simpa only [mem_preimage, collapseToOnePoint, dite_eq_right hb] using hx)).elim
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, collapseToOnePoint_interior] using hy

private theorem continuous_collapseToOnePoint : Continuous (collapseToOnePoint (E := E)) := by
  have hi : IsOpenEmbedding (interiorInclusion (E := E)) :=
    IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)
  rw [continuous_def]
  intro U hU
  by_cases ht : ∞ ∈ U
  · have hK := (OnePoint.isOpen_iff_of_mem ht).1 hU |>.2
    rw [← isClosed_compl_iff, ← preimage_compl, collapseToOnePoint_preimage (notMem_compl_iff.2 ht)]
    exact (hK.image hi.continuous).isClosed
  · rw [collapseToOnePoint_preimage ht]
    exact hi.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem ht).1 hU)

private theorem collapseToOnePoint_surjective (x : sphere (0 : E) 1) :
    Function.Surjective (collapseToOnePoint (E := E)) :=
  OnePoint.rec ⟨⟨(x : E), sphere_subset_closedBall x.property⟩, collapseToOnePoint_boundary x⟩
    (fun y ↦ ⟨interiorInclusion y, collapseToOnePoint_interior y⟩)

private theorem collapseToOnePoint_eq_iff (x y : closedBall (0 : E) 1) :
    collapseToOnePoint x = collapseToOnePoint y ↔
      x = y ∨ ((x : E) ∈ sphere (0 : E) 1 ∧ (y : E) ∈ sphere (0 : E) 1) := by
  constructor
  · intro h
    by_cases hx : (x : E) ∈ ball (0 : E) 1 <;> by_cases hy : (y : E) ∈ ball (0 : E) 1
    · have hh : ((⟨(x : E), hx⟩ : ball (0 : E) 1) : OnePoint (ball (0 : E) 1)) =
          ↑(⟨(y : E), hy⟩ : ball (0 : E) 1) := by
        simpa only [collapseToOnePoint, dite_eq_left hx, dite_eq_left hy] using h
      have he : (⟨(x : E), hx⟩ : ball (0 : E) 1) = ⟨(y : E), hy⟩ :=
        OnePoint.coe_injective hh
      exact Or.inl (Subtype.ext (congrArg (fun p : ball (0 : E) 1 ↦ (p : E)) he))
    · exact (OnePoint.coe_ne_infty (⟨(x : E), hx⟩ : ball (0 : E) 1) (by
        simpa only [collapseToOnePoint, dite_eq_left hx, dite_eq_right hy] using h)).elim
    · exact (OnePoint.coe_ne_infty (⟨(y : E), hy⟩ : ball (0 : E) 1) (by
        simpa only [collapseToOnePoint, dite_eq_right hx, dite_eq_left hy] using h.symm)).elim
    · exact Or.inr ⟨mem_sphere_of_not_mem_ball hx, mem_sphere_of_not_mem_ball hy⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (collapseToOnePoint_boundary ⟨(x : E), hx⟩).trans
        (collapseToOnePoint_boundary ⟨(y : E), hy⟩).symm

end ClosedBall

/-- The closed Euclidean unit disk of dimension `d`. -/
abbrev Disk (d : ℕ) := ↥(closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- The unit sphere in the Euclidean space of dimension `d`. -/
abbrev Boundary (d : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- The actual inclusion of the unit sphere in the unit disk. -/
abbrev boundaryInclusion (d : ℕ) : Boundary d → Disk d := Set.inclusion sphere_subset_closedBall

private def compactificationSphere (n : ℕ) :
    OnePoint (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ Boundary (n + 2) :=
  (Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin (n + 1)))).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by simp))

/-- Collapse the boundary of the disk of dimension `n+1` to a point of
the unit sphere of the same dimension. -/
def collapse (n : ℕ) : C(Disk (n + 1), Boundary (n + 2)) :=
  ⟨compactificationSphere n ∘ collapseToOnePoint,
    (compactificationSphere n).continuous.comp continuous_collapseToOnePoint⟩

/-- The sphere has the topology induced by the disk quotient. -/
theorem isQuotientMap_collapse (n : ℕ) : IsQuotientMap (collapse n) := by
  let x : Boundary (n + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let : CompactSpace (Disk (n + 1)) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact IsQuotientMap.of_surjective_continuous
    ((compactificationSphere n).surjective.comp (collapseToOnePoint_surjective x))
    (collapse n).continuous

/-- The boundary is the only fiber that identifies distinct points of the disk. -/
theorem collapse_eq_iff (n : ℕ) (x y : Disk (n + 1)) :
    collapse n x = collapse n y ↔ x = y ∨
      ((x : EuclideanSpace ℝ (Fin (n + 1))) ∈ sphere 0 1 ∧
        (y : EuclideanSpace ℝ (Fin (n + 1))) ∈ sphere 0 1) :=
  (compactificationSphere n).injective.eq_iff.trans (collapseToOnePoint_eq_iff x y)

/-- A continuous map from the disk descends uniquely along the collapse exactly
when its restriction to the boundary is constant. -/
theorem existsUnique_factor_through_collapse (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(Disk (n + 1), Y)) :
    (∃! g : C(Boundary (n + 2), Y), g.comp (collapse n) = f) ↔
      ∀ x y : Boundary (n + 1), f (boundaryInclusion (n + 1) x) = f (boundaryInclusion (n + 1) y) := by
  constructor
  · rintro ⟨g, rfl, _⟩ x y
    exact congrArg g ((collapse_eq_iff n _ _).2 (Or.inr ⟨x.property, y.property⟩))
  · intro h
    let q := isQuotientMap_collapse n
    have hf : Function.FactorsThrough f (collapse n) := by
      intro x y hxy
      rcases (collapse_eq_iff n x y).1 hxy with hxy | ⟨hx, hy⟩
      · exact congrArg f hxy
      · exact h ⟨(x : EuclideanSpace ℝ (Fin (n + 1))), hx⟩
          ⟨(y : EuclideanSpace ℝ (Fin (n + 1))), hy⟩
    refine ⟨q.lift f hf, q.lift_comp f hf, fun g hg ↦ ?_⟩
    ext z
    obtain ⟨x, rfl⟩ := q.surjective z
    exact DFunLike.congr_fun (hg.trans (q.lift_comp f hf).symm) x

end

end HigherToposTheory.DiskBoundaryQuotient
