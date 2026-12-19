module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Disk attachments of classical CW skeleta

The successor skeleton is obtained by attaching the closed disks of the
current dimension along their boundaries. The identification of the
Euclidean disk with the closed ball for the maximum norm carries interiors
and boundaries to their classical counterparts.

This supplies the attachment step of the topological model of spaces in
[HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory Limits Metric Set Topology
open scoped ENat TopCat

universe u
set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

local notation "E" n => EuclideanSpace ℝ (Fin n)
local notation "F" n => (Fin n → ℝ)

private theorem exists_cwDiskChart (n : ℕ) :
    ∃ h : (E n) ≃ₜ (F n), h '' ball 0 1 = ball 0 1 ∧
      h '' closedBall 0 1 = closedBall 0 1 ∧ h '' sphere 0 1 = sphere 0 1 := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let K := e '' closedBall (0 : E n) 1
  have hConvex : Convex ℝ K := (convex_closedBall _ _).linear_image e.toLinearMap
  have hCompact : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have hInt : interior K = e '' ball 0 1 := by
    change interior (e.toHomeomorph '' _) = e.toHomeomorph '' _
    rw [← e.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero]
  have hFront : frontier K = e '' sphere 0 1 := by
    change frontier (e.toHomeomorph '' _) = e.toHomeomorph '' _
    rw [← e.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero]
  have hNonempty : (interior K).Nonempty := by
    rw [hInt]
    exact ⟨e 0, mem_image_of_mem _ (mem_ball_self zero_lt_one)⟩
  obtain ⟨h, hi, hc, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hConvex hNonempty hCompact.isBounded
  rw [hInt] at hi
  rw [hCompact.isClosed.closure_eq] at hc
  rw [hFront] at hf
  refine ⟨e.toHomeomorph.trans h, ?_, ?_, ?_⟩
  · change (h ∘ e) '' ball 0 1 = _
    rw [Set.image_comp]
    exact hi
  · change (h ∘ e) '' closedBall 0 1 = _
    rw [Set.image_comp]
    exact hc
  · change (h ∘ e) '' sphere 0 1 = _
    rw [Set.image_comp]
    exact hf

/-- The ambient chart comparing the Euclidean disk to the classical disk. -/
def classicalCWDiskChart (n : ℕ) : (E n) ≃ₜ (F n) :=
  (exists_cwDiskChart n).choose

theorem classicalCWDiskChart_image_ball (n : ℕ) :
    classicalCWDiskChart n '' ball 0 1 = ball 0 1 :=
  (exists_cwDiskChart n).choose_spec.1

theorem classicalCWDiskChart_image_closedBall (n : ℕ) :
    classicalCWDiskChart n '' closedBall 0 1 = closedBall 0 1 :=
  (exists_cwDiskChart n).choose_spec.2.1

theorem classicalCWDiskChart_image_sphere (n : ℕ) :
    classicalCWDiskChart n '' sphere 0 1 = sphere 0 1 :=
  (exists_cwDiskChart n).choose_spec.2.2

private theorem cwDiskChart_mem_ball (n : ℕ) (x : E n) :
    classicalCWDiskChart n x ∈ ball 0 1 ↔ x ∈ ball 0 1 := by
  rw [← classicalCWDiskChart_image_ball n, (classicalCWDiskChart n).injective.mem_set_image]

private theorem cwDiskChart_mem_closedBall (n : ℕ) (x : E n) :
    classicalCWDiskChart n x ∈ closedBall 0 1 ↔ x ∈ closedBall 0 1 := by
  rw [← classicalCWDiskChart_image_closedBall n, (classicalCWDiskChart n).injective.mem_set_image]

private theorem cwDiskChart_mem_sphere (n : ℕ) (x : E n) :
    classicalCWDiskChart n x ∈ sphere 0 1 ↔ x ∈ sphere 0 1 := by
  rw [← classicalCWDiskChart_image_sphere n, (classicalCWDiskChart n).injective.mem_set_image]

section CW

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

local notation "cells[" X "," n "]" => RelCWComplex.cell (Set.univ : Set X) n
local notation "sk[" X "," n "]" => (CWComplex.skeletonLT (Set.univ : Set X) ((n : ℕ) : ℕ∞) : Set X)
/-- A coproduct of copies of a space, indexed by the cells in dimension `n`. -/
abbrev classicalCWCellCoproduct (n : ℕ) (Y : TopCat.{u}) : TopCat.{u} :=
  TopCat.of (Σ _ : cells[X, n], Y)

local notation "disks[" X "," n "]" => classicalCWCellCoproduct X n (𝔻 n)
local notation "boundaries[" X "," n "]" => classicalCWCellCoproduct X n (∂𝔻 n)

private theorem sk_mono {m n : ℕ} (hmn : m ≤ n) : sk[X, m] ⊆ sk[X, n] :=
  CWComplex.skeletonLT_mono (ENat.natCast_le_natCast.2 hmn)

private theorem closedCell_subset_next (n : ℕ) (i : cells[X, n]) :
    CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
  simpa only [Nat.cast_add, Nat.cast_one] using CWComplex.closedCell_subset_skeletonLT n i

private def diskCoordinate (n : ℕ) (p : (𝔻 n : TopCat.{u})) : E n :=
  ((show ULift (closedBall (0 : E n) 1) from p).down).val

private def boundaryCoordinate (n : ℕ) (p : (∂𝔻 n : TopCat.{u})) : E n :=
  ((show ULift (sphere (0 : E n) 1) from p).down).val

private theorem diskCoordinate_mem (n : ℕ) (p : (𝔻 n : TopCat.{u})) :
    diskCoordinate n p ∈ closedBall 0 1 :=
  (show ULift (closedBall (0 : E n) 1) from p).down.property

private theorem boundaryCoordinate_mem (n : ℕ) (p : (∂𝔻 n : TopCat.{u})) :
    boundaryCoordinate n p ∈ sphere 0 1 :=
  (show ULift (sphere (0 : E n) 1) from p).down.property

private theorem diskCoordinate_injective (n : ℕ) :
    Function.Injective (diskCoordinate.{u} n) :=
  Subtype.val_injective.comp ULift.down_injective

private def characteristicOnDisk (n : ℕ) (i : cells[X, n]) (p : (𝔻 n : TopCat.{u})) : X :=
  RelCWComplex.map n i (classicalCWDiskChart n (diskCoordinate n p))

omit [T2Space X] in
private theorem continuous_characteristicOnDisk (n : ℕ) (i : cells[X, n]) :
    Continuous (characteristicOnDisk X n i) := by
  apply (RelCWComplex.continuousOn n i).comp_continuous
  · exact (classicalCWDiskChart n).continuous.comp (continuous_subtype_val.comp continuous_uliftDown)
  · intro p
    exact (cwDiskChart_mem_closedBall n _).2 (diskCoordinate_mem n p)

omit [T2Space X] in
private theorem range_characteristicOnDisk (n : ℕ) (i : cells[X, n]) :
    range (characteristicOnDisk X n i) = CWComplex.closedCell n i := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (cwDiskChart_mem_closedBall n _).2 (diskCoordinate_mem n p), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    let x := (classicalCWDiskChart n).symm q
    have hx : x ∈ closedBall 0 1 := (cwDiskChart_mem_closedBall n x).1 (by simpa [x] using hq)
    exact ⟨ULift.up ⟨x, hx⟩, congrArg (RelCWComplex.map n i) ((classicalCWDiskChart n).apply_symm_apply q)⟩

/-- Attach each disk by its classical characteristic map. -/
def classicalCWDisksToSkeleton (n : ℕ) : disks[X, n] ⟶ TopCat.of (sk[X, n + 1]) :=
  TopCat.ofHom ⟨fun p ↦ ⟨characteristicOnDisk X n p.1 p.2, closedCell_subset_next X n p.1
    (⟨_, (cwDiskChart_mem_closedBall n _).2 (diskCoordinate_mem n p.2), rfl⟩)⟩,
    (continuous_sigma (fun i ↦ continuous_characteristicOnDisk X n i)).subtype_mk _⟩

/-- The coproduct of the boundary inclusions, with summands indexed by the actual cells. -/
def classicalCWBoundaryInclusion (n : ℕ) : boundaries[X, n] ⟶ disks[X, n] :=
  TopCat.ofHom ⟨fun p ↦ ⟨p.1, TopCat.diskBoundaryInclusion n p.2⟩,
    continuous_sigma (fun _ ↦ continuous_sigmaMk.comp (TopCat.diskBoundaryInclusion n).hom.continuous)⟩

/-- The boundary of each characteristic disk maps to the preceding skeleton. -/
def classicalCWAttachBoundary (n : ℕ) : boundaries[X, n] ⟶ TopCat.of (sk[X, n]) :=
  TopCat.ofHom ⟨fun p ↦ ⟨characteristicOnDisk X n p.1 (TopCat.diskBoundaryInclusion n p.2),
    CWComplex.cellFrontier_subset_skeletonLT n p.1
      ⟨_, (cwDiskChart_mem_sphere n _).2 (boundaryCoordinate_mem n p.2), rfl⟩⟩,
    (continuous_sigma (fun i ↦ (continuous_characteristicOnDisk X n i).comp
      (TopCat.diskBoundaryInclusion n).hom.continuous)).subtype_mk _⟩

/-- The inclusion of a skeleton into its successor. -/
def classicalCWNextSkeletonInclusion (n : ℕ) : TopCat.of (sk[X, n]) ⟶ TopCat.of (sk[X, n + 1]) :=
  TopCat.ofHom ⟨Set.inclusion (sk_mono X (Nat.le_succ n)), continuous_subtype_val.subtype_mk _⟩

private theorem disk_lands_in_old_iff (n : ℕ) (i : cells[X, n]) (p : (𝔻 n : TopCat.{u})) :
    characteristicOnDisk X n i p ∈ sk[X, n] ↔ diskCoordinate n p ∈ sphere 0 1 := by
  constructor
  · intro h
    apply le_antisymm (mem_closedBall.1 (diskCoordinate_mem n p))
    apply le_of_not_gt
    intro hp
    have hOpen : characteristicOnDisk X n i p ∈ CWComplex.openCell n i :=
      ⟨_, (cwDiskChart_mem_ball n _).2 (mem_ball.2 hp), rfl⟩
    exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
      (C := (Set.univ : Set X)) (j := i) le_rfl) h hOpen
  · intro hp
    exact CWComplex.cellFrontier_subset_skeletonLT n i
      ⟨_, (cwDiskChart_mem_sphere n _).2 hp, rfl⟩

private theorem disk_point_outside_is_interior (n : ℕ) (i : cells[X, n]) (p : (𝔻 n : TopCat.{u}))
    (hp : characteristicOnDisk X n i p ∉ sk[X, n]) :
    classicalCWDiskChart n (diskCoordinate n p) ∈ ball 0 1 := by
  apply (cwDiskChart_mem_ball n _).2
  exact (mem_closedBall.1 (diskCoordinate_mem n p)).lt_of_ne
    (fun eq ↦ hp ((disk_lands_in_old_iff X n i p).2 eq))

private theorem disk_points_equal_outside (n : ℕ) (p q : disks[X, n])
    (hp : (classicalCWDisksToSkeleton X n p).val ∉ sk[X, n])
    (h : classicalCWDisksToSkeleton X n p = classicalCWDisksToSkeleton X n q) : p = q := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  have hval : characteristicOnDisk X n i a = characteristicOnDisk X n j b := congrArg Subtype.val h
  have ha := disk_point_outside_is_interior X n i a hp
  have hb := disk_point_outside_is_interior X n j b (hval ▸ hp)
  have hi : i = j := by
    by_contra hij
    exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
      (by intro e; exact hij (heq_iff_eq.1 (Sigma.mk.inj_iff.1 e).2)))
      (⟨_, ha, rfl⟩ : characteristicOnDisk X n i a ∈ CWComplex.openCell n i)
      (hval.symm ▸ ⟨_, hb, rfl⟩ : characteristicOnDisk X n i a ∈ CWComplex.openCell n j)
  subst j
  congr 1
  apply diskCoordinate_injective n
  apply (classicalCWDiskChart n).injective
  exact (RelCWComplex.map n i).injOn
    (RelCWComplex.source_eq n i ▸ ha) (RelCWComplex.source_eq n i ▸ hb) hval

private theorem cover_next (n : ℕ) (x : sk[X, n + 1]) :
    x.val ∈ sk[X, n] ∨ ∃ p : disks[X, n], classicalCWDisksToSkeleton X n p = x := by
  have hUnion : sk[X, n] ∪ ⋃ (i : cells[X, n]), CWComplex.closedCell n i = sk[X, n + 1] := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := (Set.univ : Set X)) n)
  let y : X := x.val
  have hx : y ∈ sk[X, n + 1] := x.property
  rw [← hUnion] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [← range_characteristicOnDisk X n i] at hi
    obtain ⟨p, hp⟩ := hi
    exact Or.inr ⟨⟨i, p⟩, Subtype.ext hp⟩

/-- The square formed by the characteristic disks, their boundaries and the
inclusion of the preceding skeleton. -/
theorem classicalCWAttachment_comm (n : ℕ) :
    classicalCWBoundaryInclusion X n ≫ classicalCWDisksToSkeleton X n =
      classicalCWAttachBoundary X n ≫ classicalCWNextSkeletonInclusion X n := by
  apply ConcreteCategory.hom_ext
  rintro ⟨i, x⟩
  rfl

-- Higher-dimensional open cells miss this skeleton. The induction on
-- frontiers in the classical closed-set criterion handles their closed cells.
private theorem isClosed_next_of_restrictions (n : ℕ) (A : Set (sk[X, n + 1]))
    (hOld : IsClosed ((classicalCWNextSkeletonInclusion X n) ⁻¹' A))
    (hDisks : IsClosed ((classicalCWDisksToSkeleton X n) ⁻¹' A)) : IsClosed A := by
  let B := Subtype.val '' A
  have hBsubset : B ⊆ sk[X, n + 1] := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hPrev : IsClosed (B ∩ sk[X, n]) := by
    have hsk : IsClosed (sk[X, n]) := (CWComplex.skeletonLT _ _).closed
    have hEq : ((Subtype.val : sk[X, n] → X) ⁻¹' B) =
        (classicalCWNextSkeletonInclusion X n) ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨y, hy, e⟩
        have he : y = classicalCWNextSkeletonInclusion X n x := Subtype.ext e
        change _ ∈ A
        exact he ▸ hy
      · intro hx
        exact ⟨_, hx, rfl⟩
    have h := hsk.isClosedEmbedding_subtypeVal.isClosedMap _ (hEq.symm ▸ hOld)
    rw [Set.image_preimage_eq_inter_range, Subtype.range_val_subtype] at h
    exact h
  have hCell (i : cells[X, n]) : IsClosed (B ∩ CWComplex.closedCell n i) := by
    let c := characteristicOnDisk X n i
    have hc : Continuous c := continuous_characteristicOnDisk X n i
    have hEq : c ⁻¹' B = (Sigma.mk i) ⁻¹' ((classicalCWDisksToSkeleton X n) ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨y, hy, e⟩
        have he : y = classicalCWDisksToSkeleton X n ⟨i, x⟩ := Subtype.ext e
        change _ ∈ A
        exact he ▸ hy
      · intro hx
        exact ⟨_, hx, rfl⟩
    have h := hc.isClosedMap _ (hEq.symm ▸ hDisks.preimage continuous_sigmaMk)
    rw [Set.image_preimage_eq_inter_range] at h
    exact (range_characteristicOnDisk X n i) ▸ h
  have hB : IsClosed B := by
    apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := (Set.univ : Set X))
      (subset_univ B)
    intro m _ i
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · right
      have hs := (closedCell_subset_next X m i).trans (sk_mono X (Nat.succ_le_of_lt hlt))
      simpa only [Set.inter_assoc, Set.inter_eq_right.2 hs] using
        hPrev.inter (CWComplex.isClosed_closedCell (i := i))
    · exact Or.inr (hCell i)
    · exact Or.inl ((CWComplex.disjoint_skeletonLT_openCell
        (C := (Set.univ : Set X)) (j := i) (ENat.natCast_le_natCast.2 (Nat.succ_le_of_lt hgt))).mono_left hBsubset)
  have hNew : IsClosed (sk[X, n + 1]) := (CWComplex.skeletonLT _ _).closed
  exact hNew.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.2 hB

-- Choose a disk representative only for points outside the preceding skeleton.
-- Such points lie in a unique open cell and have a unique disk representative.
private def cwAttachmentDescFun (n : ℕ)
    (c : PushoutCocone (classicalCWBoundaryInclusion X n) (classicalCWAttachBoundary X n))
    (x : sk[X, n + 1]) : c.pt := by
  classical
  exact if h : x.val ∈ sk[X, n] then c.inr ⟨x.val, h⟩
    else c.inl ((cover_next X n x).resolve_left h).choose

private theorem cwAttachmentDescFun_on_old (n : ℕ)
    (c : PushoutCocone (classicalCWBoundaryInclusion X n) (classicalCWAttachBoundary X n))
    (x : sk[X, n]) :
    cwAttachmentDescFun X n c (classicalCWNextSkeletonInclusion X n x) = c.inr x := by
  classical
  unfold cwAttachmentDescFun
  have hx : (classicalCWNextSkeletonInclusion X n x).val ∈ sk[X, n] := x.property
  rw [dite_eq_left hx]
  rfl

private theorem cwAttachmentDescFun_on_disks (n : ℕ)
    (c : PushoutCocone (classicalCWBoundaryInclusion X n) (classicalCWAttachBoundary X n))
    (p : disks[X, n]) :
    cwAttachmentDescFun X n c (classicalCWDisksToSkeleton X n p) = c.inl p := by
  classical
  unfold cwAttachmentDescFun
  split
  next h =>
    obtain ⟨i, a⟩ := p
    have hp := (disk_lands_in_old_iff X n i a).1 h
    let b : boundaries[X, n] := ⟨i, ULift.up ⟨diskCoordinate n a, hp⟩⟩
    have hba : classicalCWBoundaryInclusion X n b = ⟨i, a⟩ := by rfl
    have hb : classicalCWAttachBoundary X n b = ⟨(classicalCWDisksToSkeleton X n ⟨i, a⟩).val, h⟩ :=
      Subtype.ext rfl
    rw [← hb, ← hba]
    exact (ConcreteCategory.congr_hom c.condition b).symm
  next h =>
    let q := (cover_next X n (classicalCWDisksToSkeleton X n p)).resolve_left h
    exact congrArg (fun x ↦ c.inl x) (disk_points_equal_outside X n p q.choose h q.choose_spec.symm).symm

private def cwAttachmentDesc (n : ℕ)
    (c : PushoutCocone (classicalCWBoundaryInclusion X n) (classicalCWAttachBoundary X n)) :
    TopCat.of (sk[X, n + 1]) ⟶ c.pt :=
  TopCat.ofHom ⟨cwAttachmentDescFun X n c, by
    apply continuous_iff_isClosed.2
    intro A hA
    apply isClosed_next_of_restrictions X n
    · have e : cwAttachmentDescFun X n c ∘ classicalCWNextSkeletonInclusion X n = c.inr :=
        funext (cwAttachmentDescFun_on_old X n c)
      rw [← Set.preimage_comp, e]
      exact hA.preimage c.inr.hom.continuous
    · have e : cwAttachmentDescFun X n c ∘ classicalCWDisksToSkeleton X n = c.inl :=
        funext (cwAttachmentDescFun_on_disks X n c)
      rw [← Set.preimage_comp, e]
      exact hA.preimage c.inl.hom.continuous⟩

/-- The successor skeleton is the pushout attaching all disks of the current
dimension along their boundaries. -/
theorem classicalCWAttachment_isPushout (n : ℕ) :
    IsPushout (classicalCWBoundaryInclusion X n) (classicalCWAttachBoundary X n)
      (classicalCWDisksToSkeleton X n) (classicalCWNextSkeletonInclusion X n) := by
  apply IsPushout.of_isColimit' ⟨classicalCWAttachment_comm X n⟩
  refine PushoutCocone.isColimitAux' _ (fun c ↦ ⟨cwAttachmentDesc X n c, ?_, ?_, ?_⟩)
  · apply ConcreteCategory.hom_ext
    exact cwAttachmentDescFun_on_disks X n c
  · apply ConcreteCategory.hom_ext
    exact cwAttachmentDescFun_on_old X n c
  · intro m hm₁ hm₂
    apply ConcreteCategory.hom_ext
    intro x
    obtain hx | ⟨p, rfl⟩ := cover_next X n x
    · let y : sk[X, n] := ⟨x.val, hx⟩
      exact (ConcreteCategory.congr_hom hm₂ y).trans (cwAttachmentDescFun_on_old X n c y).symm
    · exact (ConcreteCategory.congr_hom hm₁ p).trans (cwAttachmentDescFun_on_disks X n c p).symm

/-- The pushout supplies Mathlib's disk attachment data with precisely the
classical cells as its coproduct index. -/
@[expose]
def classicalCWAttachCells (n : ℕ) :
    HomotopicalAlgebra.AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n)
      (classicalCWNextSkeletonInclusion X n) where
  ι := cells[X, n]
  π := fun _ ↦ ()
  cofan₁ := TopCat.sigmaCofan (fun _ : cells[X, n] ↦ (∂𝔻 n : TopCat.{u}))
  cofan₂ := TopCat.sigmaCofan (fun _ : cells[X, n] ↦ (𝔻 n : TopCat.{u}))
  isColimit₁ := TopCat.sigmaCofanIsColimit _
  isColimit₂ := TopCat.sigmaCofanIsColimit _
  m := classicalCWBoundaryInclusion X n
  hm _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  g₁ := classicalCWAttachBoundary X n
  g₂ := classicalCWDisksToSkeleton X n
  isPushout := (classicalCWAttachment_isPushout X n).flip

/-- On each cell the attachment uses its characteristic map in the chosen disk coordinates. -/
theorem classicalCWAttachCells_cell_apply (n : ℕ) (i : cells[X, n]) (x : (𝔻 n : TopCat.{u})) :
    ((classicalCWAttachCells X n).cell i x).val =
      RelCWComplex.map n i (classicalCWDiskChart n
        (show ULift (closedBall (0 : E n) 1) from x).down.val) := by
  change characteristicOnDisk X n i x = _
  rfl

end CW

end
end HigherToposTheory
