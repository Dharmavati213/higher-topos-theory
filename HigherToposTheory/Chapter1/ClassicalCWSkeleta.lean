module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# The classical CW skeleton filtration

For a Hausdorff classical CW complex, the topology is determined by its
closed cells. Each closed cell lies in a finite-dimensional skeleton, so
the inclusions of the skeleton subspaces exhibit the space as their colimit.

This is the colimit step in the comparison with the categorical CW model
used for [HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory Limits Set Topology
open scoped ENat

universe u

set_option autoImplicit false

namespace HigherToposTheory

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

/-- The `n`th stage consists of the cells of dimension strictly below `n`,
with the subspace topology. -/
abbrev classicalCWSkeleton (n : ℕ) : Set X :=
  CWComplex.skeletonLT (Set.univ : Set X) n

/-- Increasing the stage includes every cell of the earlier skeleton. -/
theorem classicalCWSkeleton_mono {n m : ℕ} (h : n ≤ m) :
    classicalCWSkeleton X n ⊆ classicalCWSkeleton X m :=
  CWComplex.skeletonLT_mono (by exact_mod_cast h)

/-- The diagram of classical skeleta uses the actual inclusion maps. -/
@[expose]
def classicalCWSkeletonDiagram : ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (classicalCWSkeleton X n)
  map f := TopCat.ofHom ⟨Set.inclusion (classicalCWSkeleton_mono X (leOfHom f)),
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The inclusions of the skeleta into the original CW space. -/
@[expose]
def classicalCWSkeletonCocone : Cocone (classicalCWSkeletonDiagram X) where
  pt := TopCat.of X
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := by intros; ext; rfl }

/-- A subset of a classical CW space is closed if its pullback to each
skeleton subspace is closed. -/
theorem classicalCW_isClosed_iff_skeleton (A : Set X) :
    IsClosed A ↔ ∀ n : ℕ, IsClosed
      ((Subtype.val : classicalCWSkeleton X n → X) ⁻¹' A) := by
  refine ⟨fun h n ↦ h.preimage continuous_subtype_val, fun h ↦ ?_⟩
  apply (CWComplex.closed Set.univ A (subset_univ A)).2
  intro n j
  have hsubset : CWComplex.closedCell n j ⊆ classicalCWSkeleton X (n + 1) := by
    change CWComplex.closedCell n j ⊆
      (CWComplex.skeletonLT (Set.univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)
    simpa only [Nat.cast_add, Nat.cast_one] using CWComplex.closedCell_subset_skeletonLT n j
  have hstage : IsClosed (classicalCWSkeleton X (n + 1)) := (CWComplex.skeletonLT _ _).closed
  have hclosed := hstage.isClosedEmbedding_subtypeVal.isClosedMap _ (h (n + 1))
  rw [Set.image_preimage_eq_inter_range, Subtype.range_val_subtype] at hclosed
  change IsClosed (A ∩ classicalCWSkeleton X (n + 1)) at hclosed
  simpa only [Set.inter_assoc, Set.inter_eq_right.2 hsubset] using
    hclosed.inter (CWComplex.isClosed_closedCell (i := j))

private theorem exists_mem_skeleton (x : X) : ∃ n : ℕ, x ∈ classicalCWSkeleton X n := by
  apply Set.mem_iUnion.1
  rw [CWComplex.iUnion_skeletonLT_eq_complex]
  exact Set.mem_univ x

noncomputable section

private def skeletonDescFun (c : Cocone (classicalCWSkeletonDiagram X)) (x : X) : c.pt :=
  c.ι.app (exists_mem_skeleton X x).choose ⟨x, (exists_mem_skeleton X x).choose_spec⟩

private theorem skeletonDescFun_apply (c : Cocone (classicalCWSkeletonDiagram X)) (n : ℕ)
    (x : classicalCWSkeleton X n) :
    skeletonDescFun X c x.val = c.ι.app n x := by
  let m := (exists_mem_skeleton X x.val).choose
  let k := max m n
  let y : classicalCWSkeleton X m := ⟨x.val, (exists_mem_skeleton X x.val).choose_spec⟩
  let z : classicalCWSkeleton X k := ⟨x.val, classicalCWSkeleton_mono X (le_max_right m n) x.property⟩
  have hm : c.ι.app k z = c.ι.app m y :=
    ConcreteCategory.congr_hom (c.w (homOfLE (le_max_left m n))) y
  have hn : c.ι.app k z = c.ι.app n x :=
    ConcreteCategory.congr_hom (c.w (homOfLE (le_max_right m n))) x
  exact hm.symm.trans hn

private theorem continuous_skeletonDescFun (c : Cocone (classicalCWSkeletonDiagram X)) :
    Continuous (skeletonDescFun X c) := by
  apply continuous_iff_isClosed.2
  intro Z hZ
  apply (classicalCW_isClosed_iff_skeleton X _).2
  intro n
  have hEq : (Subtype.val : classicalCWSkeleton X n → X) ⁻¹' (skeletonDescFun X c ⁻¹' Z) =
      (c.ι.app n) ⁻¹' Z := by
    ext x
    exact Iff.of_eq (congrArg (fun y ↦ y ∈ Z) (skeletonDescFun_apply X c n x))
  rw [hEq]
  exact hZ.preimage (c.ι.app n).hom.continuous

/-- The actual CW skeleton inclusions form a colimit cocone in topological spaces. -/
def classicalCWSkeletonIsColimit : IsColimit (classicalCWSkeletonCocone X) where
  desc c := TopCat.ofHom ⟨skeletonDescFun X c, continuous_skeletonDescFun X c⟩
  fac c n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact skeletonDescFun_apply X c n x
  uniq c f h := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨n, hx⟩ := exists_mem_skeleton X x
    exact (ConcreteCategory.congr_hom (h n) ⟨x, hx⟩).trans
      (skeletonDescFun_apply X c n ⟨x, hx⟩).symm

end
end HigherToposTheory
