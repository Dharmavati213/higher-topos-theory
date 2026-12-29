module

public import HigherToposTheory.Chapter1.TopologicalMorphismEquivalences
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.CategoryTheory.Equivalence
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.TopologicalMorphismEquivalences
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Ordinary categories with discrete topological enrichment

This is the topological category used in the first assertion of
[HTT Remark 5.3.1.2, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)
(April 9, 2017). It has the original objects and arrows, gives each hom set
the discrete topology, and uses the original composition as a map out of
the compactly generated product. Taking path components recovers the
original category. In positive dimensions, the Euclidean unit sphere is
connected, so each continuous sphere map into a discrete hom space is
constant and the identity already supplies the required postcomposition.
-/

public section

open CategoryTheory
open scoped MonoidalCategory

universe u v

namespace HigherToposTheory.TopologicalCategory

noncomputable section

/-- A type with the discrete topology, regarded as a compactly generated weakly Hausdorff space. -/
abbrev discreteSpace (X : Type u) : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (TopCat.discrete.obj X), isWeakHausdorff_of_t2 (TopCat.discrete.obj X)⟩

variable (C : Type v) [Category.{u} C]

/-- Give an ordinary category its original objects and arrow sets, with discrete
mapping spaces and the original identities and composition. -/
@[expose] def discreteTopologicalCategory : TopologicalCategory.{u, v} where
  Obj := C
  enrichment :=
    { Hom := fun x y ↦ discreteSpace (x ⟶ y)
      id := fun x ↦ cgHom (ContinuousMap.const _ (𝟙 x))
      comp := fun x y z ↦ by
        refine cgHom ⟨fun p : (x ⟶ y) × (y ⟶ z) ↦ p.1 ≫ p.2, ?_⟩
        exact continuous_le_dom (compactGeneration_refines _)
          (continuous_of_discreteTopology : Continuous
            (fun p : TopCat.discrete.obj (x ⟶ y) × TopCat.discrete.obj (y ⟶ z) ↦
              (show TopCat.discrete.obj (x ⟶ z) from p.1 ≫ p.2)))
      id_comp := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact Category.id_comp f
      comp_id := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact Category.comp_id f
      assoc := by
        intro _ _ _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact Category.assoc f.1 f.2.1 f.2.2 }

instance discreteTopology_homSpace (x y : C) :
    DiscreteTopology (homSpace (C := discreteTopologicalCategory C) x y) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (x ⟶ y)))

@[simp]
theorem discrete_identityPoint (x : C) :
    identityPoint (C := discreteTopologicalCategory C) x = 𝟙 x := by rfl

@[simp]
theorem discrete_composePoints {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    composePoints (C := discreteTopologicalCategory C) (x := x) (y := y) (z := z) f g = f ≫ g := by rfl

private theorem eq_of_discrete_path {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    {x y : X} (p : Path x y) : x = y := by
  have hPath := (isPreconnected_range p.continuous).subsingleton
    (Set.mem_range_self 0) (Set.mem_range_self 1)
  exact p.source.symm.trans (hPath.trans p.target)

/-- An original arrow corresponds to its path-component class in the discrete enrichment. -/
@[expose] def discreteClassEquiv (x y : C) :
    (x ⟶ y) ≃ (toHo (C := discreteTopologicalCategory C) x ⟶ toHo y) :=
  Equiv.ofBijective (classOf (C := discreteTopologicalCategory C) (x := x) (y := y)) ⟨by
    intro f g h
    obtain ⟨p⟩ := (classOf_eq_iff (C := discreteTopologicalCategory C) (x := x) (y := y) f g).1 h
    exact eq_of_discrete_path (X := TopCat.discrete.obj (x ⟶ y)) p,
    ZerothHomotopy.mk_surjective (X := TopCat.discrete.obj (x ⟶ y))⟩

/-- Send each arrow to its path-component class and keep its source and target objects. -/
@[expose] def discreteHomotopyFunctor : C ⥤ HomotopyCategory (discreteTopologicalCategory C) where
  obj x := x
  map {x y} f := classOf (C := discreteTopologicalCategory C) (x := x) (y := y) f
  map_id x := by
    rw [← classOf_identityPoint (C := discreteTopologicalCategory C) x, discrete_identityPoint]
  map_comp {x y z} f g := by
    rw [← classOf_composePoints (C := discreteTopologicalCategory C) (x := x) (y := y) (z := z) f g,
      discrete_composePoints]

/-- Recover the original morphism from its component in the discrete enrichment. -/
@[expose] def discreteHomotopyInverse : HomotopyCategory (discreteTopologicalCategory C) ⥤ C where
  obj x := x
  map {x y} f := (discreteClassEquiv C x y).symm f
  map_id x := by
    apply (discreteClassEquiv C x x).injective
    rw [Equiv.apply_symm_apply]
    exact ((discreteHomotopyFunctor C).map_id x).symm
  map_comp {x y z} f g := by
    apply (discreteClassEquiv C x z).injective
    rw [Equiv.apply_symm_apply]
    refine (congrArg₂ (· ≫ ·) ((discreteClassEquiv C x y).apply_symm_apply f).symm
      ((discreteClassEquiv C y z).apply_symm_apply g).symm).trans ?_
    exact ((discreteHomotopyFunctor C).map_comp
      ((discreteClassEquiv C x y).symm f) ((discreteClassEquiv C y z).symm g)).symm

/-- Taking the actual path-component category of the discrete enrichment
recovers the original category. Both functors keep the original objects. -/
@[expose] def discreteHomotopyCategoryEquivalence : C ≌ HomotopyCategory (discreteTopologicalCategory C) where
  functor := discreteHomotopyFunctor C
  inverse := discreteHomotopyInverse C
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro x y f
    change f ≫ 𝟙 y = 𝟙 x ≫ (discreteClassEquiv C x y).symm ((discreteClassEquiv C x y) f)
    rw [Equiv.symm_apply_apply, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro x y f
    change (discreteClassEquiv C x y) ((discreteClassEquiv C x y).symm f) ≫ 𝟙 y = 𝟙 x ≫ f
    rw [Equiv.apply_symm_apply, Category.comp_id, Category.id_comp])
  functor_unitIso_comp x := by
    change (discreteHomotopyFunctor C).map (𝟙 x) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

@[simp]
theorem discreteHomotopyCategoryEquivalence_functor_map {x y : C} (f : x ⟶ y) :
    (discreteHomotopyCategoryEquivalence C).functor.map f =
      classOf (C := discreteTopologicalCategory C) (x := x) (y := y) f := by rfl

@[simp]
theorem discreteHomotopyCategoryEquivalence_inverse_map_classOf {x y : C} (f : x ⟶ y) :
    (discreteHomotopyCategoryEquivalence C).inverse.map
      (classOf (C := discreteTopologicalCategory C) (x := x) (y := y) f) = f :=
  (discreteClassEquiv C x y).symm_apply_apply f

end

end HigherToposTheory.TopologicalCategory

namespace HigherToposTheory

/-- The Euclidean unit sphere of dimension `n + 1`. -/
noncomputable abbrev PositiveUnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1

/-- Every continuous map from a positive-dimensional Euclidean unit sphere
into a discrete space is equal to a constant map. -/
theorem positiveUnitSphere_map_eq_const {Y : Type u} [TopologicalSpace Y] [DiscreteTopology Y]
    (n : ℕ) (f : C(PositiveUnitSphere n, Y)) :
    ∃ y : Y, f = ContinuousMap.const _ y := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n + 2 by omega)
  have hConn : ConnectedSpace (PositiveUnitSphere n) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hr _ zero_le_one)
  let := hConn
  obtain ⟨p⟩ := hConn.toNonempty
  refine ⟨f p, ?_⟩
  ext q
  exact (isPreconnected_range f.continuous).subsingleton
    (Set.mem_range_self q) (Set.mem_range_self p)

/-- Every continuous map from a positive-dimensional Euclidean unit sphere
into a discrete space is freely nullhomotopic. -/
theorem positiveUnitSphere_nullhomotopic {Y : Type u} [TopologicalSpace Y] [DiscreteTopology Y]
    (n : ℕ) (f : C(PositiveUnitSphere n, Y)) : f.Nullhomotopic := by
  obtain ⟨y, rfl⟩ := positiveUnitSphere_map_eq_const n f
  exact ContinuousMap.nullhomotopic_of_constant y

namespace TopologicalCategory

variable {C : TopologicalCategory.{u, v}} (x y : C)

@[simp]
theorem postcomposeHom_identityPoint :
    postcomposeHom (identityPoint y) x = ContinuousMap.id (homSpace x y) := by
  ext f
  rw [postcomposeHom_apply, composePoints_id, ContinuousMap.id_apply]

/-- Postcomposing a positive-dimensional sphere map into a discrete hom space
by the identity already makes it freely nullhomotopic. -/
theorem positiveUnitSphere_postcompose_identityPoint_nullhomotopic
    [DiscreteTopology (homSpace x y)] (n : ℕ) (f : C(PositiveUnitSphere n, homSpace x y)) :
    ((postcomposeHom (identityPoint y) x).comp f).Nullhomotopic := by
  rw [postcomposeHom_identityPoint, ContinuousMap.id_comp]
  exact positiveUnitSphere_nullhomotopic n f

end TopologicalCategory

end HigherToposTheory
