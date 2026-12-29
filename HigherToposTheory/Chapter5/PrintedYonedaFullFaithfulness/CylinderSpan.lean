module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedCylinderMapping
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter2.PathSpaceTruncation
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev WE := simplicialGeometricWeakEquivalences.{u}

private instance : WE.{u}.HasTwoOutOfThreeProperty := by
  change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem geometric_rightCylinder {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    WE (rightMappingSpaceCylinderInclusion x y) :=
  rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence x y

/-- Passing to the concrete cylinder mapping fibre preserves and reflects
the weak equivalence on the Book's original right mapping spaces. -/
theorem geometric_cylinderMappingFiberMap_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    WE (cylinderMappingFiberMap f x y) ↔ WE (rightMappingSpaceMap f x y) := by
  let a := rightMappingSpaceCylinderInclusion x y
  let b := rightMappingSpaceCylinderInclusion (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  rw [← MorphismProperty.precomp_iff WE (W' := WE) _ _ (geometric_rightCylinder x y), rightCylinder_naturality,
    MorphismProperty.postcomp_iff WE (W' := WE) _ _ (geometric_rightCylinder _ _)]

set_option backward.isDefEq.respectTransparency false in
theorem coherentHomToRightMapping_geometric {C : SmallSimplicialCategory.{u}} (x y : C)
    (h : (x ⟶[SSet.{u}] y).KanComplex) :
    WE (coherentHomToRightMapping x y) := by
  let M := x ⟶[SSet.{u}] y
  let : M.KanComplex := h
  let e := coherentNerveRightMappingIsoOfObjects x y
  let q := (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app M
  have hq := isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
    isIso_map_coherentRightMappingProjection M
  change WE (q ≫ e.inv)
  exact WE.comp_mem _ _ ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hq)
    (MorphismProperty.of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
/-- A single family over a span of cylinder restrictions suffices to prove
weak equivalence for the specified map on original right mapping spaces. -/
theorem geometric_rightMappingSpaceMap_of_cylinder_span
    {X Y Z D K : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] [D.Quasicategory]
    (t : X ⟶ Y) (i : Z ⟶ Y) (j : Z ⟶ D)
    (x y : X _⦋0⦌) (c d : Z _⦋0⦌)
    (h₀ : t.app (op ⦋0⦌) x = i.app (op ⦋0⦌) c)
    (h₁ : t.app (op ⦋0⦌) y = i.app (op ⦋0⦌) d)
    (m : K ⟶ rightMappingSpace x y)
    (n : K ⟶ cylinderMappingFiber c d)
    (hm : WE m) (hi : WE (rightMappingSpaceMap i c d))
    (hj : WE (rightMappingSpaceMap j c d))
    (hn : WE (n ≫ cylinderMappingFiberMap j c d))
    (heq : m ≫ rightMappingSpaceMap t x y ≫
      rightMappingSpaceCylinderInclusion (t.app (op ⦋0⦌) x) (t.app (op ⦋0⦌) y) ≫
      eqToHom (by rw [h₀, h₁]) = n ≫ cylinderMappingFiberMap i c d) :
    WE (rightMappingSpaceMap t x y) := by
  have hN : WE n := (MorphismProperty.postcomp_iff WE (W' := WE) _ _ ((geometric_cylinderMappingFiberMap_iff j c d).2 hj)).1 hn
  have hI : WE (n ≫ cylinderMappingFiberMap i c d) :=
    WE.comp_mem _ _ hN ((geometric_cylinderMappingFiberMap_iff i c d).2 hi)
  rw [← heq, MorphismProperty.precomp_iff WE (W' := WE) _ _ hm, ← Category.assoc,
    MorphismProperty.postcomp_iff WE (W' := WE) _ _ (MorphismProperty.of_isIso _ _),
    MorphismProperty.postcomp_iff WE (W' := WE) _ _ (geometric_rightCylinder _ _)] at hI
  exact hI


/-- A span of actual maps on the strict cylinder fibres detects the
weak equivalence of the named comparison. -/
theorem geometric_cylinderMappingFiberMap_of_span
    {X Y Z D K : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] [D.Quasicategory]
    (t : X ⟶ Y) (i : Z ⟶ Y) (j : Z ⟶ D)
    (x y : X _⦋0⦌) (c d : Z _⦋0⦌)
    (h₀ : t.app (op ⦋0⦌) x = i.app (op ⦋0⦌) c)
    (h₁ : t.app (op ⦋0⦌) y = i.app (op ⦋0⦌) d)
    (m : K ⟶ cylinderMappingFiber x y) (n : K ⟶ cylinderMappingFiber c d)
    (hm : WE m) (hi : WE (rightMappingSpaceMap i c d)) (hj : WE (rightMappingSpaceMap j c d))
    (hn : WE (n ≫ cylinderMappingFiberMap j c d))
    (heq : m ≫ cylinderMappingFiberMap t x y ≫ eqToHom (by rw [h₀, h₁]) =
      n ≫ cylinderMappingFiberMap i c d) :
    WE (rightMappingSpaceMap t x y) := by
  have hN : WE n := (MorphismProperty.postcomp_iff WE (W' := WE) _ _
    ((geometric_cylinderMappingFiberMap_iff j c d).2 hj)).1 hn
  have hI : WE (n ≫ cylinderMappingFiberMap i c d) :=
    WE.comp_mem _ _ hN ((geometric_cylinderMappingFiberMap_iff i c d).2 hi)
  rw [← heq, MorphismProperty.precomp_iff WE (W' := WE) _ _ hm] at hI
  let e : cylinderMappingFiber (t.app (op ⦋0⦌) x) (t.app (op ⦋0⦌) y) ⟶
      cylinderMappingFiber (i.app (op ⦋0⦌) c) (i.app (op ⦋0⦌) d) := eqToHom (by rw [h₀, h₁])
  exact (geometric_cylinderMappingFiberMap_iff t x y).1
    ((MorphismProperty.postcomp_iff WE (W' := WE) _ e (MorphismProperty.of_isIso _ _)).1 hI)

end
end HigherToposTheory
