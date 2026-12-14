module

public import HigherToposTheory.Chapter1.LabeledResolutionLatchingLifts
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

/-!
# Geometric weak equivalences of labeled resolutions

The latching map over the empty subcomplex is the actual bottom
inclusion of the mapping cylinder. Its deformation retract and the
projection onto the top compare the labeled counit with the original space.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

/-- Forgetting labels induces a weak homotopy equivalence on realization. -/
theorem counit_geometricWeakEquivalence (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (counit.app K) := by
  let i := (⊥ : K.Subcomplex).ι
  let : PreservesColimitsOfShape (Discrete PEmpty.{1})
      (latchingDiagram.{u}.obj WalkingParallelPair.zero) :=
    inferInstanceAs (PreservesColimitsOfShape _ functor.{u})
  let : PreservesColimitsOfShape (Discrete PEmpty.{1})
      (latchingDiagram.{u}.obj WalkingParallelPair.one) :=
    inferInstanceAs (PreservesColimitsOfShape _ mappingCylinder.{u})
  let s := Functor.PushoutObjObj.ofIsInitialRight latchingDiagram.{u} latchingEdge i
    Subcomplex.isInitialBot
  obtain ⟨r⟩ := mappingCylinder_latching_deformationRetract s
  have h : IsWeakHomotopyEquivalence (toTop.map (mappingCylinderBottom.app K)).hom :=
    r.isWeakHomotopyEquivalence
  have H := (mappingCylinderDeformation K).symm
  have eq : (toTop.map (mappingCylinderProjection.app K)).hom.comp
      (toTop.map (mappingCylinderTop.app K)).hom = ContinuousMap.id |K| := by
    ext z
    change toTop.map (mappingCylinderProjection.app K) (toTop.map (mappingCylinderTop.app K) z) = z
    rw [← toTop.map_comp_apply, mappingCylinderTop_projection]
    exact ConcreteCategory.congr_hom (toTop.map_id K) z
  have G := (ContinuousMap.Homotopy.refl (ContinuousMap.id |K|)).cast eq.symm rfl
  have hp := isWeakHomotopyEquivalence_of_homotopyInverse
    (toTop.map (mappingCylinderProjection.app K)).hom
    (toTop.map (mappingCylinderTop.app K)).hom H G
  rw [← mappingCylinderBottom_projection]
  change IsWeakHomotopyEquivalence (toTop.map _).hom
  rw [Functor.map_comp]
  exact hp.comp h

/-- Resolving both sides preserves and reflects geometric weak equivalences. -/
theorem map_geometricWeakEquivalence_iff {K L : SSet.{u}} (q : K ⟶ L) :
    simplicialGeometricWeakEquivalences (functor.map q) ↔
      simplicialGeometricWeakEquivalences q := by
  have hk : IsWeakHomotopyEquivalence (toTop.map (counit.app K)).hom :=
    counit_geometricWeakEquivalence K
  have hl : IsWeakHomotopyEquivalence (toTop.map (counit.app L)).hom :=
    counit_geometricWeakEquivalence L
  have eq : (toTop.map (counit.app L)).hom.comp (toTop.map (functor.map q)).hom =
      (toTop.map q).hom.comp (toTop.map (counit.app K)).hom := by
    have h := congrArg (fun f => toTop.map f) (counit.naturality q)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact congrArg TopCat.Hom.hom h
  constructor
  · intro h
    have w := (hl.comp_left_iff (toTop.map (functor.map q)).hom).mpr h
    rw [eq] at w
    exact (hk.comp_right_iff _).mp w
  · intro h
    apply (hl.comp_left_iff (toTop.map (functor.map q)).hom).mp
    rw [eq]
    exact IsWeakHomotopyEquivalence.comp h hk

end HigherToposTheory.LabeledSimplicialResolution
