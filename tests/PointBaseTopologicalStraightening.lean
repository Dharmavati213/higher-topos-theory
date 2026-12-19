module

import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import HigherToposTheory.Chapter1.GeometricHomotopyPoints
import HigherToposTheory.Chapter2.PointBaseTopologicalStraightening
import HigherToposTheory.Chapter2.RightMappingGeometricCounit

/-! A nonconstant map into a discrete Hom, followed by an enriched functor that swaps the coordinates. -/

open CategoryTheory EnrichedCategory HigherToposTheory
open scoped Simplicial Topology MonoidalCategory

namespace HigherToposTheoryTests.PointBaseTopologicalStraightening

noncomputable section

local notation "CG" => CompactlyGeneratedWeakHausdorff

private abbrev flags : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Bool × Bool), isWeakHausdorff_of_t2 _⟩

private def ordinaryFlagComp : C((Bool × Bool) × (Bool × Bool), Bool × Bool) :=
  ⟨fun p => (p.1.1 && p.2.1, p.1.2 && p.2.2), continuous_of_discreteTopology⟩

private def flagComp : (flags ⊗ flags) ⟶ flags :=
  cgHom ⟨ordinaryFlagComp, continuous_le_dom
    (compactGeneration_refines ((Bool × Bool) × (Bool × Bool))) ordinaryFlagComp.continuous⟩

private theorem cg_ext {A B : CompactlyGeneratedWeakHausdorff.{0}} {f g : A ⟶ B}
    (h : ∀ x, cgContinuousMap f x = cgContinuousMap g x) : f = g :=
  cgForgetToTopFullyFaithful.map_injective (ConcreteCategory.hom_ext _ _ h)

private def flagCategory (O : Type v) : TopologicalCategory.{0, v} where
  Obj := O
  enrichment :=
    { Hom := fun _ _ => flags
      id := fun _ => cgPointMap (true, true)
      comp := fun _ _ _ => flagComp
      id_comp := fun _ _ => cg_ext fun ⟨a, b⟩ => by
        change (true && a, true && b) = (a, b)
        simp
      comp_id := fun _ _ => cg_ext fun ⟨a, b⟩ => by
        change (a && true, b && true) = (a, b)
        simp
      assoc := fun _ _ _ _ => cg_ext fun ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ => by
        change ((a && c) && e, (b && d) && f) = (a && (c && e), b && (d && f))
        simp [Bool.and_assoc] }

private def swapFlags : flags ⟶ flags :=
  cgHom ⟨Prod.swap, continuous_swap⟩

private def swapFunctor :
    EnrichedFunctor CG (flagCategory (ULift.{1} Bool)) (flagCategory Bool) where
  obj := ULift.down
  map _ _ := swapFlags
  map_id _ := cg_ext fun _ => rfl
  map_comp _ _ _ := cg_ext fun _ => rfl

private abbrev X := cgSingular.obj flags

private def probe : cgGeometricRealization.obj (rightMappingRealization.obj X) ⟶ flags :=
  cgGeometricRealization.map (coherentRightMappingProjection.app X) ≫
    cgGeometricRealizationAdjunction.counit.app flags

private theorem probe_surjective : Function.Surjective (cgContinuousMap probe) := by
  have hp := (cgGeometricRealization_weakEquivalence_iff _).2
    (coherentRightMappingProjection_geometricWeakEquivalence X)
  have h : IsWeakHomotopyEquivalence (cgContinuousMap probe) :=
    ((cgWeakEquivalences_iff _).1 (cgGeometricRealization_counit_weakEquivalence flags)).comp
      ((cgWeakEquivalences_iff _).1 hp)
  intro b
  obtain ⟨⟨p⟩, hp⟩ := h.1.2 (ZerothHomotopy.mk b)
  have e : Joined (cgContinuousMap probe p) b := Quotient.exact hp
  let path := e.somePath
  exact ⟨p, path.source.symm.trans
    ((path.continuous.isConst_of_preconnectedSpace 0 1).trans path.target)⟩

private abbrev source : flagCategory (ULift.{1} Bool) := ⟨false⟩
private abbrev apex : flagCategory (ULift.{1} Bool) := ⟨true⟩

private def classified : PointBaseMarkedTopologicalFunctor X source apex :=
  (pointBaseMarkedTopologicalFunctorEquiv X source apex).symm probe

-- Both selected points are visible in the actual Hom. Postcomposition swaps their values.
set_option backward.isDefEq.respectTransparency false in
example :
    ∃ p q : (cgGeometricRealization.obj (rightMappingRealization.obj X)).obj,
      cgContinuousMap
        (cgGeometricRealization.map (pointBaseStraighteningComparison X) ≫
          TopologicalCategory.markedHomMap classified.val classified.property.1 classified.property.2) p =
        (true, false) ∧
      cgContinuousMap
        (cgGeometricRealization.map (pointBaseStraighteningComparison X) ≫
          TopologicalCategory.markedHomMap classified.val classified.property.1 classified.property.2) q =
        (false, true) ∧
      cgContinuousMap
        (pointBaseMarkedTopologicalFunctorEquiv X (swapFunctor.obj source) (swapFunctor.obj apex)
          (classified.postcompose swapFunctor)) p = (false, true) := by
  obtain ⟨p, hp⟩ := probe_surjective (true, false)
  obtain ⟨q, hq⟩ := probe_surjective (false, true)
  unfold classified
  rw [show _ = probe from pointBaseMarkedTopologicalFunctorEquiv_symm_apply X source apex probe,
    pointBaseMarkedTopologicalFunctorEquiv_postcompose]
  change ∃ p q, cgContinuousMap probe p = _ ∧ cgContinuousMap probe q = _ ∧
    cgContinuousMap ((pointBaseMarkedTopologicalFunctorEquiv X source apex)
      ((pointBaseMarkedTopologicalFunctorEquiv X source apex).symm probe) ≫ swapFlags) p = _
  rw [Equiv.apply_symm_apply]
  refine ⟨p, q, hp, hq, ?_⟩
  change Prod.swap (cgContinuousMap probe p) = (false, true)
  rw [hp]
  rfl

end

end HigherToposTheoryTests.PointBaseTopologicalStraightening
