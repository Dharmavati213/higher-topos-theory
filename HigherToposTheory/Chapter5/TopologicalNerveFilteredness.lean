module

public import HigherToposTheory.Chapter5.RealizedLastHornEndpoint
import HigherToposTheory.Chapter5.TopologicalNerveSpherePostcomposition
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse

/-!
# Filtered topological categories and their nerves

[HTT Proposition 5.3.1.15, printed pp. 384–385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402)
holds with independent universes for the objects and the mapping spaces. The
common-universe proof applies after enlarging both universes through the
comparison in `TopologicalNerveUniverse`.
-/

public section

open CategoryTheory CategoryTheory.Limits EnrichedCategory MonoidalCategory Opposite
open scoped Topology MonoidalCategory Simplicial

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace HigherToposTheory.TopologicalCategory

noncomputable section

private theorem liftObj_isFiltered_iff (C : TopologicalCategory.{u, v}) :
    (liftObjEnrichment C).IsFiltered ↔ C.IsFiltered := by
  constructor
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n (fun i => ULift.up (a i))
      exact ⟨z.down, hz⟩
    · obtain ⟨z, g, b, hf⟩ := h.2 (ULift.up x) (ULift.up y) n f
      exact ⟨z.down, g, b, hf⟩
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n (fun i => (a i).down)
      exact ⟨ULift.up z, hz⟩
    · obtain ⟨z, g, b, hf⟩ := h.2 x.down y.down n f
      exact ⟨ULift.up z, g, b, hf⟩

private theorem liftHom_isFiltered_iff (C : TopologicalCategory.{u,w}) :
    (liftHomEnrichment.{u, v, w} C).IsFiltered ↔ C.IsFiltered := by
  constructor
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n a
      exact ⟨z, fun i => (hz i).map ULift.down⟩
    · let up := ContinuousMap.ofClass (Homeomorph.ulift.symm :
        homSpace (C := C) x y ≃ₜ homSpace (C := liftHomEnrichment.{u, v, w} C) x y)
      obtain ⟨z, g, b, hf⟩ := h.2 x y n (up.comp f)
      let down := ContinuousMap.ofClass (Homeomorph.ulift :
        homSpace (C := liftHomEnrichment.{u, v, w} C) x z ≃ₜ homSpace (C := C) x z)
      refine ⟨z, g.down, b.down, ?_⟩
      have he : down.comp ((postcomposeHomSpace (C := liftHomEnrichment.{u, v, w} C) x g).comp (up.comp f)) =
          (postcomposeHomSpace x g.down).comp f := by
        ext t
        change (composePoints (C := liftHomEnrichment.{u, v, w} C) (ULift.up (f t)) g).down =
          composePoints (f t) g.down
        rw [lift_composePoints]
      rw [← he]
      exact (ContinuousMap.Homotopic.refl down).comp hf
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n a
      exact ⟨z, fun i => (hz i).map ULift.up⟩
    · let down := ContinuousMap.ofClass (Homeomorph.ulift :
        homSpace (C := liftHomEnrichment.{u, v, w} C) x y ≃ₜ homSpace (C := C) x y)
      obtain ⟨z, g, b, hf⟩ := h.2 x y n (down.comp f)
      let up := ContinuousMap.ofClass (Homeomorph.ulift.symm :
        homSpace (C := C) x z ≃ₜ homSpace (C := liftHomEnrichment.{u, v, w} C) x z)
      refine ⟨z, ULift.up g, ULift.up b, ?_⟩
      have he : up.comp ((postcomposeHomSpace (C := C) x g).comp (down.comp f)) =
          (postcomposeHomSpace (C := liftHomEnrichment.{u, v, w} C) x (ULift.up g)).comp f := by
        apply ContinuousMap.ext
        intro t
        exact (lift_composePoints C (f t) (ULift.up g)).symm
      rw [← he]
      exact (ContinuousMap.Homotopic.refl up).comp hf

private theorem isFiltered_iff_topologicalNerve_sameUniverse {C : TopologicalCategory.{u, u}} :
    C.IsFiltered ↔ HigherToposTheory.IsFiltered (topologicalNerve C) :=
  ⟨IsFiltered.topologicalNerve_sameUniverse, isFiltered_of_topologicalNerve⟩

/-- HTT Proposition 5.3.1.15 with independent object and mapping-space universes. -/
theorem isFiltered_iff_topologicalNerve {C : TopologicalCategory.{u, v}} :
    C.IsFiltered ↔ HigherToposTheory.IsFiltered (topologicalNerve C) := by
  let D := liftHomEnrichment.{u, v, max u v} (liftObjEnrichment C)
  exact (liftObj_isFiltered_iff C).symm.trans <|
    (liftHom_isFiltered_iff (liftObjEnrichment C)).symm.trans <|
      (isFiltered_iff_topologicalNerve_sameUniverse (C := D)).trans <|
        isKappaFiltered_iff_of_iso (liftNerveIso C) Cardinal.aleph0

/-- A filtered topological category has a filtered coherent nerve. -/
theorem IsFiltered.topologicalNerve {C : TopologicalCategory.{u, v}} (h : C.IsFiltered) :
    HigherToposTheory.IsFiltered (HigherToposTheory.topologicalNerve C) :=
  isFiltered_iff_topologicalNerve.mp h

end

end HigherToposTheory.TopologicalCategory
