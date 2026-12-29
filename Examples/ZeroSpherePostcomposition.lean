module

import HigherToposTheory.Chapter5.ZeroSpherePostcomposition
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
A nonconstant Boolean-valued zero-sphere map fails to be nullhomotopic. In the
one-object enriched category of Boolean endomorphisms, the analogous map
becomes constant after postcomposition by the constant-false endomorphism.
The category has object universe 1 and mapping-space universe 0. At one
endpoint, precomposition by the same endomorphism yields a different value.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open scoped MonoidalCategory

namespace ZeroSpherePostcompositionTests

noncomputable section

example : zeroSphereHomeomorph false ≠ zeroSphereHomeomorph true :=
  fun h ↦ Bool.false_ne_true (zeroSphereHomeomorph.injective h)

example : zeroSphereMap false true zeroSphereNeg = false ∧
    zeroSphereMap false true zeroSpherePos = true := by simp

example : ¬ (zeroSphereMap false true).Nullhomotopic := by
  intro h
  obtain ⟨p⟩ : Joined false true := by
    simpa using (zeroSphere_nullhomotopic_iff _).1 h
  have hp := (isPreconnected_range p.continuous).subsingleton
    (Set.mem_range_self 0) (Set.mem_range_self 1)
  exact Bool.false_ne_true (p.source.symm.trans (hp.trans p.target))

private abbrev CG := CompactlyGeneratedWeakHausdorff.{0}

private abbrev endomorphisms : CG :=
  ⟨CompactlyGenerated.of (Bool → Bool), isWeakHausdorff_of_t2 _⟩

private def composeEndomorphisms : endomorphisms ⊗ endomorphisms ⟶ endomorphisms := by
  refine cgHom ⟨fun p : (Bool → Bool) × (Bool → Bool) ↦ p.2 ∘ p.1, ?_⟩
  exact continuous_le_dom (compactGeneration_refines _)
    (continuous_of_discreteTopology :
      Continuous (fun p : (Bool → Bool) × (Bool → Bool) ↦ p.2 ∘ p.1))

private def T : TopologicalCategory.{0, 1} where
  Obj := ULift.{1} Unit
  enrichment :=
    { Hom := fun _ _ ↦ endomorphisms
      id := fun _ ↦ cgHom (ContinuousMap.const _ id)
      comp := fun _ _ _ ↦ composeEndomorphisms
      id_comp := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        rfl
      comp_id := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        rfl
      assoc := by
        intro _ _ _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        rfl }

private abbrev star : T := ULift.up ()

private abbrev Hom := homSpace (C := T) star star

private def sphereMap : C(ZeroSphere, Hom) := zeroSphereMap id not

private def constantFalse : Hom := fun _ ↦ false

private theorem actualComposition (f g : Hom) : composePoints f g = g ∘ f := by rfl

example : ((postcomposeHom constantFalse star).comp sphereMap).Nullhomotopic := by
  have h : (postcomposeHom constantFalse star).comp sphereMap =
      ContinuousMap.const ZeroSphere constantFalse := by
    ext s
    simp only [ContinuousMap.comp_apply, postcomposeHom_apply, actualComposition]
    rfl
  rw [h]
  exact ContinuousMap.nullhomotopic_of_constant _

example : ((precomposeHom constantFalse star).comp sphereMap) zeroSpherePos true = true := by
  rw [ContinuousMap.comp_apply, precomposeHom_apply, actualComposition]
  change zeroSphereMap (id : Bool → Bool) not zeroSpherePos (constantFalse true) = true
  rw [zeroSphereMap_pos]
  rfl

end

end ZeroSpherePostcompositionTests
