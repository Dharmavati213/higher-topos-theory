module

import HigherToposTheory.Chapter1.CompactlyGeneratedExponentials
import Mathlib.Topology.Algebra.Order.Field

/-! Transpose addition on the real line. The family of translated maps
varies with its parameter and evaluation also varies with the input. -/

open CategoryTheory HigherToposTheory
open scoped MonoidalCategory Topology

namespace CompactlyGeneratedExponentialExamples

private abbrev realSpace : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of ℝ, isWeakHausdorff_of_t2 ℝ⟩

private noncomputable def addition : realSpace ⊗ realSpace ⟶ realSpace :=
  cgHom ⟨fun (p : ℝ × ℝ) ↦ p.1 + p.2,
    continuous_le_dom (compactGeneration_refines (ℝ × ℝ)) (continuous_fst.add continuous_snd)⟩

private noncomputable def translate : realSpace ⟶ cgFunctionSpace realSpace realSpace :=
  (cgFunctionAdjunction realSpace).homEquiv realSpace realSpace addition

private theorem translate_eq : translate = cgCurry addition :=
  cgFunctionAdjunction_homEquiv_apply realSpace realSpace realSpace addition

example (z x : ℝ) :
    cgContinuousMap (cgEvaluate realSpace realSpace) (x, cgContinuousMap translate z) = x + z := by
  calc
    _ = cgFunction realSpace realSpace (cgContinuousMap translate z) x :=
      cgEvaluate_apply realSpace realSpace x (cgContinuousMap translate z)
    _ = cgFunction realSpace realSpace (cgContinuousMap (cgCurry addition) z) x :=
      congrArg (fun t : realSpace ⟶ cgFunctionSpace realSpace realSpace ↦
        cgFunction realSpace realSpace (cgContinuousMap t z) x) translate_eq
    _ = cgContinuousMap addition (x, z) := cgCurry_apply addition z x
    _ = x + z := by rfl

example : cgUncurry translate = addition :=
  (congrArg cgUncurry translate_eq).trans (cgUncurry_cgCurry addition)

end CompactlyGeneratedExponentialExamples
