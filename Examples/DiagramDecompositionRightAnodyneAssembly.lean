module

import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyneAssembly
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty
open HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

namespace DiagramDecompositionRightAnodyneAssemblyExamples

noncomputable section

private abbrev Interval := (Δ[1] : SSet.{1})
private abbrev diagram := pointDiagram Interval
private abbrev Total := Interval ⊗ SSet.coherentIso
private abbrev p : Total ⟶ Interval := CartesianMonoidalCategory.fst _ _

private theorem p_lifts : (monomorphisms SSet.{1}).rlp p :=
  SSet.coherentIso.rlp_cylinder_fst Interval

private def original : nerve (Discrete PUnit.{2}) ⟶ Total :=
  CartesianMonoidalCategory.lift (nerveInclusion diagram ≫ projection diagram)
    (SSet.const SSet.coherentIso.x₁)

private theorem mono_successor {L : ∀ d, Set (Interval _⦋d⦌)} {n : ℕ} (σ : Interval _⦋n⦌) :
    HasPrefixSuccessor diagram (monomorphisms SSet.{1}) L σ := by
  let L' (d : ℕ) : Set (Interval _⦋d⦌) :=
    L d ∪ {x | (⟨d, x⟩ : Σ m : ℕ, Interval _⦋m⦌) = ⟨n, σ⟩}
  let h (d : ℕ) : L d ⊆ L' d := Set.subset_union_left
  exact ⟨L', h, fun _ _ ↦ Iff.rfl, inferInstanceAs (Mono (prefixFiltrationInclusion diagram h))⟩

private theorem mono_successors : PrefixSuccessors diagram (monomorphisms SSet.{1}) where
  nondegenerate := by
    intro L _ n σ _ _ _ _
    exact mono_successor σ
  degenerate := by
    intro L _ n σ _ _ _ _
    exact mono_successor σ

-- The decomposition is the right cone on Δ[1]. Assemble a lift of its projection
-- to Δ[1] over the coherent-cylinder right fibration. The prefix and the nerve
-- project to opposite vertices, and the given lift on the nerve stays fixed.
example : IsRightFibration p ∧ ∃ f : decompositionSSet diagram ⟶ Total,
    nerveInclusion diagram ≫ f = original ∧ f ≫ p = projection diagram ∧
    prefixInclusion diagram ≫ f ≫ p =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ∧
    nerveInclusion diagram ≫ f ≫ p =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  refine ⟨fun _ _ _ ↦ p_lifts _ inferInstance, ?_⟩
  have hs : PrefixSuccessors diagram (fun _ _ j ↦ HasLiftingProperty j p) :=
    PrefixSuccessors.of_le diagram (by
      intro A B j hj
      exact p_lifts j hj) mono_successors
  have ho : original ≫ p = nerveInclusion diagram ≫ projection diagram :=
    CartesianMonoidalCategory.lift_fst _ _
  obtain ⟨f, hf, hp⟩ := exists_lift_nerveInclusion_of_prefixSuccessors p hs original
    (projection diagram) ho
  refine ⟨f, hf, hp, ?_, ?_⟩
  · rw [hp, prefixInclusion_comp_projection]
  · rw [hp, nerveInclusion_comp_projection]

end

end DiagramDecompositionRightAnodyneAssemblyExamples
