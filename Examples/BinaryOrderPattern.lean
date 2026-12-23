import HigherToposTheory.Chapter7.BinaryOrderPattern
import Mathlib.Topology.Algebra.Ring.Real

open Set Topology HigherToposTheory.BinaryOrderPattern
namespace BinaryOrderPatternExamples

example : IsQuotientMap (cmp (M:=ℝ)) := quotient_cmp
example : frontier ({(p : ℝ × ℝ) | p.1 < p.2}) = {p | p.1 = p.2} := by
  convert frontier_strict_predicate (M:=ℝ) (by decide : Pattern.less ≠ .equal) using 2
  ext ⟨a,b⟩; exact (cmp_less a b).symm
example : frontier ({(p : ℝ × ℝ) | p.2 < p.1}) = {p | p.1 = p.2} := by
  convert frontier_strict_predicate (M:=ℝ) (by decide : Pattern.greater ≠ .equal) using 2
  ext ⟨a,b⟩; exact (cmp_greater a b).symm

/-- Keep the two generic points distinct: neither specializes to the other,
even though each specializes to the equality point. -/
example : Pattern.less ∉ closure ({Pattern.greater} : Set Pattern) ∧
    Pattern.greater ∉ closure ({Pattern.less} : Set Pattern) ∧
    Pattern.equal ∈ closure ({Pattern.less} : Set Pattern) ∧
    Pattern.equal ∈ closure ({Pattern.greater} : Set Pattern) := by simp [mem_closure_pattern]

/-- An actual affine witness on a translated, reversed normalized pair. -/
example : ∃ e : ℝ ≃o ℝ, e 1 = 17 ∧ e 0 = -5 := by
  obtain ⟨e,h⟩ := exists_orderIso_sample ((17,-5) : ℝ × ℝ)
  refine ⟨e,?_⟩
  have hg : HigherToposTheory.BinaryOrderPattern.cmp ((17,-5) : ℝ × ℝ) = .greater := (cmp_greater _ _).mpr (by norm_num)
  rw [hg] at h
  exact Prod.mk.inj h

/-- Realized strict-branch invariance is exercised on the comparison map itself. -/
example : IsEmbedding (cmp (M:=ℝ) ∘ sample) := by
  have hv (e : ℝ ≃o ℝ) (p : ℝ × ℝ) : cmp (Prod.map e e p) = cmp p := by simp [HigherToposTheory.BinaryOrderPattern.cmp]
  exact (realized_retract (cmp (M:=ℝ)) id continuous_cmp hv
    ⟨singleton_open (by decide),singleton_open (by decide)⟩ (fun _ ↦ rfl)).2.2
/-- The actual coarse quotient satisfies the comparison criterion, on both
the forward and inverse maps; we do not use the fine T1 topology here. -/
noncomputable def realPatternReceiver : Pattern ≃ₜ Pattern :=
  realizedHomeomorph (cmp (M:=ℝ)) id continuous_cmp
    (fun _ _ ↦ by simp [HigherToposTheory.BinaryOrderPattern.cmp])
    ⟨singleton_open (by decide),singleton_open (by decide)⟩ (fun _ ↦ rfl)
    (fun s ↦ ⟨s,cmp_sample s⟩)

example (s : Pattern) : realPatternReceiver s = s ∧ realPatternReceiver.symm s = s :=
  ⟨cmp_sample s,rfl⟩

end BinaryOrderPatternExamples
