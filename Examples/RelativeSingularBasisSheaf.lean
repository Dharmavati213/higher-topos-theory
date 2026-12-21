module

import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

/-!
# The sheaf of extensions of a map from the endpoints of the interval

Let `A = {0, 1}` in the unit interval `I` and let `f₀ : A ⟶ Bool` send `0` to `false` and `1` to
`true`. The sheaf of spaces `relativeSingularSheaf (extensionOver A f₀)` on `I` has sections over
the open Fσ subset `[0, 1)`, given by the constant map `false`. It has no global section, because
a global section would be a continuous map `I ⟶ Bool` extending `f₀`, and `I` is connected.
-/

open CategoryTheory HigherToposTheory Opposite TopologicalSpace unitInterval
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.RelativeSingularBasisSheaf

private abbrev X : TopCat.{0} := TopCat.of I

private def A : Set X := {0, 1}

private instance : Finite A := ((Set.finite_singleton (1 : X)).insert 0).to_subtype

private def f₀ : C(A, Bool) := ⟨fun x ↦ decide ((x : I) = 1), continuous_of_discreteTopology⟩

private theorem f₀_zero : f₀ ⟨0, Or.inl rfl⟩ = false :=
  decide_eq_false fun h ↦ zero_ne_one (congrArg Subtype.val h)

private theorem f₀_one : f₀ ⟨1, Or.inr rfl⟩ = true :=
  decide_eq_true rfl

/-- The open subset `[0, 1)` of the interval. -/
private def half : Opens X := ⟨{x | (x : ℝ) < 1}, isOpen_lt continuous_subtype_val continuous_const⟩

/-- `[0, 1)` is the positive locus of `x ↦ 1 - x`, so it is an open Fσ subset. -/
private theorem half_mem : half ∈ paracompactOpens X := by
  refine mem_paracompactOpenBasis_iff_exists_pos.2 ⟨⟨fun x ↦ σ x, continuous_symm⟩, ?_⟩
  ext x
  change (x : ℝ) < 1 ↔ 0 < 1 - (x : ℝ)
  exact sub_pos.symm

private def liftedHalf : Opens (ULift.{1} X) := Homeomorph.ulift.opensCongr.symm half

private theorem liftedHalf_mem : liftedHalf ∈ liftedParacompactOpens X := by
  change Homeomorph.ulift.opensCongr (Homeomorph.ulift.opensCongr.symm half) ∈ paracompactOpens X
  rw [OrderIso.apply_symm_apply]
  exact half_mem

/-- The constant section `false` over `[0, 1)`. -/
private def falseSection :
    { s : C(Homeomorph.ulift.opensCongr liftedHalf, (extensionOver A f₀).left) //
      ∀ x, (extensionOver A f₀).hom (s x) = (x : X) } :=
  ⟨⟨fun x ↦ ⟨((x : X), false), fun h ↦ by
      have hx : ((x : X) : ℝ) < 1 := x.2
      rcases h with h | h
      · change (x : X) = 0 at h
        change false = f₀ ⟨(x : X), _⟩
        simp only [h]
        exact f₀_zero.symm
      · exact absurd (congrArg Subtype.val h) (ne_of_lt hx)⟩, by fun_prop⟩, fun _ ↦ rfl⟩

/-- The sheaf of extensions of `f₀` has a section over `[0, 1)`. -/
theorem nonempty_sections_half :
    Nonempty ((sheafSections (relativeSingularSheaf (extensionOver A f₀)) liftedHalf) _⦋0⦌) :=
  ⟨(relativeSingularSheafSimplexEquiv _ liftedHalf_mem ⦋0⦌).symm
    ((relativeSingularVertexEquiv _ _).symm falseSection)⟩

/-- The sheaf of extensions of `f₀` has no global section: `f₀` does not extend to `I`. -/
theorem isEmpty_sections_top :
    IsEmpty ((sheafSections (relativeSingularSheaf (extensionOver A f₀)) ⊤) _⦋0⦌) := by
  rw [← not_nonempty_iff, nonempty_sheafSections_top_iff]
  rintro ⟨s, hs⟩
  let g : I → Bool := fun x ↦ (show ExtensionSpace A f₀ from s x).1.2
  have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp s.continuous)
  have hval (x : I) (h : x ∈ A) : g x = f₀ ⟨x, h⟩ := by
    let q : ExtensionSpace A f₀ := s x
    have hp : q.1.1 = x := hs x
    exact (q.2 (hp ▸ h)).trans (congrArg f₀ (Subtype.ext hp))
  have h01 := hg.isConst_of_preconnectedSpace 0 1
  rw [hval 0 (Or.inl rfl), hval 1 (Or.inr rfl), f₀_zero, f₀_one] at h01
  exact Bool.false_ne_true h01

end HigherToposTheory.Examples.RelativeSingularBasisSheaf
