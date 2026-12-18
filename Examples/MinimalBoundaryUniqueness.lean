module

import HigherToposTheory.Chapter2.MinimalBoundaryUniqueness
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory HigherToposTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

namespace MinimalBoundaryUniquenessExamples

noncomputable section

private theorem coherentIso_boundary_extensions (m : ℕ)
    (a : (∂Δ[m] : SSet.{0}) ⟶ coherentIso.{0}) :
    ∃ b : (Δ[m] : SSet.{0}) ⟶ coherentIso.{0}, (boundary m).ι ≫ b = a := by
  let p := terminal.from coherentIso.{0}
  let q : CommSq a (boundary m).ι p (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from _
    (monomorphisms.infer_property (boundary m).ι)).sq_hasLift q).exists_lift
  exact ⟨l.l, l.fac_left⟩

-- The walking isomorphism fills all boundaries and joins two distinct
-- vertices by a cylinder. Minimality is needed to infer equality.
example :
    let f : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0} := SSet.const coherentIso.x₀
    let g : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0} := SSet.const coherentIso.x₁
    f ≠ g ∧ ∃ H : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso.{0},
      ι₀ ≫ H = f ∧ ι₁ ≫ H = g := by
  intro f g
  refine ⟨?_, ?_⟩
  · intro h
    exact coherentIso_x₀_ne_x₁ (congrArg SSet.yonedaEquiv h)
  · obtain ⟨H, h0, h1, _⟩ := exists_boundary_constant_cylinder_of_boundary_extensions
      (coherentIso_boundary_extensions 1) f g (by
        have h : IsInitial (∂Δ[0] : SSet.{0}) := by
          rw [boundary_zero]
          exact Subcomplex.isInitialBot
        exact h.hom_ext _ _)
    exact ⟨H, h0, h1⟩

end

end MinimalBoundaryUniquenessExamples
