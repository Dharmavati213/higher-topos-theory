module

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory HigherToposTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace TruncatedKanSimplexExtensionExamples

private abbrev empty : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

-- An empty Kan complex has no prescribed positive-dimensional boundary.
-- It does have an empty degree-zero boundary, which cannot extend to a vertex.
example : IsHomotopyTruncated (-1) empty ∧ ¬ IsHomotopyTruncated (-2) empty := by
  constructor
  · apply (isHomotopyTruncated_iff_exists_simplex_extension (-1)).2
    intro m hm a
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (show PEmpty from yonedaEquiv (boundary.ι (0 : Fin (d + 2)) ≫ a)).elim
  · intro h
    have h₀ : IsInitial (∂Δ[0] : SSet.{0}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    obtain ⟨b, _⟩ := h.exists_simplex_extension 0 (by decide) (h₀.to empty)
    exact (show PEmpty from yonedaEquiv b).elim

-- The filler for a prescribed boundary in the walking isomorphism keeps
-- the two original, distinct endpoint values.
example : ∃ f : (Δ[1] : SSet.{0}) ⟶ coherentIso.{0},
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const coherentIso.x₀ ∧
    stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const coherentIso.x₁ := by
  let : coherentIso.{0}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
  have h : IsHomotopyTruncated (-2) coherentIso.{0} := by
    apply (isHomotopyTruncated_iff_exists_simplex_extension (-2)).2
    intro m _ a
    let sq : CommSq a (boundary m).ι (terminal.from coherentIso.{0}) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    obtain ⟨l⟩ := ((coherentIso.rlp_terminal_from _ (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩
  let edge : (Δ[1] : SSet.{0}) ⟶ coherentIso.{0} := yonedaEquiv.symm coherentIso.hom.edge
  obtain ⟨f, hf⟩ := h.exists_simplex_extension 1 (by decide) ((boundary 1).ι ≫ edge)
  refine ⟨f, ?_, ?_⟩
  · rw [← boundary.ι_ι, Category.assoc, hf, boundary.ι_ι_assoc]
    exact (Edge.δ_one_yonedaEquiv_symm coherentIso.hom).trans (yonedaEquiv_symm_zero _)
  · rw [← boundary.ι_ι, Category.assoc, hf, boundary.ι_ι_assoc]
    exact (Edge.δ_zero_yonedaEquiv_symm coherentIso.hom).trans (yonedaEquiv_symm_zero _)

end TruncatedKanSimplexExtensionExamples
