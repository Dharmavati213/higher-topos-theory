module

import HigherToposTheory.Chapter3.CartesianTrivialFibrations
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits MorphismProperty CartesianMonoidalCategory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.MarkedSSet

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J := coherentIso.{0}
private abbrev p : J ⊗ I ⟶ I := snd J I
private abbrev X := MarkedSSetOver.mk ((flat.obj I).comap p) p
private abbrev Y := MarkedSSetOver.mk (flat.obj I) (𝟙 I)

private def projection : X ⟶ Y :=
  Over.homMk (comapHom (flat.obj I) p) (hom_ext (Category.comp_id p))

private theorem projection_rlp : (cofibrationsOver I).rlp projection := by
  apply (rlp_cofibrationsOver_iff _).2
  refine ⟨?_, fun _ h ↦ h⟩
  exact (monomorphisms SSet.{0}).rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct J I)
      terminalIsTerminal) coherentIso.rlp_terminal_from

private def sectionAt (v : J _⦋0⦌) : Y ⟶ X :=
  Over.homMk ⟨lift (SSet.const v) (𝟙 I), fun {e} h ↦ by
    let e' : (Δ[1] : SSet.{0}) ⟶ I := e
    change e' ≫ lift (SSet.const v) (𝟙 I) ≫ p ∈ (flat.obj I).marked
    rw [lift_snd, Category.comp_id]
    exact h⟩ (hom_ext (lift_snd _ _))

private theorem sectionAt_projection (v : J _⦋0⦌) :
    sectionAt v ≫ projection = 𝟙 Y :=
  Over.OverMorphism.ext (hom_ext (lift_snd _ _))

-- The projection has two distinct sections over the nonterminal base.
example : ∃ s t : Y ⟶ X, s ≠ t ∧ s ≫ projection = 𝟙 Y ∧ t ≫ projection = 𝟙 Y := by
  refine ⟨sectionAt coherentIso.x₀, sectionAt coherentIso.x₁, ?_,
    sectionAt_projection _, sectionAt_projection _⟩
  intro h
  have h' := congrArg (fun s : Y ⟶ X ↦ s.left.hom ≫ fst J I) h
  change lift (SSet.const coherentIso.x₀) (𝟙 I) ≫ fst J I =
    lift (SSet.const coherentIso.x₁) (𝟙 I) ≫ fst J I at h'
  rw [lift_fst, lift_fst] at h'
  apply coherentIso_x₀_ne_x₁
  simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using
    congrArg (fun f : I ⟶ J ↦ yonedaEquiv ((stdSimplex.δ 1 : (Δ[0] : SSet.{0}) ⟶ I) ≫ f)) h'

example : IsCartesianEquivalence projection :=
  isCartesianEquivalence_of_rlp_cofibrationsOver _ projection_rlp

end

end HigherToposTheory.MarkedSSet
