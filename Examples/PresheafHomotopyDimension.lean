module

import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability

/-!
# Examples for HTT Example 7.2.1.3

The hypotheses of the presheaf statement are met by the walking arrow `Δ[1]`, whose last vertex is
final, so `P(Δ[1])` has finite homotopy dimension, with the bound attained at the Yoneda image of
the last vertex. The ∞-category of small spaces has homotopy dimension exactly `0` at the one-point
space.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples.PresheafHomotopyDimension

private abbrev last : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem lastFinal : IsFinal (Δ[1] : SSet.{0}) last := by
  have h := (isFinal_nerve_iff_nonempty_isTerminal (ULift.up 1 : ULift.{0} (Fin 2))).2
    ⟨IsTerminal.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.le_last a.down)))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hTransport := h.map_iso (stdSimplex.isoNerve 1).symm
  have hVertex : (stdSimplex.isoNerve 1).hom.app (op ⦋0⦌) last =
      nerveEquiv.symm (ULift.up 1 : ULift.{0} (Fin 2)) := ComposableArrows.ext₀ rfl
  rwa [← hVertex, Iso.symm_hom, Iso.hom_inv_id_app_apply] at hTransport

/-- Presheaves on the walking arrow: the Yoneda image of the last vertex is final and the section
test in degree `0` holds there, so `P(Δ[1])` has finite homotopy dimension. -/
example :
    IsFinal (presheaves (Δ[1] : SSet.{0})) (printedYonedaVertex last) ∧
      HasHomotopyDimensionLE (presheaves (Δ[1] : SSet.{0})) (printedYonedaVertex last) 0 ∧
      HasFiniteHomotopyDimension (presheaves (Δ[1] : SSet.{0})) (printedYonedaVertex last) := by
  have hFinal := isFinal_printedYonedaVertex lastFinal
  have hDim := hasHomotopyDimensionLE_zero_presheaves ⟨last, lastFinal⟩ hFinal
  exact ⟨hFinal, hDim, ⟨0, hDim⟩⟩

/-- Small spaces have homotopy dimension exactly `0` at the one-point space. -/
example :
    HasHomotopyDimensionLE spaces.{0} (spaces.ofKan onePointSpace) 0 ∧
      ¬ HasHomotopyDimensionLE spaces.{0} (spaces.ofKan onePointSpace) ⊥ :=
  ⟨hasHomotopyDimensionLE_zero_spaces isFinal_onePointSpace,
    not_hasHomotopyDimensionLE_bot_spaces isFinal_onePointSpace⟩

end HigherToposTheoryExamples.PresheafHomotopyDimension
