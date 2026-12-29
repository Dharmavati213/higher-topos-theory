module

public import HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedPresentability
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators

/-!
# Projective models of marked diagrams

Use the small generating families of the absolute marked model in the
projective construction. Its weak equivalences and fibrations are computed
objectwise. The fibrant values are quasicategories marked at their
equivalences.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (C : Type u) [SmallCategory C]

/-- The installed projective model on the original category of marked diagrams,
with fibrations, weak equivalences, and fibrant objects computed objectwise. -/
public theorem exists_markedProjectiveDiagramModel :
    ∃ M : ModelCategory (C ⥤ MarkedSSet.{u}), letI := M
      HomotopicalAlgebra.cofibrations (C ⥤ MarkedSSet.{u}) =
        ((MarkedSSet.cofibrations.rlp).functorCategory C).llp ∧
      weakEquivalences (C ⥤ MarkedSSet.{u}) =
        absoluteCartesianEquivalences.functorCategory C ∧
      fibrations (C ⥤ MarkedSSet.{u}) =
        (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp.functorCategory C ∧
      (∀ F : C ⥤ MarkedSSet.{u}, IsFibrant F ↔
        (∀ c, (F.obj c).obj.Quasicategory) ∧
          ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
            e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct) := by
  obtain ⟨A, hC, hW, hF, hA, G, hSmall, hG⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := A
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  let : IsSmall.{u} G := hSmall
  let I := MarkedSSet.cofibrationGenerators.{u}
  let : IsSmall.{u} I := by
    let j : Sum ℕ Unit → Arrow MarkedSSet.{u} :=
      Sum.elim (fun n ↦ Arrow.mk (flat.map (SSet.boundary n).ι))
        (fun _ ↦ Arrow.mk (flatToSharp.app Δ[1]))
    have heq : I = ofHoms (fun i ↦ (j i).hom) := by
      apply le_antisymm
      · rintro _ _ _ (h | h)
        · cases h with
          | mk n => exact ofHoms.mk (Sum.inl n : Sum ℕ Unit)
        · cases h
          exact ofHoms.mk (Sum.inr () : Sum ℕ Unit)
      · rintro _ _ _ ⟨i⟩
        cases i with
        | inl n => exact Or.inl ⟨n⟩
        | inr _ => exact Or.inr ⟨⟩
    rw [heq]
    exact isSmall_ofHoms _
  have hI : I.rlp = trivialFibrations MarkedSSet.{u} := by
    rw [← rlp_weakSaturation, weakSaturation_cofibrationGenerators, ← hC, cofibrations_rlp]
  let P := projectiveDiagramModelCategory C MarkedSSet.{u} I G hI hG
  let : ModelCategory (C ⥤ MarkedSSet.{u}) := P
  obtain ⟨hpF, hpW, hpC⟩ :=
    projectiveDiagramModelCategory_classes I G hI hG (J := C)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hpC]
    have h : projectiveFibrations C MarkedSSet.{u} ⊓ diagramWeakEquivalences C MarkedSSet.{u} =
        (MarkedSSet.cofibrations.rlp).functorCategory C := by
      rw [← hC, cofibrations_rlp]
      ext F H f
      exact forall_and.symm
    exact congrArg MorphismProperty.llp h
  · rw [hpW, diagramWeakEquivalences, hW]
  · rw [hpF, projectiveFibrations, hF]
  · intro F
    have hpt (c : C) : Fibration ((terminal.from F).app c) ↔ IsFibrant (F.obj c) :=
      (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj
        ((evaluation C MarkedSSet.{u}).obj c) _)).symm
    rw [isFibrant_iff, fibration_iff, hpF, projectiveFibrations_iff]
    simp only [hpt, hA, forall_and]

end

end HigherToposTheory.RelativeNerve
