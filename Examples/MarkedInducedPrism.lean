module

import HigherToposTheory.Chapter3.MarkedInducedPrism

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.MarkedSSet

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev markedInterval := sharp.obj interval
private abbrev endpoint := (terminalEndpoint : interval.Subcomplex)
private abbrev markedEndpoint := sharp.obj (endpoint : SSet.{0})

private def one : (endpoint : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 1, (mem_terminalEndpoint _).2 fun i ↦ Fin.eq_zero i ▸ rfl⟩

private noncomputable abbrev square := markedInducedPrismPushoutObjObj markedInterval endpoint

private noncomputable def endEdge : markedInterval ⟶ markedInterval ⊗ markedEndpoint :=
  lift (𝟙 markedInterval) (sharp.map (SSet.const one))

private noncomputable def sideEdge :
    markedInterval ⟶ markedInterval.comap endpoint.ι ⊗ markedInterval :=
  lift ⟨SSet.const one, fun _ ↦ trivial⟩ (𝟙 markedInterval)

-- The horizontal edge on the terminal face and the vertical edge on the
-- side both factor through the actual induced-marked prism. The horizontal
-- edge projects to the identity edge of the sharply marked interval.
example :
    (((endEdge ≫ square.inl) ≫ square.ι) ≫ fst markedInterval markedInterval).hom = 𝟙 interval ∧
    (((sideEdge ≫ square.inr) ≫ square.ι) ≫ snd markedInterval markedInterval).hom = 𝟙 interval ∧
    markedAnodyne (markedPrismInclusion markedInterval endpoint) := by
  refine ⟨?_, ?_, markedAnodyne_markedPrismInclusion _ _⟩
  · have h : ((endEdge ≫ square.inl) ≫ square.ι) ≫ fst markedInterval markedInterval =
        𝟙 markedInterval := by
      rw [Category.assoc endEdge, square.inl_ι]
      change (endEdge ≫ markedInterval ◁ terminalEndpointInclusion) ≫
        fst markedInterval markedInterval = _
      rw [Category.assoc, whiskerLeft_fst]
      exact lift_fst _ _
    exact congrArg Hom.hom h
  · have h : ((sideEdge ≫ square.inr) ≫ square.ι) ≫ snd markedInterval markedInterval =
        𝟙 markedInterval := by
      rw [Category.assoc sideEdge, square.inr_ι]
      change (sideEdge ≫ markedInterval.comapHom endpoint.ι ▷ markedInterval) ≫
        snd markedInterval markedInterval = _
      rw [Category.assoc, whiskerRight_snd]
      exact lift_snd _ _
    exact congrArg Hom.hom h

end HigherToposTheory.MarkedSSet
