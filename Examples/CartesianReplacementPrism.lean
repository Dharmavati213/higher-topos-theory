module

import HigherToposTheory.Chapter3.CartesianReplacementPrism
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (rightFibrations)
open scoped Simplicial

namespace HigherToposTheory

private abbrev B := (Δ[1] : SSet.{0})
private abbrev A := boundary.{0} 1
private abbrev J := coherentIso.{0}
private abbrev v := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

private def intervalEdge : B ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge

private noncomputable def terminalMap : B ⟶ B ⊗ J :=
  lift (𝟙 B) (SSet.const (intervalEdge.app (Opposite.op ⦋0⦌) v))

private noncomputable def boundaryHomotopy : (A : SSet.{0}) ⊗ B ⟶ B ⊗ J :=
  lift (fst _ _ ≫ A.ι) (snd _ _ ≫ intervalEdge)

-- The boundary homotopy varies in the coherent interval while its base
-- projection is fixed. The resulting lift preserves both pieces over Δ¹.
example :
    ∃ H : B ⊗ B ⟶ B ⊗ J,
      H ≫ fst B J = fst B B ∧
      (A.ι ▷ B) ≫ H = boundaryHomotopy ∧
      (B ◁ terminalEndpoint.ι) ≫ H = fst _ _ ≫ terminalMap ∧
      ∀ x : B _⦋0⦌, IsCartesianEdge (fst B J) (lift (SSet.const x) (𝟙 _) ≫ H) := by
  have hright : rightFibrations (fst B J) := by
    rintro _ _ _ ⟨i, hi⟩
    exact coherentIso.rlp_cylinder_fst B _ inferInstance
  obtain ⟨hp, hcart⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hright)
  have hend : (terminalEndpoint : B.Subcomplex).ι = SSet.const v := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro i
    exact (mem_terminalEndpoint _).1 x.2 i
  have hover :
      (A : SSet.{0}) ◁ terminalEndpoint.ι ≫ boundaryHomotopy =
        fst _ _ ≫ A.ι ≫ terminalMap := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [boundaryHomotopy, terminalMap]
    · simp [boundaryHomotopy, terminalMap, hend, SSet.const_comp]
  simpa only [Category.comp_id] using exists_cartesianHomotopy_of_terminalPrism hp A
    (𝟙 B) terminalMap boundaryHomotopy
    (lift_fst _ _) (by simp [boundaryHomotopy]) hover (fun a ↦ hcart _)

end HigherToposTheory
