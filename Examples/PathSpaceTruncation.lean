module

import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

open CategoryTheory HigherToposTheory Limits SSet Simplicial
open scoped Simplicial

namespace PathSpaceTruncationExamples

private abbrev source : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev target : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

-- The path complex of the forward edge is contractible.
example : IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.cylinderMappingFiber source target) := by
  apply (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-2) source target).1
  have h : IsTerminal (rightMappingSpace source target) :=
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
      (by decide : (0 : Fin 2) ≤ 1)).ofIso (rightMappingSpaceIso source target).symm
  have : IsIso (stdSimplex.isTerminalObj₀.from (rightMappingSpace source target)) :=
    isIso_of_isTerminal h stdSimplex.isTerminalObj₀ _
  simp only [IsHomotopyTruncated, le_refl, ite_eq_left]
  exact (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance

-- Reversing the endpoints cannot give a contractible path complex.
example : ¬ IsHomotopyTruncated (-2) (LeanFormalizations.Quasicategories.cylinderMappingFiber target source) := by
  intro h
  let : (rightMappingSpace target source).KanComplex := rightMappingSpace_kanComplex target source
  have h' := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-2) target source).2 h
  obtain ⟨r, _, _⟩ := isHomotopyTruncated_neg_two_iff.1 h'
  have hv : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace target source) _⦋0⦌) :=
    ⟨(rightMappingSpaceIso target source).hom.app _ (yonedaEquiv r)⟩
  have hle := (LeanFormalizations.Quasicategories.nonempty_rightMappingSpace_stdSimplex_vertices_iff
    (1 : Fin 2) 0).1 hv
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

end PathSpaceTruncationExamples
