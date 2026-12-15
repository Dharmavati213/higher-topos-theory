import HigherToposTheory.Chapter4.Cofinality

/-!
Narrow-import regressions for HTT §4.1.1 and Definition 4.1.2.9.
Run with `lake env lean -DwarningAsError=true tests/CofinalityImports.lean`
after building the Book.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CofinalityImportTests

example {S T : SSet.{u}} (p : S ⟶ T) :
    HigherToposTheory.IsCofinal p ↔ LeanFormalizations.Quasicategories.IsRightCofinal p :=
  isCofinal_iff_isRightCofinal p

-- The vertex 1 of Δ[1] is cofinal and the vertex 0 is not.
example : HigherToposTheory.IsCofinal
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← stdSimplex.δ_zero_eq_const]
  exact isCofinal_terminalEndpoint

example : ¬ HigherToposTheory.IsCofinal
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← stdSimplex.δ_one_eq_const]
  exact not_isCofinal_initialEndpoint

-- A cofinal map which is not a monomorphism.
example : HigherToposTheory.IsCofinal (stdSimplex.isTerminalObj₀.{u}.from Δ[1]) ∧
    ¬ Mono (stdSimplex.isTerminalObj₀.{u}.from Δ[1]) := by
  refine ⟨isCofinal_stdSimplexOne_toPoint _, fun _ ↦ ?_⟩
  have h : stdSimplex.δ (0 : Fin 2) = stdSimplex.δ 1 :=
    (cancel_mono (stdSimplex.isTerminalObj₀.{u}.from Δ[1])).1
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact not_isCofinal_initialEndpoint (h ▸ isCofinal_terminalEndpoint)

example : ∃ (K K' K'' : SSet.{u}) (f : K ⟶ K') (g : K' ⟶ K''),
    HigherToposTheory.IsCofinal g ∧ HigherToposTheory.IsCofinal (f ≫ g) ∧
      ¬ HigherToposTheory.IsCofinal f :=
  exists_isCofinal_comp_not_isCofinal

example {X S : SSet.{u}} (p : X ⟶ S) (hp : IsRightFibration p) :
    HigherToposTheory.IsCofinal p ↔ trivialKanFibrations p :=
  isCofinal_iff_trivialKanFibrations_of_isRightFibration hp

example {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsSmooth p ↔ LeanFormalizations.Quasicategories.smoothMaps p :=
  isSmooth_iff_smoothMaps p

end CofinalityImportTests
