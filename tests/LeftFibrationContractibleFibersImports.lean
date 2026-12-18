import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.LeftFibrationContractibleFibers

/-!
Narrow-import regressions for both sentences of HTT Remark 2.1.3.5. Run with
`lake env lean -DwarningAsError=true tests/LeftFibrationContractibleFibersImports.lean`
after building the Book.
-/

open CategoryTheory HomotopicalAlgebra Limits HigherToposTheory
open LeanFormalizations.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeftFibrationContractibleFibersImportTests

/-! ### First sentence: Lemma 2.1.3.4 from Proposition 2.1.3.1 -/

/-! ### Second sentence: Lemma 2.1.3.3 from Proposition 2.1.3.1 -/

example {X S : SSet.{u}} [S.KanComplex] (p : X ⟶ S) (hp : IsLeftFibration p) : Fibration p :=
  have : IsGroupoid S.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  fibration_of_isLeftFibration_of_isGroupoid p hp

end LeftFibrationContractibleFibersImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isIso_leftFibrationTransport_map_homMk_of_contractibleFibers,
  ``HigherToposTheory.trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion,
  ``HigherToposTheory.trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport]
