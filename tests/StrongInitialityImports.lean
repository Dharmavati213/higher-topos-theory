import HigherToposTheory.Chapter2.StrongInitiality

/-!
Narrow-import regressions for the strongly initial criterion of HTT Remark 1.2.12.6, the dual
of Definition 1.2.12.3. Run with
`lake env lean -DwarningAsError=true tests/StrongInitialityImports.lean` after building the Book.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace StrongInitialityImportTests

example {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔
      LeanFormalizations.Quasicategories.IsFinal C.op (SSet.opObjEquiv.symm x) :=
  isInitial_iff_isFinal_op x

example {C : SSet.{u}} (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial C x ↔
      trivialKanFibrations (simplicialUndercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :=
  isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x

end StrongInitialityImportTests
