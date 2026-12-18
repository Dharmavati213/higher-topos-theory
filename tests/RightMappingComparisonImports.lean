import LeanFormalizations.Quasicategories.RightMappingComparison
import HigherToposTheory.Chapter1.CoherentRealization
import HigherToposTheory.Chapter2.RightMappingSpaces

/-!
Check that the shared comparison and both Book APIs elaborate together.
Run with `lake env lean -DwarningAsError=true tests/RightMappingComparisonImports.lean`
after building the Book and LeanFormalizations.Quasicategories.RightMappingComparison.
The realization and the vertex identification below remain arbitrary.
-/

open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison

universe u

example : List Lean.Name := [
  ``HigherToposTheory.coherentRealizationObjectsIso,
  ``HigherToposTheory.rightMappingSpaceStdSimplexEquiv]

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)
variable {X Y : SSet.{u}}

example : CosimplicialObject SSet.{u} :=
  LeanFormalizations.Quasicategories.rightMappingCoherentWeight R v

end

example : List Lean.Name := [
  ``LeanFormalizations.Quasicategories.rightMappingComparison_generator,
  ``LeanFormalizations.Quasicategories.rightMappingComparison_naturality]
