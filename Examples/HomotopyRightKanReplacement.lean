module

import HigherToposTheory.Chapter1.HomotopyRightKanReplacement

/-!
The two original cospan legs select different vertices. The original collapse
to the fibrant diagram identifies those same vertices.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.HomotopyRightKanReplacement
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyRightKanReplacement

local instance : HomotopicalAlgebra.ModelCategory SSet.{0} := kanQuillenModelCategory

private def point : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

/-- The two actual legs send the source point to different vertices, and the
same weak replacement collapses those vertices together. -/
example :
    (nerveEquiv ((endpointCospan.map WalkingCospan.Hom.inl).app (op ⦋0⦌) point) : Codiscrete Bool).as =
      false ∧
    (nerveEquiv ((endpointCospan.map WalkingCospan.Hom.inr).app (op ⦋0⦌) point) : Codiscrete Bool).as =
      true ∧
    ((endpoint false ≫ endpointCospanReplacement.hom.app WalkingCospan.one).app (op ⦋0⦌) point) =
      ((endpoint true ≫ endpointCospanReplacement.hom.app WalkingCospan.one).app (op ⦋0⦌) point) := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg Codiscrete.as (endpoint_vertex false point)
  · exact congrArg Codiscrete.as (endpoint_vertex true point)
  · exact ConcreteCategory.congr_hom
      (congr_app endpointCospanReplacement_collapses (op ⦋0⦌)) point

end HigherToposTheory.Examples.HomotopyRightKanReplacement
