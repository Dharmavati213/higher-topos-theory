module
import HigherToposTheory.Chapter5.FilteredContractible

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace FilteredContractibleImportTests

-- The nerve of a nonempty directed poset.
example (A : Type u) [PartialOrder A] [IsDirectedOrder A] [Nonempty A] :
    IsWeaklyContractible (nerve A) :=
  IsFiltered.isWeaklyContractible <|
    (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
      have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
      S.toFinite.bddAbove

-- The cone criterion applied to the point: every diagram in `Δ[0]` extends over its
-- right cone by the map to the terminal object.
example : IsWeaklyContractible (Δ[0] : SSet.{u}) :=
  isWeaklyContractible_of_extend_simplicialRightCone fun _ _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end FilteredContractibleImportTests
