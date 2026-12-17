module
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma

/-! The walking coherent isomorphism lifts against every monomorphism over the point. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma coherentIso.{u})) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_of_rlp _ coherentIso.rlp_terminal_from
