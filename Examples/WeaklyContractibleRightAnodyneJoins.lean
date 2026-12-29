module

public import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter4.Idempotents

public section

open CategoryTheory HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

/-- The boundary inclusion joined with the two-simplex is right anodyne. -/
example : IsRightAnodyne
    (simplicialJoinBifunctor.map ((SSet.boundary.{2} 1).ι ×ₘ 𝟙 (Δ[2] : SSet.{2}))) :=
  isRightAnodyne_simplicialJoin_map_of_weaklyContractible _
    (isWeaklyContractible_stdSimplex _)

/-- The comparison leaves the entire right factor of the join fixed. -/
example :
    simplicialJoinInr (∂Δ[1] : SSet.{2}) (Δ[2] : SSet.{2}) ≫
        simplicialJoinBifunctor.map ((SSet.boundary.{2} 1).ι ×ₘ 𝟙 (Δ[2] : SSet.{2})) =
      simplicialJoinInr (Δ[1] : SSet.{2}) (Δ[2] : SSet.{2}) := by
  rw [simplicialJoinInr_naturality, Category.id_comp]
