module

public import HigherToposTheory.Chapter2.LeftMappingSpaces
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Full faithfulness and strict point fibers

The point case of [HTT Lemma 2.4.5.1, April 2017, pp. 134–135](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=152)
uses the left mapping-space map of the actual ambient change. The shared
comparison with right mapping spaces transfers the full-faithfulness
criterion of HTT Definition 1.2.10.1 to this map.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialMap

/-- Full faithfulness is detected by the maps of left mapping spaces used by the strict point
fibers. The comparison keeps the same ordered pair of vertices. -/
theorem isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (q : C ⟶ D) :
    IsFullyFaithful q ↔ ∀ a x : C _⦋0⦌,
      HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q a x) := by
  rw [isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  refine forall₂_congr fun a x ↦ ?_
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
  exact (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap q a x).symm

end HigherToposTheory.SimplicialMap
