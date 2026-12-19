module

import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

open CategoryTheory HigherToposTheory Limits SSet
open scoped Simplicial

universe u

namespace MarkedStraighteningFormalPropertiesExamples

noncomputable section

private abbrev interval : SSet.{u} := Δ[1]
private abbrev triangle : SSet.{u} := Δ[2]
private abbrev face : interval.{u} ⟶ triangle := stdSimplex.δ (2 : Fin 3)
private abbrev base := coherentRealization.obj triangle.{u}
private abbrev probe := MarkedSSetOver.mk (MarkedSSet.sharp.obj interval.{u}) (𝟙 interval.{u})
private abbrev faceLabel := straighteningEdgeLabel ((𝟙 interval.{u}) ≫ face) (𝟙 base) (𝟙 interval.{u})

/-- The actual source-change transformation sends the joined edge of a fully
marked interval over a proper face to a mark in the changed straightening. -/
example :
    straighteningJoinedEdge ((𝟙 interval.{u}) ≫ face) (𝟙 base) (𝟙 interval.{u}) ≫
      ((MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningSourceChange face (𝟙 base)).hom.app probe) faceLabel).hom) ∈
      (((coherentMarkedStraighteningFunctor (coherentRealization.map face ≫ 𝟙 base)).obj
        probe).value faceLabel).marked :=
  (MarkedSimplicialPresheafDiagram.component
    ((coherentMarkedStraighteningSourceChange face (𝟙 base)).hom.app probe) faceLabel).map_mem
      (straighteningJoinedEdge_mem (MarkedSSet.sharp.obj interval.{u}) _ _ (Set.mem_univ _))

/-- In particular, straightening the empty marked probe is an initial marked diagram. -/
example : IsInitial ((coherentMarkedStraighteningFunctor (𝟙 base)).obj
    (⊥_ MarkedSSetOver triangle.{u})) :=
  IsInitial.isInitialObj _ _ initialIsInitial

end

end MarkedStraighteningFormalPropertiesExamples
