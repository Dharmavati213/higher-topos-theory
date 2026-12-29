module

import HigherToposTheory

open CategoryTheory HigherToposTheory

/-! The comparison names and the unit–counit calculation are available through the Book root. -/

example : List Lean.Name := [``coherentStraighteningSourceChange,
  ``coherentStraighteningTargetChange, ``SimplicialPresheafDiagram.restrict,
  ``SimplicialPresheafDiagram.extend, ``SimplicialPresheafDiagram.extendAdjunction]

universe u

example {B D : SmallSimplicialCategory.{u}} (ψ : B ⟶ D) (F : SimplicialPresheafDiagram B) :
    (SimplicialPresheafDiagram.extend ψ).map
        ((SimplicialPresheafDiagram.extendAdjunction ψ).unit.app F) ≫
      (SimplicialPresheafDiagram.extendAdjunction ψ).counit.app
        ((SimplicialPresheafDiagram.extend ψ).obj F) = 𝟙 _ := by
  simp
