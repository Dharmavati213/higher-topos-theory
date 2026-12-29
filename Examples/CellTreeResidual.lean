module

import HigherToposTheory.Chapter1.CellTreeResidual
import all Examples.CellTreeSaturation

/-! In the two-branch tree, the left branch becomes the root and the right
branch is still a genuine cell attachment. -/

open CategoryTheory Limits HigherToposTheory

namespace CellTreeResidualExample

open CellTreeExample

local instance : HasColimitsOfSize.{0,0} (Set Bool) where
  has_colimits_of_shape _ := {
    has_colimit F := (Preorder.hasColimit_iff_hasLUB F).2
      ⟨sSup (Set.range F.obj), isLUB_sSup _⟩
  }

private def remaining : ↥(lowerᶜ) :=
  ⟨.right, by simp [lower]⟩

/-- The residual attachment still uses the right branch's original generator. -/
example : (tree.residual lower_isLowerSet).cell remaining = tree.cell .right := rfl

/-- The right color lies in the residual vertex and outside its latching
object, so the actual residual attachment is noninvertible. -/
example :
    ¬ IsIso (CellTree.latchingMap (tree.residual lower_isLowerSet).diagram remaining).right := by
  intro hi
  let E : Set Vertex := lower ∪ Set.Iio Vertex.right
  let P : Set Vertex := CellTree.residualStage lower Vertex.right
  let c : Cocone (CellTree.restrict tree.diagram E) :=
    { pt := object .left
      ι.app b := by
        have hb : b.val = Vertex.left := by
          rcases b.property with hb | hb
          · exact Set.mem_singleton_iff.mp hb
          · change b.val < Vertex.right at hb
            have hle : b.val ≤ Vertex.right := hb.le
            have heq : b.val = Vertex.right := hle
            exact (hb.ne heq).elim
        exact eqToHom (congrArg object hb)
      ι.naturality _ _ _ := by
        apply Under.UnderMorphism.ext
        exact Subsingleton.elim _ _ }
  let topPoint : P := ⟨Vertex.right, Or.inr (Set.mem_Iic.mpr (le_refl Vertex.right))⟩
  let undo := @inv _ _ _ _ (CellTree.latchingMap (tree.residual lower_isLowerSet).diagram remaining).right hi
  let f := (colimit.ι (CellTree.restrict tree.diagram P) topPoint).right ≫ undo ≫
    (CellTree.residualLatchingIso tree.diagram lower_isLowerSet remaining).hom.right ≫
    (colimit.desc _ c).right
  have hf : ({true} : Set Bool) ⊆ {false} := leOfHom f
  have hc := hf (show true ∈ ({true} : Set Bool) by simp)
  simp at hc

end CellTreeResidualExample
