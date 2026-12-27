module

import HigherToposTheory.Chapter5.DiagramLinks
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction

/-! Universal arrows over the walking arrow. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

namespace Examples.DiagramLinks

/-- The family lies over the whole walking arrow, including its nonidentity edge. -/
theorem exists_universalArrowFamily_walkingArrow :
    let I : SSet.{0} := Δ[1]
    ∃ k : I ⟶ arrowsFrom (𝟙 I), k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I ∧
      ∀ a : I _⦋0⦌, IsFiberFinal (arrowsFromTarget (𝟙 I)) (k.app (op ⦋0⦌) a) := by
  let I : SSet.{0} := Δ[1]
  let : I.Quasicategory := quasicategory_stdSimplex 1
  apply exists_arrowFamily_of_finalRelativeLinks (𝟙 I) (𝟙 I)
  intro a
  let y : (Δ[0] : SSet.{0}) ⟶ I := SSet.const a
  obtain ⟨_, z, hz⟩ := isRepresentableRightFibration_pointOvercategory a
  exact ⟨_, hz.map_iso (asIso (pullback.fst (simplicialOvercategoryProjection y) (𝟙 I))).symm⟩

end Examples.DiagramLinks
