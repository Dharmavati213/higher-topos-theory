module

import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
The cone moving along the nondegenerate edge of the interval at a fixed
fiber vertex is a relative left Kan extension in the interval product.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev p : I ⊗ I ⟶ I := snd I I
private abbrev G : simplicialRightCone point ⟶ I := (simplicialJoinStdIso 0 0).hom
private abbrev e : I ⟶ I ⊗ I := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 I)
private abbrev qBar : simplicialRightCone point ⟶ I ⊗ I := G ≫ e
private abbrev q : point ⟶ I ⊗ I := simplicialRightConeDiagram.app point ≫ qBar

private theorem qBar_base : qBar ≫ p = G := by
  simp only [qBar, p, e, Category.assoc, lift_snd, Category.comp_id]

example : IsPointwiseRelativeLeftKanExtension (rightConeBaseObjects point)
    ((rightConeBaseIso point).inv ≫ q) p G qBar := by
  let : point.Quasicategory := quasicategory_stdSimplex 0
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : (I ⊗ I).Quasicategory := quasicategory_of_innerFibration p
  apply (isPointwiseRelativeLeftKanExtension_rightCone_iff p q G qBar rfl qBar_base).2
  apply (isRelativeColimitDiagram_iff_isCocartesianEdge p e).2
  apply (isCocartesianEdge_iff_shared p e).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) terminalIsTerminal) e
  rw [show e ≫ fst I I = SSet.const (stdSimplex.obj₀Equiv.symm 0) from lift_fst _ _]
  let : (⊤_ SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const (terminal.from I) _

end

end HigherToposTheory.PointwiseKanExtension.Examples
