module

import all HigherToposTheory.Chapter5.AdjointKanExtension
import all HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LeftKanExtension PointwiseKanExtension MixedSliceCartesian

set_option backward.isDefEq.respectTransparency false in
/-- The original Cartesian edge into a vertex over one computes its actual
comma colimit when the extended diagram sends that edge to an identity. -/
theorem isLeftKanFromZeroFiber_of_cartesianConst {Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    (p : Q ⟶ Δ[1]) (G : Q ⟶ D)
    (h : ∀ z : Q _⦋0⦌, ¬ zeroVertices p (SSet.HomotopyCategory.mk z) →
      ∃ (e : (Δ[1] : SSet.{u}) ⟶ Q) (w : D _⦋0⦌),
        e ≫ p = 𝟙 _ ∧ edgeTarget e = SSet.yonedaEquiv.symm z ∧
        IsCartesianEdge p e ∧ e ≫ G = SSet.const w) :
    IsLeftKanFromZeroFiber p G := by
  intro z
  by_cases hz : zeroVertices p (SSet.HomotopyCategory.mk z)
  · let T := (⊤_ SSet.{u})
    let : T.Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    have hz' : zeroVertices p (vertexAt z 0) := by
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      simpa only [vertexAt, hid, op_id, Q.map_id, ConcreteCategory.id_apply] using hz
    have he := isRelativeColimitDiagram_inducedCommaCone_of_included (P := zeroVertices p)
      (p := terminal.from D) G z hz'
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at he
    have he' := (isColimitDiagram_restrict_iff (isCofinal_of_isIso (zeroFiberCommaIso p z).hom)
      (inducedCommaCone (zeroVertices p) G z)).1 he
    rw [zeroFiberCommaIso_evaluation] at he'
    exact he'
  · obtain ⟨e, w, he, hz, hc, hG⟩ := h z hz
    change IsColimitDiagram (linkEvaluation (zeroFiberInclusion p) (SSet.yonedaEquiv.symm z) ≫ G)
    rw [← hz]
    exact isColimit_linkEvaluation_of_cartesian_const p e he hc G w hG

end
end HigherToposTheory
