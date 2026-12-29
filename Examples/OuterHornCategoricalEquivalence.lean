module

import HigherToposTheory.Chapter2.OuterHornCategoricalEquivalence
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-! The prescribed horn starts at the vertex omitted by the source inclusion into the
walking isomorphism. The filler preserves that nonconstant horn and its prescribed base. -/

open CategoryTheory Opposite SSet
open HigherToposTheory (firstOuterHornBaseBoundary firstOuterHornBaseBoundary_ι
  firstOuterHornInitialEdge firstOuterHornInitialEdge_ι
  exists_firstOuterHornExtension_of_categoricalEquivalence)
open scoped Simplicial

noncomputable section

private abbrev p : (Δ[0] : SSet.{0}) ⟶ coherentIso := coherentIso.sourceInclusion

private abbrev invEdge : (Δ[1] : SSet.{0}) ⟶ coherentIso :=
  SSet.yonedaEquiv.symm coherentIso.inv.edge

private abbrev targetTriangle : (Δ[2] : SSet.{0}) ⟶ coherentIso :=
  stdSimplex.σ (1 : Fin 2) ≫ invEdge

private abbrev h₀ : (Λ[2, 0] : SSet.{0}) ⟶ coherentIso := (horn 2 0).ι ≫ targetTriangle

private abbrev f₀ : (∂Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem triangle_base :
    stdSimplex.δ (0 : Fin 3) ≫ targetTriangle =
      (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{0}) ⟶ Δ[0]) ≫ p := by
  have face : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) ≫
      stdSimplex.σ (1 : Fin 2) =
      (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{0}) ⟶ Δ[0]) ≫ stdSimplex.δ (0 : Fin 2) := by
    change stdSimplex.map (SimplexCategory.δ _) ≫ stdSimplex.map (SimplexCategory.σ _) =
      stdSimplex.map (SimplexCategory.σ _) ≫ stdSimplex.map (SimplexCategory.δ _)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    decide
  have target : stdSimplex.δ (0 : Fin 2) ≫ invEdge = p :=
    coherentIso.inv.δ_zero_yonedaEquiv_symm.trans
      ((SSet.yonedaEquiv_symm_zero coherentIso.x₀).trans coherentIso.sourceInclusion_eq_const.symm)
  change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ invEdge = _
  rw [← Category.assoc, face, Category.assoc, target]

private theorem initial_edge : firstOuterHornInitialEdge 0 ≫ h₀ = invEdge := by
  have first : SimplexCategory.mkOfLe (0 : Fin 3) 1 (Fin.zero_le _) =
      SimplexCategory.δ (2 : Fin 3) := by decide
  have face : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) ≫
      stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
    change stdSimplex.map (SimplexCategory.δ _) ≫ stdSimplex.map (SimplexCategory.σ _) = 𝟙 _
    have idFace : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      decide
    rw [← Functor.map_comp, idFace]
    exact stdSimplex.map_id _
  change firstOuterHornInitialEdge 0 ≫ (horn 2 0).ι ≫ targetTriangle = invEdge
  rw [← Category.assoc, firstOuterHornInitialEdge_ι, first]
  change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ invEdge = invEdge
  rw [← Category.assoc, face, Category.id_comp]

example :
    ∃ (f : (Δ[1] : SSet.{0}) ⟶ Δ[0]) (h : (Δ[2] : SSet.{0}) ⟶ coherentIso),
      stdSimplex.δ (0 : Fin 3) ≫ h = f ≫ p ∧ (boundary 1).ι ≫ f = f₀ ∧
      (horn 2 0).ι ≫ h = h₀ ∧
      ∀ x : (Δ[0] : SSet.{0}) ⟶ Δ[0],
        stdSimplex.δ (1 : Fin 2) ≫ firstOuterHornInitialEdge 0 ≫ (horn 2 0).ι ≫ h ≠ x ≫ p := by
  let : Quasicategory (Δ[0] : SSet.{0}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.of_isIso _⟩
  let : Quasicategory coherentIso.{0} := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have hp : HigherToposTheory.SimplicialMap.IsCategoricalEquivalence p :=
    .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion
  have w : firstOuterHornBaseBoundary 1 ≫ h₀ = f₀ ≫ p := by
    change firstOuterHornBaseBoundary 1 ≫ (horn 2 0).ι ≫ targetTriangle = _
    rw [← Category.assoc, firstOuterHornBaseBoundary_ι, Category.assoc, triangle_base,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext ((boundary 1).ι ≫ stdSimplex.σ 0) f₀]
  have he : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ h₀)))) := by
    rw [initial_edge]
    apply (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
    exact ⟨coherentIso.invStructHom.invStructInv.ofEq (Equiv.apply_symm_apply _ _).symm⟩
  obtain ⟨f, h, hFace, hBoundary, hHorn⟩ :=
    exists_firstOuterHornExtension_of_categoricalEquivalence 0 p hp f₀ h₀ w he
  refine ⟨f, h, hFace, hBoundary, hHorn, ?_⟩
  intro x hx
  rw [hHorn, initial_edge, coherentIso.inv.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, show p = SSet.const coherentIso.x₀ from
      coherentIso.sourceInclusion_eq_const, SSet.comp_const] at hx
  have hVertex := congrArg (fun z : (Δ[0] : SSet.{0}) ⟶ coherentIso ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv z).obj 0)) hx
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hVertex
  exact Bool.false_ne_true hVertex.symm
