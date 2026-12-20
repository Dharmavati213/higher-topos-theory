module

public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
# A moving apex in the comparison of colimit cones

The cone on a single vertex in the walking isomorphism moves its apex
from (0) to (1). The comparison uses that edge in its actual orientation.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev J := SSet.coherentIso.{0}

private def comparisonEdge : (Δ[1] : SSet.{0}) ⟶ J :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private def movingCone : simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ J :=
  (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ comparisonEdge

private theorem movingCone_apex :
    simplicialJoinInr Δ[0] Δ[1] ≫ movingCone = comparisonEdge := by
  dsimp only [movingCone]
  rw [← Category.assoc, simplicialJoinStdIso_inr, ← Category.assoc]
  change (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
    SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ comparisonEdge = _
  rw [← Functor.map_comp, show _ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ from by decide]
  have hId := (SSet.stdSimplex.{0} : SimplexCategory ⥤ SSet.{0}).map_id ⦋1⦌
  exact (congrArg (· ≫ comparisonEdge) hId).trans (Category.id_comp _)

private theorem colimitDiagram_walkingIso {K : SSet.{0}} (q : simplicialRightCone K ⟶ J) :
    IsColimitDiagram q := by
  change IsInfinityColimit _ _
  rw [IsInfinityColimit, LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f _
  let d := simplicialJoinInl K Δ[0] ≫ q
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι
  let j := simplicialJoinBifunctor.map (𝟙 K ×ₘ i)
  let : Mono j := simplicialJoin_map_mono (𝟙 K) i
  let fJoin := simplicialUndercategoryHomEquiv d (∂Δ[n + 1]) f
  have sq : CommSq fJoin.val j (terminal.from J) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (coherentIso.rlp_terminal_from j inferInstance).sq_hasLift sq |>.exists_lift
  have hBase : simplicialJoinInl K Δ[n + 1] ≫ l.l = d := by
    have hi : simplicialJoinInl K (∂Δ[n + 1]) ≫ j = simplicialJoinInl K Δ[n + 1] := by
      exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 K) i).trans
        (Category.id_comp _)
    rw [← hi, Category.assoc, l.fac_left]
    exact fJoin.property
  let g := (simplicialUndercategoryHomEquiv d (Δ[n + 1] : SSet.{0})).symm ⟨l.l, hBase⟩
  refine ⟨g, (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext ?_)⟩
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  exact l.fac_left

/-- The comparison on the actual apex is the walking isomorphism and its
endpoints are distinct. The comparison transports the colimit property to
the final cone. -/
private theorem universalColimitLocalization_movingApex :
    let q := movingCone
    (simplicialJoinInr (Δ[0] : SSet.{0}) Δ[1] ≫ q = comparisonEdge) ∧
      (stdSimplex.δ 1 ≫ simplicialJoinInr Δ[0] Δ[1] ≫ q ≠
        stdSimplex.δ 0 ≫ simplicialJoinInr Δ[0] Δ[1] ≫ q) ∧
      (simplicialJoinInl Δ[0] Δ[0] ≫ joinIntervalConeInclusion Δ[0] 0 ≫ q =
        simplicialJoinInl Δ[0] Δ[0] ≫ joinIntervalConeInclusion Δ[0] 1 ≫ q) ∧
      IsColimitDiagram (joinIntervalConeInclusion Δ[0] 1 ≫ q) := by
  let : J.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      SSet.coherentIso.rlp_terminal_from)
  let q := movingCone
  refine ⟨movingCone_apex, ?_, ?_, ?_⟩
  · intro h
    have hPoints := congrArg (fun t : (Δ[0] : SSet.{0}) ⟶ J ↦ SSet.yonedaEquiv t) h
    rw [movingCone_apex, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hPoints
    rw [comparisonEdge, Equiv.apply_symm_apply] at hPoints
    exact coherentIso_x₀_ne_x₁ (coherentIso.hom.src_eq.symm.trans
      (hPoints.trans coherentIso.hom.tgt_eq))
  · rw [← Category.assoc, ← Category.assoc, joinIntervalConeInclusion_base,
      joinIntervalConeInclusion_base]
  · have hApex : IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[1] ≫ q)))) := by
      rw [movingCone_apex, comparisonEdge, Equiv.apply_symm_apply]
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      exact ⟨coherentIso.invStructHom.ofEq rfl⟩
    exact (colimitCones_iff_of_apexEquivalence q hApex).1
      (colimitDiagram_walkingIso (joinIntervalConeInclusion Δ[0] 0 ≫ q))

end

end HigherToposTheory.Examples
