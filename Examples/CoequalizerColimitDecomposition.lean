import HigherToposTheory.Chapter4.CoequalizerColimitDecomposition

/-! The quotient identifying the two endpoints of the simplicial interval. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CoequalizerColimitDecomposition
open scoped Simplicial

universe u

namespace CoequalizerColimitDecompositionExamples

private abbrev endpoint (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ i

private theorem disjoint_endpoints :
    Disjoint (Subcomplex.range (endpoint.{u} 0)) (Subcomplex.range (endpoint.{u} 1)) := by
  rw [disjoint_iff_inf_le]
  rintro ⟨⟨n⟩⟩ x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  change False
  have e := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z 0) (ha.trans hb.symm)
  have ha₀ : a 0 = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hb₀ : b 0 = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  change (0 : Fin 2).succAbove (a 0) = (1 : Fin 2).succAbove (b 0) at e
  rw [ha₀, hb₀] at e
  exact (by decide : (0 : Fin 2).succAbove (0 : Fin 1) ≠ (1 : Fin 2).succAbove 0) e

private theorem terminal_isColimit {L : SSet.{u}} (c : simplicialRightCone L ⟶ (Δ[0] : SSet.{u})) :
    IsColimitDiagram c := by
  unfold IsColimitDiagram IsInfinityColimit
  apply LeanFormalizations.Quasicategories.isInitial_iff_boundary.2
  intro n f _
  let T := SSet.stdSimplex.isTerminalObj₀.{u}
  let p := simplicialJoinInl L (Δ[0] : SSet.{u}) ≫ c
  let F := simplicialUndercategoryHomEquiv p (Δ[n + 1] : SSet.{u})
  refine ⟨F.symm ⟨T.from _, T.hom_ext _ _⟩, ?_⟩
  apply (simplicialUndercategoryHomEquiv p (∂Δ[n + 1] : SSet.{u})).injective
  exact Subtype.ext (T.hom_ext _ _)

-- The interval quotient and its constant diagram at a point have the comparison with the
-- actual parallel diagram, and both parts of the comparison lift against all boundaries.
example :
    let a := endpoint.{u} 0
    let b := endpoint.{u} 1
    let p := SSet.stdSimplex.isTerminalObj₀.{u}.from (coequalizer a b)
    ∃ (P : DiagramDecomposition.decompositionSSet (quotientDiagram a b) ⟶ (Δ[0] : SSet.{u}))
      (hp : DiagramDecomposition.prefixInclusion (quotientDiagram a b) ≫ P = p),
      trivialKanFibrations (simplicialUndercategoryChange P
        (DiagramDecomposition.prefixInclusion (quotientDiagram a b)) (𝟙 _) (by simpa using hp)) ∧
      trivialKanFibrations (simplicialUndercategoryChange P
        (DiagramDecomposition.nerveInclusion (quotientDiagram a b)) (𝟙 _) (by rw [Category.comp_id])) := by
  dsimp only
  let T := SSet.stdSimplex.isTerminalObj₀.{u}
  obtain ⟨P, hp, _, _, hr, hs, _, _⟩ := exists_coequalizer_comparison (endpoint.{u} 0)
    (endpoint.{u} 1) disjoint_endpoints (T.from _) (T.from _) (T.from _)
    (T.hom_ext _ _) (T.hom_ext _ _) (terminal_isColimit _) (terminal_isColimit _)
  exact ⟨P, hp, hr, hs⟩

end CoequalizerColimitDecompositionExamples
