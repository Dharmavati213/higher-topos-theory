module

public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport

import LeanFormalizations.Quasicategories.CocartesianComposition

/-! The strict fibers of the identity of the standard edge are points.
The example transports a relative colimit across its nonconstant edge. -/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

universe u

open RelativeColimitEdgeTransport

abbrev edgeIdentity : (Δ[1] : SSet.{u}) ⟶ Δ[1] := 𝟙 _

abbrev edgeSource : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private theorem locallyCocartesianIdentityEdge : IsLocallyCocartesianFibration edgeIdentity.{u} := by
  refine ⟨(innerFibration_iff _).2 (innerFibrations.of_isIso _), ?_⟩
  intro e
  exact (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso (pullback.snd edgeIdentity e))

def pointConeAtSource : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ pullback edgeIdentity edgeSource :=
  stdSimplex.isTerminalObj₀.from _ ≫ pullback.lift edgeSource (𝟙 (Δ[0] : SSet.{u})) (by simp)

private theorem pointConeAtSource_isRelativeColimit :
    IsRelativeColimitDiagram edgeIdentity.{u}
      (pointConeAtSource.{u} ≫ pullback.fst edgeIdentity.{u} edgeSource.{u}) := by
  have h := (isRelativeColimitDiagram_iff_isCocartesianEdge edgeIdentity
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ edgeSource)).2
    (isCartesianEdge_of_isIso _ _)
  convert h using 1
  simp only [pointConeAtSource, Category.assoc, pullback.lift_fst]
  rw [← Category.assoc]
  exact congrArg (· ≫ edgeSource) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The actual nonconstant edge admits a transport, and every such transport
of the relative colimit is a colimit in the strict target fiber. -/
theorem nonconstantEdge_transportRelativeColimit :
    Nonempty (Transport edgeIdentity.{u} edgeIdentity
      (sourceDiagramOfEdge edgeIdentity pointConeAtSource (Category.comp_id edgeSource))) ∧
      ∀ t : Transport edgeIdentity.{u} edgeIdentity
        (sourceDiagramOfEdge edgeIdentity pointConeAtSource (Category.comp_id edgeSource)),
        IsColimitDiagram t.diagram := by
  let h := isRelativeColimitDiagram_iff_isColimitDiagram_transport
    locallyCocartesianIdentityEdge pointConeAtSource.{u}
  exact ⟨nonempty_transport locallyCocartesianIdentityEdge _ _,
    h.1 pointConeAtSource_isRelativeColimit edgeIdentity (Category.comp_id edgeSource)⟩

/-- All strict target fibers of the identity are terminal, so the
transported cones give a second test for the specified relative colimit. -/
theorem pointConeAtSource_isRelativeColimit_byTransport :
    IsRelativeColimitDiagram edgeIdentity.{u}
      (pointConeAtSource.{u} ≫ pullback.fst edgeIdentity.{u} edgeSource.{u}) := by
  apply (isRelativeColimitDiagram_iff_isColimitDiagram_pushforward locallyCocartesianIdentityEdge
    pointConeAtSource).2
  intro e he t
  let p := pullback.snd edgeIdentity (stdSimplex.δ (0 : Fin 2) ≫ e)
  have hp : trivialKanFibrations p := trivialKanFibrations.of_isIso _
  rw [← isRelativeColimitDiagram_stdSimplexZero_iff]
  refine isRelativeColimitDiagram_of_trivialKanFibrations ?_ (sourceDiagramOfEdge edgeIdentity pointConeAtSource he ≫ t.diagram)
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from (endpointFiber edgeIdentity e 0)) p]
  exact hp

end

end HigherToposTheory.Examples
