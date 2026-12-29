module

import HigherToposTheory.Chapter4.FatConeCartesianEdges
import HigherToposTheory.Chapter2.Bifibrations

open CategoryTheory MonoidalCategory SSet CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev pt : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private def diagonal : I ⟶ fatJoin I Δ[0] :=
  lift (lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I)) (𝟙 I) ≫ fatJoinCylinder I Δ[0]

private def comparison : fatJoin I Δ[0] ⟶ I ⊗ I :=
  lift (SSet.const pt) (fatJoinProjection I Δ[0])

/-- The cylinder diagonal gives a Cartesian lift of the nonidentity interval edge for
the projection with interval fibre. -/
example :
    IsCartesianEdge (snd I I) (diagonal ≫ comparison) ∧
      diagonal ≫ comparison ≫ snd I I = 𝟙 I := by
  have hb : IsBifibration (𝟙 (I ⊗ I)) :=
    ⟨⟨innerFibrations.of_isIso _⟩, fun _ _ _ _ _ ↦ inferInstance,
      fun _ _ _ _ _ ↦ inferInstance⟩
  let : InnerFibration (snd I I) := by
    simpa only [Category.id_comp] using hb.isCartesianFibration_snd.1
  refine ⟨fatCone_cartesianEdges_of_radial (snd I I) comparison (fun v ↦ ?_) diagonal, ?_⟩
  · have hs := hb.isCartesianEdge_snd_iff (fatConeRadialEdge v ≫ comparison)
    rw [Category.id_comp] at hs
    apply hs.2
    rw [Category.assoc, comparison, Category.id_comp, lift_fst, SSet.comp_const]
    refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨(Edge.InvStruct.invStructId pt).ofEq ?_⟩
    rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  · rw [comparison, lift_snd, diagonal, Category.assoc, fatJoinCylinder_projection, lift_snd]

end

end HigherToposTheory.Examples
