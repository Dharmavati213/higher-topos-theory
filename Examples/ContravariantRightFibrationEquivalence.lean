module

import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace ContravariantRightFibrationEquivalenceExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := coherentIso.{0}
private abbrev projection : I ⊗ K ⟶ I := fst I K
private abbrev target : Over I := Over.mk (𝟙 I)
private def comparison : Over.mk projection ⟶ target := Over.homMk projection (Category.comp_id _)

-- Every strict fiber of this projection is contractible. The two vertices of
-- the walking isomorphism give distinct lifts of either interval endpoint.
example : contravariantHEquivalences I comparison ∧ ¬ Mono projection := by
  let liftEndpoint (x : K _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ I ⊗ K :=
    lift (stdSimplex.δ (1 : Fin 2)) (SSet.const x)
  have hp : (monomorphisms SSet.{0}).rlp projection := coherentIso.rlp_cylinder_fst I
  refine ⟨contravariantHEquivalences_of_rightFibrationPointwiseEquivalence comparison ?_ ?_ ?_, ?_⟩
  · rintro _ _ _ ⟨_, _⟩
    exact hp _ inferInstance
  · intro A B j hj
    change HasLiftingProperty j (𝟙 I)
    infer_instance
  · intro v
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    exact (monomorphisms SSet.{0}).rlp.of_isPullback
      (isPullback_vertexFiberMap _ _ _ comparison.w v) hp
  · intro h
    let : Mono projection := h
    have hc : liftEndpoint coherentIso.x₀ = liftEndpoint coherentIso.x₁ := by
      apply (cancel_mono projection).1
      simp [liftEndpoint, projection]
    apply coherentIso_x₀_ne_x₁
    have hs := congrArg (· ≫ CartesianMonoidalCategory.snd I K) hc
    simpa only [liftEndpoint, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs

end

end ContravariantRightFibrationEquivalenceExamples
