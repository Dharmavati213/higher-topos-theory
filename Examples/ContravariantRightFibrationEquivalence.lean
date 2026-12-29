module

import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace ContravariantRightFibrationEquivalenceExamples

noncomputable section

private abbrev B := (Λ[2, 1] : SSet.{0})
private abbrev K := coherentIso.{0}
private abbrev projection : B ⊗ K ⟶ B := fst B K
private abbrev target : Over B := Over.mk (𝟙 B)
private def comparison : Over.mk projection ⟶ target := Over.homMk projection (Category.comp_id _)

-- Every strict fiber of this projection is contractible. The two vertices of
-- the walking isomorphism give distinct lifts of a vertex of the inner horn.
example : contravariantHEquivalences B comparison ∧ ¬ Mono projection ∧ ¬ B.Quasicategory := by
  let liftEndpoint (x : K _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ B ⊗ K :=
    lift (SSet.const (innerHornTwoOneVertex 0)) (SSet.const x)
  have hp : (monomorphisms SSet.{0}).rlp projection := coherentIso.rlp_cylinder_fst B
  refine ⟨contravariantHEquivalences_of_rightFibrationPointwiseEquivalence comparison ?_ ?_ ?_,
    ?_, not_quasicategory_horn_two_one⟩
  · rintro _ _ _ ⟨_, _⟩
    exact hp _ inferInstance
  · intro X Y j _
    change HasLiftingProperty j (𝟙 B)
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
    have hs := congrArg (· ≫ CartesianMonoidalCategory.snd B K) hc
    simpa only [liftEndpoint, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs

-- The same trivial Kan projection passes the printed contravariant test over
-- the inner horn, so the converse applies to its original strict fibers.
example : RightFibrationPointwiseEquivalence comparison ∧ ¬ B.Quasicategory := by
  have ht : (monomorphisms SSet.{0}).rlp comparison.left := coherentIso.rlp_cylinder_fst B
  have hSource : rightFibrations (Over.mk projection).hom := by
    rintro _ _ _ ⟨_, _⟩
    exact ht _ inferInstance
  have hTarget : rightFibrations target.hom := by
    intro X Y j _
    change HasLiftingProperty j (𝟙 B)
    infer_instance
  exact ⟨(contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence
    comparison hSource hTarget).1 (contravariantHEquivalences_of_rlp_monomorphisms comparison ht),
    not_quasicategory_horn_two_one⟩

end

end ContravariantRightFibrationEquivalenceExamples
