module

import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.CoherentCylinder

/-! The original projection of the walking isomorphism cylinder over an
inner horn is a nonmonic left fibration with an explicit classifying map. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev base : SSet.{0} := Λ[2, 1]
private abbrev p : (base ⊗ coherentIso.{0}) ⟶ base := fst _ _
private abbrev L := SSet.uliftFunctor.{1, 0}

private theorem projectionLeftFibration : leftFibrations p := by
  rintro _ _ _ @⟨n, i, _⟩
  exact coherentIso.rlp_cylinder_fst base (horn (n + 1) i).ι (monomorphisms.infer_property _)

private theorem projectionNotMono : ¬ Mono p := by
  intro hp
  let v : (Δ[0] : SSet.{0}) ⟶ base :=
    stdSimplex.δ (1 : Fin 2) ≫ horn.ι (1 : Fin 3) 0 (by decide)
  let a := lift v (SSet.const coherentIso.x₀)
  let b := lift v (SSet.const coherentIso.x₁)
  have hab : a = b := (cancel_mono p).1
    ((CartesianMonoidalCategory.lift_fst _ _).trans (CartesianMonoidalCategory.lift_fst _ _).symm)
  have hz := congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ snd base coherentIso.{0})) hab
  change SSet.yonedaEquiv (a ≫ snd _ _) = SSet.yonedaEquiv (b ≫ snd _ _) at hz
  simp only [a, b, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] at hz
  exact (show WalkingIso.zero.{0} ≠ WalkingIso.one by decide)
    (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦ z.obj 0) hz)

example :
    ¬ base.Quasicategory ∧ leftFibrations p ∧ ¬ Mono p ∧
      (smallLeftFibrationComparison p).left ≫
        pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p) = L.map p ∧
      covariantHEquivalences (L.obj base) (smallLeftFibrationComparison p) ∧
      LeftFibrationCovariantZigzag (Over.mk (L.map p))
        (Over.mk (pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p))) ∧
      (smallLeftFibrationOppositeAmbientComparison p).left ≫
        pullback.snd ambientUniversalProjection.hom
          (SSet.opFunctor.map (smallLeftFibrationDiagram p) ≫ spacesOppositeToAmbient) =
        L.map (SSet.opFunctor.map p) := by
  exact ⟨not_quasicategory_horn_two_one, projectionLeftFibration, projectionNotMono,
    smallLeftFibrationComparison_over p,
    smallLeftFibrationComparison_covariantHEquivalence p projectionLeftFibration,
    smallLeftFibration_classification p projectionLeftFibration,
    (smallLeftFibrationOppositeAmbientComparison p).w⟩

end

end HigherToposTheory.Examples
