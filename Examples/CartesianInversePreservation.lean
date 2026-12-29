module

import HigherToposTheory.Chapter3.CartesianInversePreservation
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace CartesianInversePreservationExamples

private abbrev base := (Δ[1] : SSet.{0})
private abbrev walk := coherentIso.{0}
private noncomputable abbrev p : base ⊗ walk ⟶ base := fst _ _
private noncomputable abbrev q : walk ⊗ base ⟶ base := snd _ _

private theorem hp : IsCartesianFibration p := by
  have hRight : IsRightFibration p := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst base _ (monomorphisms.infer_property _)
  exact ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight).1

private theorem hq : IsCartesianFibration q := by
  change IsCartesianFibration (snd walk base)
  rw [← CartesianMonoidalCategory.braiding_inv_fst base walk]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _) hp

private noncomputable def exchange : Over.mk p ≅ Over.mk q :=
  Over.isoMk (β_ base walk) (CartesianMonoidalCategory.braiding_hom_snd _ _)

private noncomputable abbrev comparison := (naturalOverIso hp hq exchange).hom
private noncomputable abbrev inverseMap := exchange.inv.left

private theorem strictFibers (s : (Δ[0] : SSet.{0}) ⟶ base) :
    (mapHomotopyCategory
      (baseChangeMap (r := comparison.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w comparison)) s)).EssSurj := by
  change (mapHomotopyCategory (((Over.pullback s).map exchange.hom).left)).EssSurj
  let : (mapHomotopyCategory (((Over.pullback s).map exchange.hom).left)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  infer_instance

-- The inverse of the coordinate exchange lifts with its actual underlying map
-- and over-base equation. The standard interval is the fixed nonterminal base.
example : ∃ r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
    r.left.hom = inverseMap ∧ r.left.hom ≫ p = q := by
  let H : (base ⊗ walk) ⊗ (Δ[1] : SSet.{0}) ⟶ base ⊗ walk := fst _ _
  have hZero : SSet.ι₀ ≫ H = comparison.left.hom ≫ inverseMap :=
    (SSet.ι₀_fst _).trans
      (congrArg (fun k : Over.mk p ⟶ Over.mk p ↦ k.left) exchange.hom_inv_id).symm
  have hVertical (x : (base ⊗ walk) _⦋0⦌) :
      IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
    change IsCartesianEdge p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ fst _ _)
    rw [CartesianMonoidalCategory.lift_fst]
    exact hp.isCartesianEdge_const x
  obtain ⟨r, hr⟩ := exists_markedInverse_of_cartesianLeftInverse hp hq comparison inverseMap
    (Over.w exchange.inv) strictFibers H hZero (SSet.ι₁_fst _) hVertical
  exact ⟨r, hr, congrArg MarkedSSet.Hom.hom (Over.w r)⟩

end CartesianInversePreservationExamples
