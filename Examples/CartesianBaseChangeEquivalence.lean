module

import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private noncomputable abbrev projection :
    (coherentIso.{0} ⊗ coherentIso.{0} : SSet.{0}) ⟶ coherentIso.{0} :=
  fst _ _

-- Restrict the Cartesian cylinder projection along the inclusion of the first
-- endpoint. Its pullback projects by a categorical equivalence even though it
-- has no vertex over a pair whose first coordinate is the other endpoint.
example :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst projection coherentIso.sourceInclusion.{0}) ∧
      ¬ Function.Surjective ((pullback.fst projection coherentIso.sourceInclusion.{0}).app (op ⦋0⦌)) := by
  let : coherentIso.{0}.Quasicategory :=
    inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : KanComplex (Δ[0] : SSet.{0}) := kanComplex_standardPoint
  have hRight : HigherToposTheory.IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hRight).1
  refine ⟨isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart
    (.of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion), ?_⟩
  intro surjective
  let target := lift (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0})
    (SSet.const coherentIso.x₀)
  obtain ⟨vertex, hVertex⟩ := surjective (yonedaEquiv target)
  have hPoint : (SSet.const vertex : (Δ[0] : SSet.{0}) ⟶ pullback projection
      coherentIso.sourceInclusion.{0}) ≫ pullback.fst _ _ = target := by
    apply SSet.yonedaEquiv.injective
    rwa [yonedaEquiv_comp, yonedaEquiv_const]
  have hBase : (SSet.const vertex : (Δ[0] : SSet.{0}) ⟶ pullback projection
      coherentIso.sourceInclusion.{0}) ≫ pullback.snd _ _ ≫ coherentIso.sourceInclusion.{0} =
      SSet.const coherentIso.x₁ := by
    rw [← pullback.condition, ← Category.assoc, hPoint, CartesianMonoidalCategory.lift_fst]
  let toPoint := (SSet.const vertex : (Δ[0] : SSet.{0}) ⟶ pullback projection
    coherentIso.sourceInclusion.{0}) ≫ pullback.snd projection coherentIso.sourceInclusion
  have atSource : toPoint ≫ coherentIso.sourceInclusion = SSet.const coherentIso.x₀ :=
    (congrArg (toPoint ≫ ·) coherentIso.sourceInclusion_eq_const).trans (SSet.comp_const _ _)
  have hEndpoints := congrArg (fun f ↦ SSet.yonedaEquiv f)
    (atSource.symm.trans ((Category.assoc _ _ _).trans hBase))
  simp only [yonedaEquiv_const] at hEndpoints
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) hEndpoints)
