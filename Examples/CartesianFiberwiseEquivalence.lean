module

import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped Simplicial

namespace CartesianFiberwiseEquivalenceExamples

noncomputable section

private abbrev base := (Λ[2, (1 : Fin 3)] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev projection : base ⊗ walk ⟶ base := fst _ _
private abbrev q : base ⟶ base := 𝟙 _
private abbrev testEdge : (Δ[1] : SSet.{0}) ⟶ base := horn.ι (1 : Fin 3) 0 (by decide)
private abbrev origin : point ⟶ base := stdSimplex.δ (1 : Fin 2) ≫ testEdge

private theorem projection_cartesian : IsCartesianFibration (projection ≫ q) := by
  have h : IsRightFibration (projection ≫ q) := by
    change IsRightFibration (projection ≫ 𝟙 base)
    rw [Category.comp_id]
    intro n i hi
    exact coherentIso.rlp_cylinder_fst base _ (monomorphisms.infer_property _)
  exact ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 h).1

private theorem projection_preserves (e : (Δ[1] : SSet.{0}) ⟶ base ⊗ walk) :
    HigherToposTheory.IsCartesianEdge q (e ≫ projection) :=
  isCartesianEdge_of_isIso q _

private theorem projection_fiber (z : base _⦋0⦌) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := projection) (q := q)
      (p := projection ≫ q) rfl (SSet.const z : point ⟶ base)) := by
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply categoricalEquivalence_of_rlp_monomorphisms
  exact (monomorphisms SSet.{0}).rlp.of_isPullback (isPullback_baseChangeMap rfl _)
    (coherentIso.rlp_cylinder_fst base)

private def fiberPoint (v : walk _⦋0⦌) : point ⟶ pullback (projection ≫ q) origin :=
  pullback.lift (lift origin (SSet.const v)) (𝟙 _) (by simp [projection, q])

-- This strict fiber contains the two distinct coherent vertices over the same fixed base vertex.
example : fiberPoint coherentIso.x₀ ≠ fiberPoint coherentIso.x₁ := by
  intro h
  have hConst : (SSet.const coherentIso.x₀ : point ⟶ walk) = SSet.const coherentIso.x₁ := by
    simpa only [fiberPoint, Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]
      using congrArg (fun k ↦ k ≫ pullback.fst (projection ≫ q) origin ≫ snd base walk) h
  have hVertex := congrArg SSet.yonedaEquiv hConst
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hVertex
  exact Bool.false_ne_true (congrArg (fun v : walk _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hVertex)

-- The horn base has no quasicategory hypothesis, and the comparison also restricts to the
-- proper boundary of either edge of the horn.
example : SimplicialMap.IsCategoricalEquivalence projection ∧
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (r := projection) (q := q)
      (p := projection ≫ q) rfl ((boundary 1).ι ≫ testEdge)) :=
  ⟨categoricalEquivalence_of_cartesianFibration_vertexFibers projection q projection_cartesian
      (isCartesianFibration_of_isIso q) (fun e _ ↦ projection_preserves e) projection_fiber,
    categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers projection q
      ((boundary 1).ι ≫ testEdge) projection_cartesian (isCartesianFibration_of_isIso q)
      (fun e _ ↦ projection_preserves e) projection_fiber⟩

end

end CartesianFiberwiseEquivalenceExamples
