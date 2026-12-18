module

import HigherToposTheory.Chapter2.BifibrationBaseChangeEquivalence
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev base : SSet.{0} := (Δ[1] : SSet.{0}) ⊗ coherentIso.{0}

private noncomputable abbrev projection : (base ⊗ coherentIso.{0}) ⟶ base := fst _ _

private noncomputable abbrev firstFactor :
    (nerve (ULift.{0} (Fin 2)) : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
  (stdSimplex.isoNerve.{0} 1).inv

private noncomputable abbrev changeOfBase : ((nerve (ULift.{0} (Fin 2)) : SSet.{0}) ⊗ (Δ[0] : SSet.{0})) ⟶ base :=
  firstFactor ⊗ₘ coherentIso.sourceInclusion.{0}

-- The change of the second factor omits the opposite endpoint on vertices.
example : SimplicialMap.IsCategoricalEquivalence (pullback.fst projection changeOfBase) ∧
    ¬ Function.Surjective ((pullback.fst projection changeOfBase).app (op ⦋0⦌)) := by
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : KanComplex (Δ[0] : SSet.{0}) := kanComplex_standardPoint
  have hLift := coherentIso.rlp_cylinder_fst base
  have hInner : InnerFibration projection := by
    constructor
    intro _ _ _ hi
    exact hLift _ (innerHornInclusions_le_monomorphisms _ hi)
  have hp : IsBifibration projection := by
    refine ⟨hInner, fun n a b sq _ ↦ ?_, fun n a b sq _ ↦ ?_⟩
    · have := hLift (horn (n + 1) 0).ι (monomorphisms.infer_property _)
      infer_instance
    · have := hLift (horn (n + 1) (Fin.last (n + 1))).ι (monomorphisms.infer_property _)
      infer_instance
  refine ⟨hp.isCategoricalEquivalence_pullback_fst_of_isIso_fst firstFactor
    (.of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion), ?_⟩
  let z : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let target := lift (lift (SSet.const z : (Δ[0] : SSet.{0}) ⟶ _) (SSet.const coherentIso.x₁))
    (SSet.const coherentIso.x₀)
  intro hSurjective
  obtain ⟨vertex, hVertex⟩ := hSurjective (SSet.yonedaEquiv target)
  let point : (Δ[0] : SSet.{0}) ⟶ pullback projection changeOfBase := SSet.const vertex
  have hPoint : point ≫ pullback.fst projection changeOfBase = target := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact hVertex
  let toPoint := point ≫ pullback.snd projection changeOfBase ≫ snd (nerve (ULift.{0} (Fin 2)) : SSet.{0}) (Δ[0] : SSet.{0})
  have hProjection : changeOfBase ≫ snd (Δ[1] : SSet.{0}) coherentIso.{0} =
      snd (nerve (ULift.{0} (Fin 2)) : SSet.{0}) (Δ[0] : SSet.{0}) ≫ coherentIso.sourceInclusion.{0} :=
    CartesianMonoidalCategory.tensorHom_snd _ _
  have hTarget : toPoint ≫ coherentIso.sourceInclusion.{0} = SSet.const coherentIso.x₁ := by
    dsimp only [toPoint]
    rw [Category.assoc, Category.assoc, ← hProjection, ← pullback.condition_assoc,
      ← Category.assoc, hPoint]
    simp [target]
  have hSource : toPoint ≫ coherentIso.sourceInclusion.{0} = SSet.const coherentIso.x₀ := by
    rw [coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  have hEndpoints := congrArg (fun f ↦ SSet.yonedaEquiv f) (hSource.symm.trans hTarget)
  simp only [SSet.yonedaEquiv_const] at hEndpoints
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) hEndpoints)

-- Both base maps are categorical equivalences omitting a vertex. The
-- bifibration is a product projection with the walking isomorphism as fiber.
example : ¬ IsIso coherentIso.sourceInclusion.{0} ∧
    SimplicialMap.IsCategoricalEquivalence
      (pullback.fst (fst (coherentIso.{0} ⊗ coherentIso.{0}) coherentIso.{0})
        (coherentIso.sourceInclusion.{0} ⊗ₘ coherentIso.sourceInclusion.{0})) := by
  let : coherentIso.{0}.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let B := coherentIso.{0} ⊗ coherentIso.{0}
  let p := fst B coherentIso.{0}
  have hLift := coherentIso.rlp_cylinder_fst B
  have hp : IsBifibration p := by
    refine ⟨⟨fun _ _ i hi ↦ hLift i (innerHornInclusions_le_monomorphisms i hi)⟩,
      fun n a b sq _ ↦ ?_, fun n a b sq _ ↦ ?_⟩
    · have := hLift (horn (n + 1) 0).ι (monomorphisms.infer_property _)
      infer_instance
    · have := hLift (horn (n + 1) (Fin.last (n + 1))).ι (monomorphisms.infer_property _)
      infer_instance
  have hEq : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} :=
    .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion
  refine ⟨fun hIso ↦ ?_, hp.isCategoricalEquivalence_pullback_fst hEq hEq⟩
  let := hIso
  have hSurj := (isIso_iff_bijective (coherentIso.sourceInclusion.{0}.app (op ⦋0⦌))).1 inferInstance
  obtain ⟨v, hv⟩ := hSurj.surjective coherentIso.x₁
  rw [coherentIso.sourceInclusion_eq_const] at hv
  exact coherentIso_x₀_ne_x₁ hv
