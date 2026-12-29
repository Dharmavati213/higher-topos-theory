module

public import HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
public import HigherToposTheory.Chapter6.EtaleRepresentabilityClassifier
public import HigherToposTheory.Chapter6.LTopRTopDuality

import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopEdges
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Coherent slice classifier bridge (`6.3.5.10 → 6.3.5.25`)

This module bridges HTT Remark `6.3.5.10` (`#4991`, full faithfulness of
`EtaleSliceFunctor.etaleSliceFunctor`) into the coherent étale slice classifier and transport
machinery of `EtaleRepresentabilityClassifier` and `EtaleRepresentabilityAssembly` toward
[HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed pp. 630–631).

## Main results

1. **Dual of HTT Lemma 6.1.1.1 (`arrowEndpoint C 0` coCartesian edges = pushout squares)**:
   - `innerFibration_arrowEndpoint_zero`: source evaluation `Fun(Δ¹, C) ⟶ C` is an inner
     fibration for any quasicategory `C`.
   - `isCocartesianEdge_arrowSource_iff_isPushoutSquare` and
     `isCocartesianEdge_arrowSource_iff_isPushoutSquare_braiding`: in any quasicategory `C`, an
     edge `F : Δ¹ ⟶ Fun(Δ¹, C)` is `arrowEndpoint C 0`-coCartesian if and only if its uncurried
     square `uncurry F : Δ¹ ⊗ Δ¹ ⟶ C` (equivalently `(β_ Δ¹ Δ¹).hom ≫ uncurry F`) is a pushout
     square in `C`.

2. **Unconditional coCartesian fibration `lTopEtaleArrowsSource : Fun^{ét}(Δ¹, LTop) ⟶ LTop`**:
   - `isCocartesianFibration_lTopEtaleArrowsSource`: `lTopEtaleArrowsSource.{u}` is unconditionally
     a coCartesian fibration, proved by lifting arbitrary étale edges via
     `EtaleSliceFibration.exists_sliceEquivalence_of_isEtale`,
     `LTopSlicePushouts.exists_isPushoutSquare_lTop_slice` (HTT Remark 6.3.5.8), and corner
     replacement (`IsSquareWithSides.exists_replace_corner`).
   - `isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare` and
     `isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare_braiding`: an edge `e` of
     `lTopEtaleArrows.{u}` is `lTopEtaleArrowsSource`-coCartesian if and only if its uncurried
     square in `LTop.{u}` is a pushout square.
   - `isCocartesianEdge_of_exists_pushoutSquare_lTopEtaleArrows`: every pushout-square edge
     produced by `EtaleRepresentabilityClassifier.exists_pushoutSquare_lTopEtaleArrows` is
     `lTopEtaleArrowsSource`-coCartesian.

3. **Strict fiber identification `(LTop^{ét})_{X/} ≃ (Fun^{ét}(Δ¹, LTop))_X` and `#4991` fiber
   equivalence `Xᵒᵖ ≃ (Fun^{ét}(Δ¹, LTop))_X`**:
   - `etaleUndercategoryToEtaleArrowsFiber` and
     `categoricalEquivalences_etaleUndercategoryToEtaleArrowsFiber`: unconditionally identifies the
     undercategory `(LTop^{ét})_{X/}` with the strict fiber
     `pullback lTopEtaleArrowsSource.{u} (SSet.const (lTopVertex (LTopStrict.of hX)))` strictly
     over target evaluation.
   - `sliceOpToEtaleArrowsFiber` and `categoricalEquivalences_sliceOpToEtaleArrowsFiber`: from
     `#4991`'s full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor hX`, identifies every
     strict vertex fiber of `lTopEtaleArrowsSource.{u}` with `(sliceBase X)ᵒᵖ`.
   - `isEssentiallySmallQuasicategory_lTopEtaleArrowsSource_fiber` and
     `exists_classifiesLargeCocartesianFibration_lTopEtaleArrowsSource`: given global `#4991` full
     faithfulness, `lTopEtaleArrowsSource.{u}` has essentially `(u + 1)`-small fibers and is
     classified as a large coCartesian fibration over `LTop.{u}` by a global functor
     `LTop.{u} ⟶ largeCatInfinity.{u}`.

4. **Global `CoherentSliceClassifier.{u}` and wiring into `EtaleRepresentabilityClassifier` +
   `EtaleRepresentabilityAssembly`**:
   - `canonicalCoherentSliceClassifier`: unconditional global inhabitant of
     `CoherentSliceClassifier.{u}` discharging `IsCocartesianFibration lTopEtaleArrowsSource.{u}`.
   - `categoricalEquivalences_comparison_of_coherentSliceClassifier`: discharges the `hE`
     hypothesis of `CoherentSliceClassifier.categoricalEquivalences_comparison`.
   - `coherentSliceClassifier_of_sliceFactoring`: constructs a `CoherentSliceClassifier.{u}` (and
     deduces `SSet.categoricalEquivalences T`) for any candidate total coCartesian family whose
     coCartesian edges map to pushout squares in `LTop.{u}` and whose strict vertex fibers factor
     through `EtaleSliceFunctor.etaleSliceFunctor`, using only `#4991`'s full faithfulness.
   - `etaleRepresentability_bridge_summary` and `etaleRepresentability_bridge_summary_of_classifier`:
     wire directly into `EtaleRepresentabilityAssembly.etaleRepresentability_classifier_and_transport_summary`,
     discharging both `C : CoherentSliceClassifier.{u}` and
     `hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}` so only `#4991`'s full faithfulness
     and the chosen-lift prism data remain.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleRepresentabilityClassifierBridge

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Dual of HTT Lemma 6.1.1.1 (`arrowEndpoint C 0` coCartesian edges = pushout squares) -/

/-- Source evaluation `arrowEndpoint C 0 : Fun(Δ¹, C) ⟶ C` on the arrow simplicial set of a
quasicategory is an inner fibration. -/
theorem innerFibration_arrowEndpoint_zero {C : SSet.{v}} [C.Quasicategory] :
    InnerFibration (arrowEndpoint C 0) := by
  rw [← show arrowEndpoints C ≫ fst C C = arrowEndpoint C 0 from lift_fst _ _, innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_arrowEndpoints C))
    (by
      rw [← braiding_hom_snd]
      exact SSet.innerFibrations.comp_mem _ _ (SSet.innerFibrations.of_isIso _)
        ((innerFibration_iff _).1 (innerFibration_snd C C)))

/-- Canonical isomorphism `Fun(Δ¹, C)ᵒᵖ ≅ Fun(Δ¹, Cᵒᵖ)` reversing the arrow direction. -/
private def arrowOpIso (C : SSet.{v}) :
    ((ihom (Δ[1] : SSet.{v})).obj C).op ≅ (ihom (Δ[1] : SSet.{v})).obj C.op :=
  functorSimplicialSetOpIso (Δ[1] : SSet.{v}) C ≪≫
    { hom := (MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op
      inv := (MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).hom).app C.op
      hom_inv_id := by
        apply uncurry_injective
        change uncurry ((MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op ≫
          (MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).hom).app C.op) =
          uncurry (𝟙 ((ihom (Δ[1] : SSet.{v}).op).obj C.op))
        rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange,
          Category.assoc, ← uncurry_eq, uncurry_pre, ← Category.assoc, ← comp_whiskerRight,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp, uncurry_id_eq_ev]
      inv_hom_id := by
        apply uncurry_injective
        change uncurry ((MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).hom).app C.op ≫
          (MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op) =
          uncurry (𝟙 ((ihom (Δ[1] : SSet.{v})).obj C.op))
        rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange,
          Category.assoc, ← uncurry_eq, uncurry_pre, ← Category.assoc, ← comp_whiskerRight,
          Iso.inv_hom_id, id_whiskerRight, Category.id_comp, uncurry_id_eq_ev] }

private theorem stdSimplex_opIso_inv_one :
    (stdSimplex.opIso.{v} ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0) := by
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem pre_evalAtVertex {A B D : SSet.{v}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (MonoidalClosed.pre f).app D ≫ evalAtVertex a D =
      evalAtVertex (f.app (op ⦋0⦌) a) D := by
  let Y : SSet.{v} := (ihom B).obj D
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have hcomp : lift (SSet.const a : Y ⟶ A) (𝟙 Y) ≫ (f ▷ Y) =
      lift (SSet.const (f.app (op ⦋0⦌) a) : Y ⟶ B) (𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
  rw [hcomp, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

private theorem arrowOpIso_hom_arrowEndpoint_one (C : SSet.{v}) :
    (arrowOpIso C).hom ≫ arrowEndpoint C.op 1 = opFunctor.map (arrowEndpoint C 0) := by
  have h1 : (arrowOpIso C).hom =
      (functorSimplicialSetOpIso (Δ[1] : SSet.{v}) C).hom ≫
        (MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op := rfl
  rw [h1, Category.assoc]
  change (functorSimplicialSetOpIso (Δ[1] : SSet.{v}) C).hom ≫
      ((MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C.op) =
    opFunctor.map (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C)
  rw [pre_evalAtVertex, stdSimplex_opIso_inv_one]
  exact functorSimplicialSetOpIso_hom_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C

private theorem uncurry_functorSimplicialSetOpIso_hom (A D : SSet.{v}) :
    opFunctor.map (uncurry (functorSimplicialSetOpIso A D).hom) ≫
      (SSet.opFunctorCompOpFunctorIso.app D).hom =
      CartesianMonoidalCategory.prodComparison opFunctor A.op ((ihom A).obj D).op ≫
        ((SSet.opFunctorCompOpFunctorIso.app A).hom ▷ ((ihom A).obj D).op.op) ≫
        (A ◁ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫
        (ihom.ev A).app D := by
  have hMate := conjugateEquiv_counit
    (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction A))
    ((ihom.adjunction A.op).comp SSet.opEquivalence.toAdjunction)
    (oppositeTensorLeftIso A).hom D
  rw [uncurry_eq, Functor.map_comp, Category.assoc]
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
  change opFunctor.map (A.op ◁ (functorSimplicialSetOpIso A D).hom) ≫
      opFunctor.map ((ihom.ev A.op).app D.op) ≫ (SSet.opFunctorCompOpFunctorIso.app D).hom =
    (CartesianMonoidalCategory.prodComparison opFunctor A.op ((ihom A).obj D).op ≫
      ((SSet.opFunctorCompOpFunctorIso.app A).hom ▷ ((ihom A).obj D).op.op)) ≫
      (A ◁ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫ (ihom.ev A).app D at hMate
  simpa only [Category.assoc] using hMate

private theorem op_stdSimplex_opIso_inv :
    opFunctor.map (stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{v})).hom =
      (stdSimplex.opIso.{v} ⦋1⦌).hom := by
  ext ⟨⟨n⟩⟩ x
  rfl

private theorem squareOpIso_inv_op_fst :
    squareOpIso.{v}.inv ≫ opFunctor.map (fst (Δ[1] : SSet.{v}) Δ[1]) =
      fst (Δ[1] : SSet.{v}) Δ[1] ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv := by
  ext d x
  rfl

private theorem squareOpIso_inv_op_snd :
    squareOpIso.{v}.inv ≫ opFunctor.map (snd (Δ[1] : SSet.{v}) Δ[1]) =
      snd (Δ[1] : SSet.{v}) Δ[1] ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv := by
  ext d x
  rfl

private theorem uncurry_opEdgeMap_arrowOpIso {C : SSet.{v}}
    (F : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    uncurry (opEdgeMap F ≫ (arrowOpIso C).hom) =
      squareOpIso.inv ≫ opFunctor.map (uncurry F) := by
  let j := SSet.opFunctorCompOpFunctorIso.{v}
  let X := (ihom (Δ[1] : SSet.{v})).obj C
  let φ : X.op ⟶ (ihom (Δ[1] : SSet.{v}).op).obj C.op :=
    (functorSimplicialSetOpIso (Δ[1] : SSet.{v}) C).hom
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (j.app C).hom).1
  have hLHS :
      uncurry (opEdgeMap F ≫ (arrowOpIso C).hom) =
        ((stdSimplex.opIso.{v} ⦋1⦌).inv ⊗ₘ ((stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map F)) ≫
          uncurry φ := by
    change uncurry ((opEdgeMap F ≫ φ) ≫
        (MonoidalClosed.pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app C.op) = _
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange,
      Category.assoc, ← uncurry_eq, uncurry_natural_left, ← Category.assoc]
    congr 1
  change opFunctor.map (uncurry (opEdgeMap F ≫ (arrowOpIso C).hom)) ≫ (j.app C).hom =
    opFunctor.map (squareOpIso.inv ≫ opFunctor.map (uncurry F)) ≫ (j.app C).hom
  rw [hLHS, Functor.map_comp, Category.assoc]
  change opFunctor.map (((stdSimplex.opIso.{v} ⦋1⦌).inv ⊗ₘ
      ((stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map F))) ≫
      opFunctor.map (uncurry (functorSimplicialSetOpIso (Δ[1] : SSet.{v}) C).hom) ≫
        (j.app C).hom = _
  rw [uncurry_functorSimplicialSetOpIso_hom]
  have hRHS :
      opFunctor.map (squareOpIso.inv ≫ opFunctor.map (uncurry F)) ≫ (j.app C).hom =
        opFunctor.map squareOpIso.inv ≫ (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom ≫ uncurry F := by
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (opFunctor.map squareOpIso.inv ≫ ·) (j.hom.naturality (uncurry F))
  rw [hRHS, uncurry_eq]
  have hNatFst : opFunctor.map (opFunctor.map (fst (Δ[1] : SSet.{v}) Δ[1])) ≫
      (j.app (Δ[1] : SSet.{v})).hom =
      (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom ≫ fst (Δ[1] : SSet.{v}) Δ[1] :=
    j.hom.naturality (fst (Δ[1] : SSet.{v}) Δ[1])
  have hNatSnd : opFunctor.map (opFunctor.map (snd (Δ[1] : SSet.{v}) Δ[1])) ≫
      (j.app (Δ[1] : SSet.{v})).hom =
      (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom ≫ snd (Δ[1] : SSet.{v}) Δ[1] :=
    j.hom.naturality (snd (Δ[1] : SSet.{v}) Δ[1])
  have hNatF : opFunctor.map (opFunctor.map F) ≫ (j.app X).hom =
      (j.app (Δ[1] : SSet.{v})).hom ≫ F :=
    j.hom.naturality F
  have hSq :
      opFunctor.map (((stdSimplex.opIso.{v} ⦋1⦌).inv ⊗ₘ ((stdSimplex.opIso.{v} ⦋1⦌).inv ≫
          opFunctor.map F))) ≫
        CartesianMonoidalCategory.prodComparison opFunctor (Δ[1] : SSet.{v}).op X.op ≫
        ((j.app (Δ[1] : SSet.{v})).hom ▷ X.op.op) ≫
        ((Δ[1] : SSet.{v}) ◁ (j.app X).hom) =
      opFunctor.map squareOpIso.inv ≫ (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom ≫
        ((Δ[1] : SSet.{v}) ◁ F) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, whiskerLeft_fst, whiskerRight_fst]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [CartesianMonoidalCategory.prodComparison_fst_assoc, ← Functor.map_comp_assoc,
        tensorHom_fst, Functor.map_comp, Category.assoc, op_stdSimplex_opIso_inv]
      rw [Category.assoc, Category.assoc, whiskerLeft_fst, ← hNatFst, ← Category.assoc,
        ← Functor.map_comp, squareOpIso_inv_op_fst, Functor.map_comp, Category.assoc,
        op_stdSimplex_opIso_inv]
    · rw [Category.assoc, Category.assoc, Category.assoc, whiskerLeft_snd]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [whiskerRight_snd_assoc, CartesianMonoidalCategory.prodComparison_snd_assoc,
        ← Functor.map_comp_assoc, tensorHom_snd, Functor.map_comp, Functor.map_comp,
        Category.assoc, Category.assoc, hNatF,
        ← Category.assoc _ (j.app (Δ[1] : SSet.{v})).hom F, op_stdSimplex_opIso_inv]
      rw [Category.assoc, Category.assoc, whiskerLeft_snd, ← Category.assoc (j.app _).hom,
        ← hNatSnd, ← Category.assoc (opFunctor.map squareOpIso.inv),
        ← Category.assoc (opFunctor.map squareOpIso.inv), ← Functor.map_comp,
        squareOpIso_inv_op_snd, Functor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc (opFunctor.map (stdSimplex.opIso.{v} ⦋1⦌).inv),
        op_stdSimplex_opIso_inv]
  simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{v})).app C) hSq

private theorem isColimitDiagram_iff_postcomp_iso_local {K C D : SSet.{v}}
    (f : simplicialRightCone K ⟶ C) (e : C ≅ D) :
    IsColimitDiagram f ↔ IsColimitDiagram (f ≫ e.hom) := by
  rw [isColimitDiagram_iff_isLimitDiagram_op f, isColimitDiagram_iff_isLimitDiagram_op (f ≫ e.hom)]
  change IsLimitDiagram ((opUnderJoin0Iso K).inv ≫ opFunctor.map f) ↔
    IsLimitDiagram ((opUnderJoin0Iso K).inv ≫ opFunctor.map (f ≫ e.hom))
  have hOp : (opUnderJoin0Iso K).inv ≫ opFunctor.map (f ≫ e.hom) =
      ((opUnderJoin0Iso K).inv ≫ opFunctor.map f) ≫ (opFunctor.mapIso e).hom := by
    rw [Functor.map_comp, Category.assoc]; rfl
  rw [hOp]
  exact isLimitDiagram_iff_postcomp_iso ((opUnderJoin0Iso K).inv ≫ opFunctor.map f)
    (opFunctor.mapIso e)

/-- **Dual of HTT Lemma 6.1.1.1.** An edge `F : Δ¹ ⟶ Fun(Δ¹, C)` of the arrow simplicial set of a
quasicategory `C` is coCartesian for source evaluation `arrowEndpoint C 0` if and only if its
uncurried square `uncurry F : Δ¹ ⊗ Δ¹ ⟶ C` is a pushout square in `C`. -/
theorem isCocartesianEdge_arrowSource_iff_isPushoutSquare {C : SSet.{v}} [C.Quasicategory]
    (F : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    IsCocartesianEdge (arrowEndpoint C 0) F ↔ IsPushoutSquare (uncurry F) := by
  have : C.op.Quasicategory := quasicategory_op
  let e := arrowOpIso C
  have hPb : IsPullback e.hom (opFunctor.map (arrowEndpoint C 0)) (arrowEndpoint C.op 1) (𝟙 C.op) :=
    IsPullback.of_horiz_isIso ⟨by rw [arrowOpIso_hom_arrowEndpoint_one, Category.comp_id]⟩
  have hPbInv : IsPullback e.inv (arrowEndpoint C.op 1) (opFunctor.map (arrowEndpoint C 0))
      (𝟙 C.op) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id, Iso.inv_comp_eq, arrowOpIso_hom_arrowEndpoint_one]⟩
  have hCartIff : IsCocartesianEdge (arrowEndpoint C 0) F ↔
      IsCartesianEdge (arrowEndpoint C.op 1) (opEdgeMap F ≫ e.hom) := by
    change IsCartesianEdge (opFunctor.map (arrowEndpoint C 0)) (opEdgeMap F) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ isCartesianEdge_of_isPullback hPb (opEdgeMap F) h⟩
    have h' := isCartesianEdge_of_isPullback hPbInv (opEdgeMap F ≫ e.hom)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    exact h' h
  rw [hCartIff, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_opEdgeMap_arrowOpIso]
  rw [isPullbackSquare_iff_isPushoutSquare_op]
  let j := SSet.opFunctorCompOpFunctorIso.{v}
  have hNatFst : opFunctor.map (opFunctor.map (fst (Δ[1] : SSet.{v}) Δ[1])) ≫
      (j.app (Δ[1] : SSet.{v})).hom =
      (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom ≫ fst (Δ[1] : SSet.{v}) Δ[1] :=
    j.hom.naturality (fst (Δ[1] : SSet.{v}) Δ[1])
  have hNatSnd : opFunctor.map (opFunctor.map (snd (Δ[1] : SSet.{v}) Δ[1])) ≫
      (j.app (Δ[1] : SSet.{v})).hom =
      (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom ≫ snd (Δ[1] : SSet.{v}) Δ[1] :=
    j.hom.naturality (snd (Δ[1] : SSet.{v}) Δ[1])
  have hInv : squareOpIso.{v}.inv ≫ opFunctor.map squareOpIso.{v}.inv =
      (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).inv := by
    apply (cancel_mono (j.app ((Δ[1] : SSet.{v}) ⊗ Δ[1])).hom).1
    rw [Iso.inv_hom_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.id_comp, Category.assoc, Category.assoc, ← hNatFst,
        ← Category.assoc (opFunctor.map _), ← Functor.map_comp, squareOpIso_inv_op_fst,
        Functor.map_comp, Category.assoc, op_stdSimplex_opIso_inv, ← Category.assoc,
        squareOpIso_inv_op_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, Category.assoc, ← hNatSnd,
        ← Category.assoc (opFunctor.map _), ← Functor.map_comp, squareOpIso_inv_op_snd,
        Functor.map_comp, Category.assoc, op_stdSimplex_opIso_inv, ← Category.assoc,
        squareOpIso_inv_op_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hEq : squareOpIso.{v}.inv ≫ opFunctor.map (squareOpIso.inv ≫ opFunctor.map (uncurry F)) =
      uncurry F ≫ (j.app C).inv := by
    rw [Functor.map_comp, ← Category.assoc, hInv]
    exact (j.inv.naturality (uncurry F)).symm
  rw [hEq, IsPushoutSquare, IsPushoutSquare, ← Category.assoc]
  exact (isColimitDiagram_iff_postcomp_iso_local
    (horn20RightConeIsoSquare.hom ≫ uncurry F) (j.app C).symm).symm

/-- Braided form of `isCocartesianEdge_arrowSource_iff_isPushoutSquare`, matching the convention
of `EtaleRepresentabilityClassifier.exists_pushoutSquare_lTopEtaleArrows`. -/
theorem isCocartesianEdge_arrowSource_iff_isPushoutSquare_braiding {C : SSet.{v}} [C.Quasicategory]
    (F : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    IsCocartesianEdge (arrowEndpoint C 0) F ↔
      IsPushoutSquare ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ uncurry F) :=
  (isCocartesianEdge_arrowSource_iff_isPushoutSquare F).trans
    (HigherToposTheory.StronglySaturatedClasses.isPushoutSquare_braiding_iff (uncurry F)).symm

/-! ### Section 2: `IsCocartesianFibration lTopEtaleArrowsSource.{u}` and pushout-square lifts -/

/-- Every edge of a full subcategory is coCartesian for the inclusion. -/
theorem isCocartesianEdge_fullSubcategory_ι {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (e : (Δ[1] : SSet.{v}) ⟶ (fullSubcategory C P : SSet.{v})) :
    IsCocartesianEdge (fullSubcategory C P).ι e := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n d c sq _
  let F := fullSubcategory C P
  have h : Subcomplex.range c ≤ F := by
    apply range_le_fullSubcategory_of_vertices P c
    intro v
    let v' : (horn (0 + n + 2) 0 : SSet.{v}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    apply (mem_fullSubcategory_obj_zero P _).1
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v'
    change (d.app (op ⦋0⦌) v').val = c.app (op ⦋0⦌) v at hv
    rw [← hv]
    exact (d.app (op ⦋0⦌) v').property
  let l := Subcomplex.lift c h
  have hl : l ≫ F.ι = c := Subcomplex.lift_ι c h
  exact CommSq.HasLift.mk' ⟨l, (cancel_mono F.ι).1 (by rw [Category.assoc, hl, ← sq.w]), hl⟩

/-- Source evaluation `lTopEtaleArrowsSource : Fun^{ét}(Δ¹, LTop) ⟶ LTop` is an inner
fibration. -/
theorem innerFibration_lTopEtaleArrowsSource :
    InnerFibration lTopEtaleArrowsSource.{u} := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  rw [lTopEtaleArrowsSource, innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _))
    ((innerFibration_iff _).1 innerFibration_arrowEndpoint_zero)

private theorem isCocartesianEdge_lTopEtaleArrowsSource_of_arrowSource
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}))
    (he : IsCocartesianEdge (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0)
      (e ≫ lTopEtaleArrows.{u}.ι)) :
    IsCocartesianEdge lTopEtaleArrowsSource.{u} e := by
  rw [isCocartesianEdge_iff_shared] at he ⊢
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
    ((isCocartesianEdge_iff_shared _ _).1 (isCocartesianEdge_fullSubcategory_ι _ e)) he

/-- Any edge of `Fun^{ét}(Δ¹, LTop)` whose uncurried square in `LTop.{u}` is a pushout square is
`lTopEtaleArrowsSource`-coCartesian. -/
theorem isCocartesianEdge_lTopEtaleArrowsSource_of_isPushoutSquare
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}))
    (hPo : IsPushoutSquare (uncurry (e ≫ lTopEtaleArrows.{u}.ι))) :
    IsCocartesianEdge lTopEtaleArrowsSource.{u} e := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  exact isCocartesianEdge_lTopEtaleArrowsSource_of_arrowSource e
    ((isCocartesianEdge_arrowSource_iff_isPushoutSquare _).2 hPo)

/-- Every 1-simplex endomorphism `⦋1⦌ ⟶ ⦋1⦌` is either the identity or constant. -/
private theorem simplexCategory_hom_one_cases (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 ⦋1⦌ ∨ (∃ i : Fin 2, θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ i) := by
  have hfin (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases hfin (θ.toOrderHom 0) with h0 | h0 <;> rcases hfin (θ.toOrderHom 1) with h1 | h1
  · right; refine ⟨0, ?_⟩
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> assumption
  · left
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> assumption
  · exfalso
    have hle := θ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [h0, h1] at hle
    exact absurd hle (by decide)
  · right; refine ⟨1, ?_⟩
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> assumption

private theorem yonedaEquiv_symm_app_zero {C : SSet.{v}} {x y : C _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h0 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) =
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [← h0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact e.src_eq

private theorem yonedaEquiv_symm_app_one {C : SSet.{v}} {x y : C _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h1 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) =
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [← h1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact e.tgt_eq

/-- Homotopic inverse image functors represent the same morphism in `LTop.HomotopyCategory`. -/
private theorem homMk_lTopEdge_eq_of_areHomotopic {X Y : LTopStrict.{u}}
    {f g : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g)
    (hfg : AreHomotopic f g) :
    homMk (lTopEdge (X := X) (Y := Y) hf) = homMk (lTopEdge (X := X) (Y := Y) hg) := by
  have : X.val.1.Quasicategory := X.val.2
  have : Y.val.1.Quasicategory := Y.val.2
  have : ((ihom X.val.1).obj Y.val.1).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (inverseImageFunctors X.val.1 Y.val.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors X.val.1 Y.val.1
  let vf := inverseImageVertex hf
  let vg := inverseImageVertex hg
  obtain ⟨iso⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 hfg)
  obtain ⟨eFun, heFun⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have heFunIso : IsIso (homMk eFun) := heFun.symm ▸ inferInstance
  obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq X.val.1 Y.val.1
  have hv0 : functionSpaceVertexEquiv X.val.1 Y.val.1 f = vf.val := (inverseImageVertex_val hf).symm
  have hv1 : functionSpaceVertexEquiv X.val.1 Y.val.1 g = vg.val := (inverseImageVertex_val hg).symm
  let eFun' : Edge vf.val vg.val := eFun.ofEq hv0 hv1
  have heFun'Iso : IsIso (homMk eFun') := by
    have key : ∀ {a b : ((ihom X.val.1).obj Y.val.1) _⦋0⦌}
        (ha : functionSpaceVertexEquiv X.val.1 Y.val.1 f = a)
        (hb : functionSpaceVertexEquiv X.val.1 Y.val.1 g = b),
        IsIso (homMk (eFun.ofEq ha hb)) := by
      rintro _ _ rfl rfl; exact heFunIso
    exact key hv0 hv1
  have hSubRange : Subcomplex.range (SSet.yonedaEquiv.symm eFun'.edge) ≤
      fullSubcategory ((ihom X.val.1).obj Y.val.1) P := by
    apply range_le_fullSubcategory_of_vertices
    intro i
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases k
    · change P (HomotopyCategory.mk ((SSet.yonedaEquiv.symm eFun'.edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))
      rw [yonedaEquiv_symm_app_zero eFun']
      exact (mem_fullSubcategory_obj_zero P _).1 (hP ▸ vf.property)
    · change P (HomotopyCategory.mk ((SSet.yonedaEquiv.symm eFun'.edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)))
      rw [yonedaEquiv_symm_app_one eFun']
      exact (mem_fullSubcategory_obj_zero P _).1 (hP ▸ vg.property)
  have heMem : eFun'.edge ∈ (inverseImageFunctors X.val.1 Y.val.1).obj (op ⦋1⦌) := by
    have hMem0 : eFun'.edge ∈ (Subcomplex.range (SSet.yonedaEquiv.symm eFun'.edge)).obj (op ⦋1⦌) :=
      ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})), by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
    have hMem1 := hSubRange (op ⦋1⦌) hMem0
    rwa [← hP] at hMem1
  let eSub : Edge vf vg :=
    Edge.mk ⟨eFun'.edge, heMem⟩ (Subtype.ext eFun'.src_eq) (Subtype.ext eFun'.tgt_eq)
  have heSubIso : IsIso (homMk eSub) :=
    SliceClassification.isIso_homMk_of_fullSubcategory_ι (exists_inverseImageFunctors_eq _ _) eSub
      heFun'Iso
  have heCoreMem :
      eSub.edge ∈ (equivalenceCore (inverseImageFunctors X.val.1 Y.val.1 : SSet.{u + 1})).obj (op ⦋1⦌) := by
    intro θ
    rcases simplexCategory_hom_one_cases θ with rfl | ⟨i, rfl⟩
    · have hIdMap : (inverseImageFunctors X.val.1 Y.val.1 : SSet.{u + 1}).map
          (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op eSub.edge = eSub.edge := by
        rw [op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hIdMap]
      obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct eSub).1 heSubIso
      exact ⟨I.ofEq rfl⟩
    · let v := (inverseImageFunctors X.val.1 Y.val.1 : SSet.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op eSub.edge
      have hDeg : (inverseImageFunctors X.val.1 Y.val.1 : SSet.{u + 1}).map
          (SimplexCategory.const ⦋1⦌ ⦋1⦌ i).op eSub.edge = (Edge.id v).edge := by
        have hFac : SimplexCategory.const ⦋1⦌ ⦋1⦌ i =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl
        rw [hFac, op_comp, Functor.map_comp_apply]
        rfl
      exact ⟨(Edge.InvStruct.invStructId v).ofEq hDeg.symm⟩
  let eCore : Edge (inverseImageCoreVertex hf) (inverseImageCoreVertex hg) :=
    Edge.mk ⟨eSub.edge, heCoreMem⟩
      (Subtype.ext (eSub.src_eq.trans (inverseImageCoreVertex_val hf).symm))
      (Subtype.ext (eSub.tgt_eq.trans (inverseImageCoreVertex_val hg).symm))
  let eULift : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.val.1 Y.val.1)).Edge
      (ULift.up (inverseImageCoreVertex hf)) (ULift.up (inverseImageCoreVertex hg)) :=
    Edge.mk (ULift.up eCore.edge) (congrArg ULift.up eCore.src_eq) (congrArg ULift.up eCore.tgt_eq)
  have hSrcEq : (lTopHomIso X Y).inv.app (op ⦋0⦌) (ULift.up (inverseImageCoreVertex hf)) =
      (eHomEquiv SSet.{u + 2} (LTopStrict.hom hf)).app (op ⦋0⦌) PUnit.unit := by
    rw [LTopStrict.eHomEquiv_hom hf, ← lTopHomIso_lTopArrow hf]
    exact ConcreteCategory.congr_hom (congr_app (lTopHomIso X Y).hom_inv_id (op ⦋0⦌)) _
  have hTgtEq : (lTopHomIso X Y).inv.app (op ⦋0⦌) (ULift.up (inverseImageCoreVertex hg)) =
      (eHomEquiv SSet.{u + 2} (LTopStrict.hom hg)).app (op ⦋0⦌) PUnit.unit := by
    rw [LTopStrict.eHomEquiv_hom hg, ← lTopHomIso_lTopArrow hg]
    exact ConcreteCategory.congr_hom (congr_app (lTopHomIso X Y).hom_inv_id (op ⦋0⦌)) _
  let eHom : Edge ((eHomEquiv SSet.{u + 2} (LTopStrict.hom hf)).app (op ⦋0⦌) PUnit.unit)
      ((eHomEquiv SSet.{u + 2} (LTopStrict.hom hg)).app (op ⦋0⦌) PUnit.unit) :=
    (eULift.map (lTopHomIso X Y).inv).ofEq hSrcEq hTgtEq
  have hNerve := homMk_simplicialNerveEdge_eq_of_edge eHom
  exact congrArg (mapHomotopyCategory lTopNerveIso.{u}.hom).map hNerve

private theorem homMk_lTopEdge_id (A : LTopStrict.{u})
    (hA : IsInverseImageFunctor (𝟙 A.val.1)) :
    homMk (lTopEdge (X := A) (Y := A) hA) = 𝟙 (HomotopyCategory.mk (lTopVertex A)) := by
  have hE : lTopEdge (X := A) (Y := A) hA = Edge.id (lTopVertex A) := by
    apply Edge.ext
    change lTopNerveIso.{u}.hom.app (op ⦋1⦌) (simplicialNerveEdge (LTopStrict.hom hA)).edge =
      (Edge.id (lTopVertex A)).edge
    rw [LTopStrict.hom_id A hA, simplicialNerveEdge_id]
    exact NatTrans.naturality_apply lTopNerveIso.{u}.hom (SimplexCategory.σ (0 : Fin 1)).op
      (simplicialNerveVertex A)
  rw [hE, HomotopyCategory.homMk_id]

private theorem isIso_homMk_lTopEdge_of_categoricalEquivalences {A B : LTopStrict.{u}}
    {t : A.val.1 ⟶ B.val.1} (ht : IsInverseImageFunctor t)
    (htCat : SSet.categoricalEquivalences t) :
    IsIso (homMk (lTopEdge (X := A) (Y := B) ht)) := by
  have : A.val.1.Quasicategory := A.val.2
  have : B.val.1.Quasicategory := B.val.2
  obtain ⟨s, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse t).1 htCat
  have hsCat : SSet.categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨t, h2, h1⟩
  have hs : IsInverseImageFunctor s :=
    (isInverseImageFunctor_iff_isLTopMorphism B.property s).2
      (isLTopMorphism_of_categoricalEquivalence hsCat)
  have hidA : IsInverseImageFunctor (𝟙 A.val.1) :=
    (isInverseImageFunctor_iff_isLTopMorphism A.property (𝟙 A.val.1)).2 (isLTopMorphism_id _)
  have hidB : IsInverseImageFunctor (𝟙 B.val.1) :=
    (isInverseImageFunctor_iff_isLTopMorphism B.property (𝟙 B.val.1)).2 (isLTopMorphism_id _)
  refine ⟨homMk (lTopEdge (X := B) (Y := A) hs), ?_, ?_⟩
  · rw [homMk_lTopEdge_comp,
      homMk_lTopEdge_eq_of_areHomotopic (ht.comp hs) hidA
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1),
      homMk_lTopEdge_id]
  · rw [homMk_lTopEdge_comp,
      homMk_lTopEdge_eq_of_areHomotopic (hs.comp ht) hidB
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2),
      homMk_lTopEdge_id]

private def lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : LTopStrict.{u} :=
  LTopStrict.of ((mem_LTop_vertex_iff v.1).1 v.2)

private theorem lTopVertex_lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopVertex (lTopStrictOfVertex v) = v := by
  apply Subtype.ext
  apply catInfinity.vertexEquiv.injective
  exact vertexEquiv_lTopVertex (lTopStrictOfVertex v)

private theorem yonedaEquiv_symm_app_vertex {C : SSet.{v}} (x : C _⦋0⦌) :
    (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have hpt : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) := by
    apply stdSimplex.ext; intro i; fin_cases i; rfl
  rw [hpt, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

private theorem functionSpaceVertexEquiv_symm_app_local {A T X : SSet.{v}}
    (G : T ⟶ (ihom A).obj X) (t : T _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv A X).symm (G.app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ uncurry G := by
  apply (SSet.functionSpaceVertexEquiv A X).injective
  apply SSet.yonedaEquiv.symm.injective
  simp only [SSet.functionSpaceVertexEquiv, Equiv.apply_symm_apply, Equiv.trans_apply,
    curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc,
    Equiv.symm_apply_apply]
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- Unconditional existence of a pushout-square lift in `lTopEtaleArrows.{u}` for every edge of
`LTop.{u}` and every starting vertex in `lTopEtaleArrows.{u}` over its source. -/
private theorem exists_lTopEtaleArrows_pushoutLift
    (g : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (x : (Δ[0] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}))
    (hx : x ≫ lTopEtaleArrowsSource.{u} = stdSimplex.δ (1 : Fin 2) ≫ g) :
    ∃ e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}),
      stdSimplex.δ (1 : Fin 2) ≫ e = x ∧
      e ≫ lTopEtaleArrowsSource.{u} = g ∧
      IsPushoutSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        uncurry (e ≫ lTopEtaleArrows.{u}.ι)) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let xv : ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})) _⦋0⦌ :=
    SSet.yonedaEquiv (x ≫ lTopEtaleArrows.{u}.ι)
  let uMap : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2})).symm xv
  let gSrc : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv g)
  let gTgt : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := (LTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv g)
  let uSrc : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv uMap)
  let uTgt : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := (LTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv uMap)
  let gEdge : Edge gSrc gTgt := Edge.mk' (SSet.yonedaEquiv g)
  let uEdge : Edge uSrc uTgt := Edge.mk' (SSet.yonedaEquiv uMap)
  have huSrc : uSrc = gSrc := by
    have h1 : (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0).app (op ⦋0⦌) xv =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) := by
      have hx' : SSet.yonedaEquiv (x ≫ lTopEtaleArrowsSource.{u}) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g) := congrArg SSet.yonedaEquiv hx
      rw [lTopEtaleArrowsSource, ← Category.assoc, SSet.yonedaEquiv_comp] at hx'
      exact hx'
    have h2 : uSrc = (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0).app (op ⦋0⦌) xv := by
      change (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv uMap) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
      have hEv : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ uMap =
          SSet.yonedaEquiv.symm xv ≫ arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0 := by
        have hu : uMap = lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            uncurry (SSet.yonedaEquiv.symm xv) := by
          dsimp only [uMap]
          rw [← yonedaEquiv_symm_app_vertex xv]
          exact functionSpaceVertexEquiv_symm_app_local (SSet.yonedaEquiv.symm xv)
            (stdSimplex.obj₀Equiv.symm 0)
        rw [hu, ← Category.assoc]
        change (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
            lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
            uncurry (SSet.yonedaEquiv.symm xv) =
          SSet.yonedaEquiv.symm xv ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _
        rw [comp_evalAtVertex]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hEv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact h2.trans (h1.trans (stdSimplex.yonedaEquiv_δ_comp g 1))
  let X := lTopStrictOfVertex gSrc
  let Y := lTopStrictOfVertex gTgt
  let Z := lTopStrictOfVertex uTgt
  have hX : lTopVertex X = gSrc := lTopVertex_lTopStrictOfVertex _
  have hY : lTopVertex Y = gTgt := lTopVertex_lTopStrictOfVertex _
  have hZ : lTopVertex Z = uTgt := lTopVertex_lTopStrictOfVertex _
  let gE : Edge (lTopVertex X) (lTopVertex Y) := gEdge.ofEq hX.symm hY.symm
  let uE : Edge (lTopVertex X) (lTopVertex Z) := uEdge.ofEq (huSrc.trans hX.symm) hZ.symm
  have hgFun : IsInverseImageFunctor (lTopEdgeFunctor gE) :=
    isInverseImageFunctor_lTopEdgeFunctor gE
  have huFun : IsInverseImageFunctor (lTopEdgeFunctor uE) :=
    isInverseImageFunctor_lTopEdgeFunctor uE
  have huEt : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeFunctor uE) := by
    have hmem : xv ∈ lTopEtaleArrows.{u}.obj (op ⦋0⦌) := (SSet.yonedaEquiv x).property
    have hEt0 := (mem_lTopEtaleArrows_obj_zero xv).1 hmem
    have h1 : (largeCatInfinity.{u}).δ 1 uE.edge.1 = (lTopVertex X).1 := congrArg Subtype.val uE.src_eq
    have h0 : (largeCatInfinity.{u}).δ 0 uE.edge.1 = (lTopVertex Z).1 := congrArg Subtype.val uE.tgt_eq
    have hXv : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 uE.edge.1) = X.val :=
      (congrArg catInfinity.vertexEquiv h1).trans (vertexEquiv_lTopVertex X)
    have hZv : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 uE.edge.1) = Z.val :=
      (congrArg catInfinity.vertexEquiv h0).trans (vertexEquiv_lTopVertex Z)
    have hEqFun : ∀ {A A' B B' : SSet.{u + 1}} (p : A' = A) (q : B = B')
        {f₁ : A ⟶ B} {f₂ : A' ⟶ B'},
        eqToHom p ≫ f₁ ≫ eqToHom q = f₂ →
        IsEtaleLeftGeometricMorphism.{u, u + 1} f₁ →
        IsEtaleLeftGeometricMorphism.{u, u + 1} f₂ := by
      rintro _ _ _ _ rfl rfl _ _ h hf₁
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
      exact h ▸ hf₁
    have hCast :
        eqToHom (congrArg Subtype.val hXv.symm) ≫
          EtaleSliceFunctor.lTopEdgeInverseImage uE ≫
          eqToHom (congrArg Subtype.val hZv) =
        lTopEdgeFunctor uE := by
      let s : (largeCatInfinity.{u}) _⦋1⦌ := uE.edge.1
      have hs : ∀ {A B : catInfinitySimplicial.{u + 1}}
          (p : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 s) = A)
          (q : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 s) = B)
          (c : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) (hc : SSet.yonedaEquiv c = s),
          eqToHom (congrArg Subtype.val p.symm) ≫ catInfinityOneSimplexFunctor s ≫
            eqToHom (congrArg Subtype.val q) =
            catInfinity.edgeEquiv A B ⟨c,
              ⟨by
                have h1' : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ c) =
                    (largeCatInfinity.{u}).δ 1 s := by
                  rw [← hc]
                  exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) c).symm
                rw [h1']; exact p,
              by
                have h0' : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ c) =
                    (largeCatInfinity.{u}).δ 0 s := by
                  rw [← hc]
                  exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) c).symm
                rw [h0']; exact q⟩⟩ := by
        intro A B p q c hc
        subst p q
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg (catInfinity.edgeEquiv _ _) (Subtype.ext (SSet.yonedaEquiv.injective
          ((Equiv.apply_symm_apply _ _).trans hc.symm)))
      exact hs hXv hZv (SSet.yonedaEquiv.symm (uE.map LTop.{u}.ι).edge)
        (Equiv.apply_symm_apply _ _)
    exact hEqFun (congrArg Subtype.val hXv.symm) (congrArg Subtype.val hZv) hCast hEt0
  obtain ⟨fR, hfAdj⟩ := X.property.exists_rightAdjoint Y.property hgFun.1
  let f : GeometricMorphism.{u, u + 1} Y.val.1 X.val.1 :=
    { sourceTopos := Y.property
      targetTopos := X.property
      pushforward := fR
      inverseImage := lTopEdgeFunctor gE
      adjunction := hfAdj
      leftExact := hgFun.2 }
  obtain ⟨ψ, hψ_eq, hψ_et⟩ := huEt
  obtain ⟨U, π, eZU, hπAdj, heZU, hCommZU, -⟩ := exists_sliceEquivalence_of_isEtale ψ hψ_et
  have : X.val.1.Quasicategory := X.val.2
  have : Y.val.1.Quasicategory := Y.val.2
  have : Z.val.1.Quasicategory := Z.val.2
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)).Quasicategory :=
    π.sourceTopos.quasicategory_ambient
  obtain ⟨ρ, hρAdj, -⟩ := Y.property.exists_geometricMorphism_slice
    (f.inverseImage.app (op ⦋0⦌) U)
  have : (simplicialOvercategory
      (SSet.const (f.inverseImage.app (op ⦋0⦌) U) : (Δ[0] : SSet.{u + 1}) ⟶ Y.val.1)).Quasicategory :=
    ρ.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπAdj
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρAdj
  obtain ⟨σ, K, hK, -, hPo, hSides⟩ :=
    exists_isPushoutSquare_lTop_slice f π η hη ρ θ hθ
  obtain ⟨eUZ, hZU_UZ, hUZ_ZU⟩ := (categoricalEquivalences_iff_exists_inverse eZU).1 heZU
  have heUZ : categoricalEquivalences eUZ :=
    (categoricalEquivalences_iff_exists_inverse eUZ).2 ⟨eZU, hUZ_ZU, hZU_UZ⟩
  have heUZ_inv : IsInverseImageFunctor eUZ :=
    (isInverseImageFunctor_iff_isLTopMorphism π.sourceTopos eUZ).2
      (isLTopMorphism_of_categoricalEquivalence heUZ)
  have hAre1 : AreHomotopic (eZU ≫ eUZ) (𝟙 Z.val.1) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hZU_UZ
  have hAreComp : AreHomotopic (π.inverseImage ≫ eUZ) ψ.inverseImage := by
    have h1 := hCommZU.symm.comp_right eUZ
    have h2 : AreHomotopic (ψ.inverseImage ≫ (eZU ≫ eUZ)) (ψ.inverseImage ≫ 𝟙 Z.val.1) :=
      hAre1.comp_left ψ.inverseImage
    rw [Category.comp_id] at h2
    exact h1.trans (by simpa only [Category.assoc] using h2)
  have hIsoUZ : IsIso (homMk (lTopEdge (X := .of π.sourceTopos) (Y := Z) heUZ_inv)) :=
    isIso_homMk_lTopEdge_of_categoricalEquivalences heUZ_inv heUZ
  have hCompTop :
      homMk (lTopEdge (X := .of π.targetTopos) (Y := .of π.sourceTopos) (.of_geometricMorphism π)) ≫
        homMk (lTopEdge (X := .of π.sourceTopos) (Y := Z) heUZ_inv) =
        homMk uE := by
    have hψE : lTopEdge (X := X) (Y := Z) (.of_geometricMorphism ψ) = uE := by
      have h1 : lTopEdge (X := X) (Y := Z) (.of_geometricMorphism ψ) =
          lTopEdge (X := X) (Y := Z) huFun := by
        apply lTopEdgeFunctor_injective
        rw [lTopEdgeFunctor_lTopEdge, lTopEdgeFunctor_lTopEdge]
        exact hψ_eq
      exact h1.trans (lTopEdge_lTopEdgeFunctor uE)
    rw [← hψE, homMk_lTopEdge_comp]
    exact homMk_lTopEdge_eq_of_areHomotopic (X := X) (Y := Z) _ _ hAreComp
  obtain ⟨σ', bc', hHom, hSides', -⟩ := hSides.exists_replace_corner hIsoUZ hCompTop
  have hPo' : IsPushoutSquare σ' :=
    (isColimitDiagram_iff_of_areHomotopic (hHom.comp_left _)).1 hPo
  let σ'' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}) :=
    (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ'
  have hρEt : ρ.IsEtale :=
    ⟨SSet.const (f.inverseImage.app (op ⦋0⦌) U), 𝟙 _,
      categoricalEquivalences.id_mem _, by simpa only [Category.comp_id] using hρAdj⟩
  have hRange : Subcomplex.range (curry σ'') ≤ lTopEtaleArrows.{u} := by
    refine range_le_fullSubcategory_of_vertices _ _ fun i ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    change SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm ((curry σ'').app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
    rw [curry_vertex]
    have hSwap : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hSwap]
    fin_cases j
    · change SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ σ') ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
      rw [← hSides'.top, Equiv.apply_symm_apply]
      exact (mem_fullSubcategory_obj_zero _ _).1 (SSet.yonedaEquiv x).property
    · change SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ σ') ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
      rw [← hSides'.bottom, Equiv.apply_symm_apply]
      exact (EtaleSliceFunctor.edge_mem_lTopEt_iff _).2
        (isEtaleLeftGeometricMorphism_lTopEdge_of_isEtale ρ hρEt)
  let e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}) :=
    Subcomplex.lift (curry σ'') hRange
  have heι : e ≫ lTopEtaleArrows.{u}.ι = curry σ'' := Subcomplex.lift_ι _ _
  have hβ : (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have heUncurry : (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (e ≫ lTopEtaleArrows.{u}.ι) = σ' := by
    rw [heι, uncurry_curry, ← Category.assoc, hβ, Category.id_comp]
  refine ⟨e, ?_, ?_, heUncurry ▸ hPo'⟩
  · apply (cancel_mono lTopEtaleArrows.{u}.ι).1
    apply SSet.yonedaEquiv.injective
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2})).symm.injective
    rw [Category.assoc, heι, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const, curry_vertex]
    have hSwap : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hSwap, ← hSides'.top]
    exact Equiv.symm_apply_apply _ _
  · rw [lTopEtaleArrowsSource, ← Category.assoc, heι, curry_arrowEndpoint]
    have hLeft : leftCylinderEndpoint (0 : Fin 2) (Δ[1] : SSet.{u + 2}) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [← Category.assoc, hLeft, ← hSides'.left]
    have hfE : lTopEdge (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
        (.of_geometricMorphism f) = gE := by
      have h1 : lTopEdge (X := X) (Y := Y) (.of_geometricMorphism f) =
          lTopEdge (X := X) (Y := Y) hgFun := by
        apply lTopEdgeFunctor_injective
        rw [lTopEdgeFunctor_lTopEdge]
      exact h1.trans (lTopEdge_lTopEdgeFunctor gE)
    rw [hfE]
    exact Equiv.symm_apply_apply _ _

/-- **Unconditional coCartesian fibration `Fun^{ét}(Δ¹, LTop) ⟶ LTop`.**
Source evaluation `lTopEtaleArrowsSource.{u}` is a coCartesian fibration over `LTop.{u}`. -/
theorem isCocartesianFibration_lTopEtaleArrowsSource :
    IsCocartesianFibration lTopEtaleArrowsSource.{u} := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  refine ⟨innerFibration_lTopEtaleArrowsSource, fun g x hx ↦ ?_⟩
  obtain ⟨e, he0, heg, hPo⟩ := exists_lTopEtaleArrows_pushoutLift g x hx
  exact ⟨e, he0, heg, isCocartesianEdge_lTopEtaleArrowsSource_of_isPushoutSquare e
    ((HigherToposTheory.StronglySaturatedClasses.isPushoutSquare_braiding_iff _).1 hPo)⟩

/-- **Pushout-square characterization of `lTopEtaleArrowsSource`-coCartesian edges.**
An edge `e : Δ¹ ⟶ Fun^{ét}(Δ¹, LTop)` is `lTopEtaleArrowsSource`-coCartesian if and only if its
uncurried square `uncurry (e ≫ lTopEtaleArrows.ι) : Δ¹ ⊗ Δ¹ ⟶ LTop` is a pushout square. -/
theorem isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2})) :
    IsCocartesianEdge lTopEtaleArrowsSource.{u} e ↔
      IsPushoutSquare (uncurry (e ≫ lTopEtaleArrows.{u}.ι)) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [← isCocartesianEdge_arrowSource_iff_isPushoutSquare]
  refine ⟨fun he ↦ ?_, isCocartesianEdge_lTopEtaleArrowsSource_of_arrowSource e⟩
  let i := lTopEtaleArrows.{u}.ι
  let p := arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0
  let q := lTopEtaleArrowsSource.{u}
  let : InnerFibration (opFunctor.map q) :=
    isCocartesianFibration_lTopEtaleArrowsSource.{u}.innerFibration
  let : InnerFibration (opFunctor.map p) := by
    rw [← arrowOpIso_hom_arrowEndpoint_one (LTop.{u} : SSet.{u + 2}), innerFibration_iff]
    exact SSet.innerFibrations.comp_mem _ _ (SSet.innerFibrations.of_isIso _)
      ((innerFibration_iff _).1 arrowTarget_innerFibration)
  obtain ⟨c, hcSrc, hcBase, hcPo⟩ :=
    exists_lTopEtaleArrows_pushoutLift (e ≫ q) (stdSimplex.δ (1 : Fin 2) ≫ e) (Category.assoc _ _ _)
  have hc : IsCocartesianEdge p (c ≫ i) :=
    (isCocartesianEdge_arrowSource_iff_isPushoutSquare_braiding _).2 hcPo
  have hc' : IsCocartesianEdge q c := isCocartesianEdge_lTopEtaleArrowsSource_of_arrowSource c hc
  have hOpSrc : stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap c = stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e := by
    rw [opEdgeMap_endpoint, opEdgeMap_endpoint]
    change (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ c) =
      (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ e)
    rw [hcSrc]
  have hOpBase : opEdgeMap c ≫ opFunctor.map q = opEdgeMap e ≫ opFunctor.map q := by
    rw [← opEdgeMap_comp, ← opEdgeMap_comp, hcBase]
  obtain ⟨t, ht₀, ht₁, htq⟩ :=
    exists_triangle_of_isCartesianEdge (opFunctor.map q) hc' hOpSrc hOpBase
  have htCart : IsCartesianEdge (opFunctor.map q) (stdSimplex.δ 0 ≫ t) := by rwa [ht₀]
  have hFirst := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
    (opFunctor.map q) t htCart).2 (by rwa [ht₁])
  let f := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))
  have hinv : Nonempty f.InvStruct := by
    refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map (opFunctor.map q) f ?_ ?_
    · rw [← isCartesianEdge_iff_shared]
      simpa only [f, Edge.mk'_edge, Equiv.symm_apply_apply] using hFirst
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ opEdgeMap e ≫ opFunctor.map q))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        htq, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero,
        Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
  obtain ⟨I⟩ := hinv
  have hFirst' : IsCartesianEdge (opFunctor.map p) (stdSimplex.δ 2 ≫ (t ≫ opFunctor.map i)) := by
    rw [isCartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct (opFunctor.map p) _
      ⟨(I.map (opFunctor.map i)).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hLast' : IsCartesianEdge (opFunctor.map p) (stdSimplex.δ 0 ≫ (t ≫ opFunctor.map i)) := by
    rw [← Category.assoc, ht₀, ← opEdgeMap_comp]
    exact hc
  have hLong := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (opFunctor.map p)
    (t ≫ opFunctor.map i) hLast').1 hFirst'
  rw [← Category.assoc, ht₁, ← opEdgeMap_comp] at hLong
  exact hLong

/-- Braided pushout-square characterization of `lTopEtaleArrowsSource`-coCartesian edges, matching
the convention of `EtaleRepresentabilityClassifier.exists_pushoutSquare_lTopEtaleArrows`. -/
theorem isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare_braiding
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2})) :
    IsCocartesianEdge lTopEtaleArrowsSource.{u} e ↔
      IsPushoutSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        uncurry (e ≫ lTopEtaleArrows.{u}.ι)) :=
  (isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare e).trans
    (HigherToposTheory.StronglySaturatedClasses.isPushoutSquare_braiding_iff _).symm

/-- Every pushout-square edge produced by
`EtaleRepresentabilityClassifier.exists_pushoutSquare_lTopEtaleArrows` is
`lTopEtaleArrowsSource`-coCartesian. -/
theorem isCocartesianEdge_of_exists_pushoutSquare_lTopEtaleArrows
    {e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2})}
    (hPo : IsPushoutSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
      uncurry (e ≫ lTopEtaleArrows.{u}.ι))) :
    IsCocartesianEdge lTopEtaleArrowsSource.{u} e :=
  (isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare_braiding e).2 hPo

/-! ### Section 3: Strict fiber identification `(LTop^{ét})_{X/} ≃ (Fun^{ét}(Δ¹, LTop))_X` and `#4991` fiberwise equivalence -/

private theorem simplicialJoinStdIso_zero_zero_inv_eq :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv =
      (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).inv := by
  apply (cancel_mono (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom).1
  rw [Iso.inv_hom_id]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  · have hL : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv ≫
        (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
      rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
      change HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
          (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom = _
      rw [HigherToposTheory.simplicialJoinStdIso_inl,
        ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        simplicialJoinStdIso_zero_zero_inl]
    have h0 := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hL
    rw [stdSimplex.yonedaEquiv_δ_comp] at h0
    exact h0
  · have hR : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv ≫
        (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
      rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
      change HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫
          (HigherToposTheory.simplicialJoinStdIso.{v} 0 0).hom = _
      rw [HigherToposTheory.simplicialJoinStdIso_inr,
        ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
        simplicialJoinStdIso_zero_zero_inr]
    have h1 := congrArg (fun f : (Δ[0] : SSet.{v}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hR
    rw [stdSimplex.yonedaEquiv_δ_comp] at h1
    exact h1

theorem underToArr_vertex_edge {C : SSet.{v}} (c : C _⦋0⦌)
    (y : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) C).symm
      (((simplicialUndercategoryIsoShared (SSet.const c)).hom ≫
        pointUndercategoryToFixedSourceArrows c ≫ fixedSourceArrowsInclusion c).app (op ⦋0⦌) y) =
    (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv (SSet.const c) y).val := by
  rw [← simplicialJoinStdIso_zero_zero_inv_eq]
  let underToArr := (simplicialUndercategoryIsoShared (SSet.const c)).hom ≫
    pointUndercategoryToFixedSourceArrows c ≫ fixedSourceArrowsInclusion c
  let a : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategory (SSet.const c) := SSet.yonedaEquiv.symm y
  let b := a ≫ (simplicialUndercategoryIsoShared (SSet.const c)).hom
  have ha0 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := yonedaEquiv_symm_app_vertex y
  have hApp : (a ≫ underToArr).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      underToArr.app (op ⦋0⦌) y := by
    rw [NatTrans.comp_app, comp_apply, ha0]
  rw [← hApp, functionSpaceVertexEquiv_symm_app_local]
  have hComp : a ≫ underToArr =
      (b ≫ pointUndercategoryToFixedSourceArrows c) ≫ fixedSourceArrowsInclusion c := by
    simp only [underToArr, b, Category.assoc]
  rw [hComp, ← fixedSourceArrowsHomEquiv_uncurry, pointUndercategoryToFixedSourceArrows_computation,
    ← Category.assoc]
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{v})).homEquiv
    (Δ[0] : SSet.{v}) (Under.mk (SSet.const c))
  have ht := simplicialJoinUnderLeft_homEquiv_app_right (e.symm b) (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))
  have he_app : e (e.symm b) = b := Equiv.apply_symm_apply e b
  rw [he_app] at ht
  rw [Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at ht
  have hb : (e.symm b).right = (simplicialUndercategoryVertexEquiv (SSet.const c) y).val := by
    rw [← ht]
    change ((a ≫ (simplicialUndercategoryIsoShared (SSet.const c)).hom).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))).right = _
    have ha : a.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v}))) = y := by
      have hpt : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hpt]; exact ha0
    rw [NatTrans.comp_app, comp_apply, ha, simplicialUndercategoryIsoShared_hom_app_right,
      simplicialUndercategoryVertexEquiv_apply_val,
      simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
  have h : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      cylinderToPrefixPointJoin 0 =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    let iso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0
    have hTerm : SSet.const (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm]
    have he : (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from _) ≫
        cylinderToPrefixPointJoin 0) ≫ iso.hom = 𝟙 _ := by
      rw [Category.assoc, cylinderToPrefixPointJoin_zero_comp_std, lift_fst]
    exact ((Iso.eq_comp_inv iso).2 he).trans (Category.id_comp _)
  change (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    cylinderToPrefixPointJoin 0) ≫ (e.symm b).right = _
  rw [hb, h]

/-- Commutativity in `C.HomotopyCategory` of the uncurried square of an edge in `Fun(Δ¹, C)`. -/
private theorem homMk_arrowEdge_square_comm {C : SSet.{v}} [C.Quasicategory]
    {a b : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌} (eA : Edge a b) :
    let f1 := Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{v}) C).symm a))
    let f2 := Edge.mk' (SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{v}) C).symm b))
    let e0 := eA.map (arrowEndpoint C 0)
    let e1 := eA.map (arrowEndpoint C 1)
    ∃ (h00 : C.δ 1 f1.edge = (arrowEndpoint C 0).app (op ⦋0⦌) a)
      (h10 : C.δ 0 f1.edge = (arrowEndpoint C 1).app (op ⦋0⦌) a)
      (h01 : C.δ 1 f2.edge = (arrowEndpoint C 0).app (op ⦋0⦌) b)
      (h11 : C.δ 0 f2.edge = (arrowEndpoint C 1).app (op ⦋0⦌) b),
      homMk (f1.ofEq h00 h10) ≫ homMk e1 = homMk e0 ≫ homMk (f2.ofEq h01 h11) := by
  intro f1 f2 e0 e1
  let σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C := uncurry (SSet.yonedaEquiv.symm eA.edge)
  let tLow : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let tHigh : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have hFace (i : Fin 3) (m : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1]) :
      C.δ i (SSet.yonedaEquiv (m ≫ σ)) = SSet.yonedaEquiv (stdSimplex.δ i ≫ m ≫ σ) :=
    (stdSimplex.yonedaEquiv_δ_comp (m ≫ σ) i).symm
  have hLow2T : stdSimplex.δ (2 : Fin 3) ≫ tLow =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
  have hLow0T : stdSimplex.δ (0 : Fin 3) ≫ tLow =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
  have hHigh2T : stdSimplex.δ (2 : Fin 3) ≫ tHigh =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
  have hHigh0T : stdSimplex.δ (0 : Fin 3) ≫ tHigh =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ tLow = stdSimplex.δ (1 : Fin 3) ≫ tHigh := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
  have haApp : (SSet.yonedaEquiv.symm eA.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a :=
    yonedaEquiv_symm_app_zero eA
  have hbApp : (SSet.yonedaEquiv.symm eA.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b :=
    yonedaEquiv_symm_app_one eA
  have hLow2 : stdSimplex.δ (2 : Fin 3) ≫ tLow ≫ σ = SSet.yonedaEquiv.symm f1.edge := by
    rw [← Category.assoc, hLow2T]
    have h2 : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
        (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) C).symm a := by
      rw [← haApp]
      exact (functionSpaceVertexEquiv_symm_app_local
        (SSet.yonedaEquiv.symm eA.edge) (stdSimplex.obj₀Equiv.symm 0)).symm
    rw [h2, Edge.mk'_edge, Equiv.symm_apply_apply]
  have hLow0 : stdSimplex.δ (0 : Fin 3) ≫ tLow ≫ σ = SSet.yonedaEquiv.symm e1.edge := by
    rw [← Category.assoc, hLow0T, ← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp]
    rfl
  have hHigh2 : stdSimplex.δ (2 : Fin 3) ≫ tHigh ≫ σ = SSet.yonedaEquiv.symm e0.edge := by
    rw [← Category.assoc, hHigh2T, ← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp]
    rfl
  have hHigh0 : stdSimplex.δ (0 : Fin 3) ≫ tHigh ≫ σ = SSet.yonedaEquiv.symm f2.edge := by
    rw [← Category.assoc, hHigh0T]
    have h2 : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
        (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) C).symm b := by
      rw [← hbApp]
      exact (functionSpaceVertexEquiv_symm_app_local
        (SSet.yonedaEquiv.symm eA.edge) (stdSimplex.obj₀Equiv.symm 1)).symm
    rw [h2, Edge.mk'_edge, Equiv.symm_apply_apply]
  have h00 : C.δ 1 f1.edge = (arrowEndpoint C 0).app (op ⦋0⦌) a := by
    have heq : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tHigh := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow ≫ σ) =
        C.δ 1 f1.edge := by
      rw [hLow2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h2 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tHigh ≫ σ) =
        C.δ 1 e0.edge := by
      rw [hHigh2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h12 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow ≫ σ) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tHigh ≫ σ) := by
      rw [← Category.assoc _ tLow σ, ← Category.assoc _ (_ ≫ tLow) σ, heq, Category.assoc,
        Category.assoc]
    exact (h1.symm.trans (h12.trans h2)).trans e0.src_eq
  have h10 : C.δ 0 f1.edge = (arrowEndpoint C 1).app (op ⦋0⦌) a := by
    have heq : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow ≫ σ) =
        C.δ 0 f1.edge := by
      rw [hLow2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h2 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow ≫ σ) =
        C.δ 1 e1.edge := by
      rw [hLow0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h12 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow ≫ σ) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow ≫ σ) := by
      rw [← Category.assoc _ tLow σ, ← Category.assoc _ (_ ≫ tLow) σ, heq, Category.assoc,
        Category.assoc]
    exact (h1.symm.trans (h12.trans h2)).trans e1.src_eq
  have h01 : C.δ 1 f2.edge = (arrowEndpoint C 0).app (op ⦋0⦌) b := by
    have heq : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tHigh =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tHigh := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tHigh ≫ σ) =
        C.δ 1 f2.edge := by
      rw [hHigh0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h2 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tHigh ≫ σ) =
        C.δ 0 e0.edge := by
      rw [hHigh2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h12 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tHigh ≫ σ) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tHigh ≫ σ) := by
      rw [← Category.assoc _ tHigh σ, ← Category.assoc _ (_ ≫ tHigh) σ, heq, Category.assoc,
        Category.assoc]
    exact (h1.symm.trans (h12.trans h2)).trans e0.tgt_eq
  have h11 : C.δ 0 f2.edge = (arrowEndpoint C 1).app (op ⦋0⦌) b := by
    have heq : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tHigh =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tHigh ≫ σ) =
        C.δ 0 f2.edge := by
      rw [hHigh0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h2 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow ≫ σ) =
        C.δ 0 e1.edge := by
      rw [hLow0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have h12 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tHigh ≫ σ) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow ≫ σ) := by
      rw [← Category.assoc _ tHigh σ, ← Category.assoc _ (_ ≫ tHigh) σ, heq, Category.assoc,
        Category.assoc]
    exact (h1.symm.trans (h12.trans h2)).trans e1.tgt_eq
  let dEdge : Edge ((arrowEndpoint C 0).app (op ⦋0⦌) a) ((arrowEndpoint C 1).app (op ⦋0⦌) b) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ tLow ≫ σ))
      (by
        have heq : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ tLow =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow := by
          apply CartesianMonoidalCategory.hom_ext <;>
            (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
        have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tLow ≫ σ) =
            C.δ 1 f1.edge := by
          rw [hLow2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc _ tLow σ,
          ← Category.assoc _ (_ ≫ tLow) σ, heq, Category.assoc, Category.assoc, h1]
        exact h00)
      (by
        have heq : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ tLow =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow := by
          apply CartesianMonoidalCategory.hom_ext <;>
            (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
        have h1 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tLow ≫ σ) =
            C.δ 0 e1.edge := by
          rw [hLow0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc _ tLow σ,
          ← Category.assoc _ (_ ≫ tLow) σ, heq, Category.assoc, Category.assoc, h1]
        exact e1.tgt_eq)
  have hCompLow : Edge.CompStruct (f1.ofEq h00 h10) e1 dEdge :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (tLow ≫ σ))
      (by rw [hFace 2 tLow, hLow2, Equiv.apply_symm_apply]; rfl)
      (by rw [hFace 0 tLow, hLow0, Equiv.apply_symm_apply])
      (by rw [hFace 1 tLow]; rfl)
  have hCompHigh : Edge.CompStruct e0 (f2.ofEq h01 h11) dEdge :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (tHigh ≫ σ))
      (by rw [hFace 2 tHigh, hHigh2, Equiv.apply_symm_apply])
      (by rw [hFace 0 tHigh, hHigh0, Equiv.apply_symm_apply]; rfl)
      (by rw [hFace 1 tHigh, ← Category.assoc _ tHigh σ, ← hDiag, Category.assoc]; rfl)
  exact ⟨h00, h10, h01, h11,
    (HomotopyCategory.homMk_comp_homMk hCompLow).trans
      (HomotopyCategory.homMk_comp_homMk hCompHigh).symm⟩

/-- The canonical comparison functor from `(LTop^{ét})_{X/}` to the strict vertex fiber of
`lTopEtaleArrowsSource.{u}` over `lTopVertex (LTopStrict.of hX)`. -/
@[expose] def etaleUndercategoryToEtaleArrowsFiber {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialUndercategory (SSet.const (EtaleSliceFunctor.etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2})) ⟶
      pullback lTopEtaleArrowsSource.{u}
        (SSet.const (lTopVertex (LTopStrict.of hX)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) := by
  let vX := lTopVertex (LTopStrict.of hX)
  let underToArr :
      simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) ⟶
        (ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2}) :=
    (simplicialUndercategoryIsoShared (SSet.const vX)).hom ≫
      pointUndercategoryToFixedSourceArrows vX ≫ fixedSourceArrowsInclusion vX
  have hRange : Subcomplex.range (EtaleSliceFunctor.etaleUndercategoryInclusion hX ≫ underToArr) ≤
      lTopEtaleArrows.{u} := by
    refine range_le_fullSubcategory_of_vertices _ _ fun y ↦ ?_
    let yL := (EtaleSliceFunctor.etaleUndercategoryInclusion hX).app (op ⦋0⦌) y
    have hMem : yL ∈ (fullSubcategory _ (EtaleSliceFunctor.IsEtaleUnderVertex hX)).obj (op ⦋0⦌) := by
      rw [← EtaleSliceFunctor.range_etaleUndercategoryInclusion hX]
      exact ⟨y, rfl⟩
    have hEt : EtaleSliceFunctor.underVertexEdge hX yL ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) :=
      (mem_fullSubcategory_obj_zero _ _).1 hMem
    change SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm (underToArr.app (op ⦋0⦌) yL)) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
    rw [underToArr_vertex_edge vX yL]
    exact hEt
  refine pullback.lift
    (Subcomplex.lift (EtaleSliceFunctor.etaleUndercategoryInclusion hX ≫ underToArr) hRange)
    (stdSimplex.isTerminalObj₀.from _) ?_
  rw [lTopEtaleArrowsSource, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
  dsimp only [underToArr]
  rw [Category.assoc, Category.assoc, fixedSourceArrowsInclusion, pullback.condition,
    SSet.comp_const, SSet.comp_const, SSet.comp_const]
  exact (SSet.comp_const _ _).symm

/-- `etaleUndercategoryToEtaleArrowsFiber hX` commutes strictly with target evaluation into
`LTop.{u}`. -/
theorem etaleUndercategoryToEtaleArrowsFiber_target {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleUndercategoryToEtaleArrowsFiber hX ≫ pullback.fst _ _ ≫ lTopEtaleArrowsTarget.{u} =
      simplicialUndercategoryProjection _ ≫ EtaleSliceFunctor.lTopEt.{u}.ι := by
  dsimp only [etaleUndercategoryToEtaleArrowsFiber]
  rw [pullback.lift_fst_assoc, lTopEtaleArrowsTarget, ← Category.assoc, Subcomplex.lift_ι,
    Category.assoc, Category.assoc, Category.assoc]
  change EtaleSliceFunctor.etaleUndercategoryInclusion hX ≫
      (simplicialUndercategoryIsoShared _).hom ≫
      (pointUndercategoryToFixedSourceArrows _ ≫ fixedSourceArrowsTarget _) = _
  rw [pointUndercategoryToFixedSourceArrows_target, simplicialUndercategoryIsoShared_projection]
  dsimp only [EtaleSliceFunctor.etaleUndercategoryInclusion]
  rw [Category.assoc]
  have hEq : ∀ (p q : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) (h : p = q),
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection q =
        simplicialUndercategoryProjection p := by
    rintro _ _ rfl; rw [eqToHom_refl, Category.id_comp]
  rw [hEq (SSet.const (EtaleSliceFunctor.etaleVertex hX) ≫ EtaleSliceFunctor.lTopEt.{u}.ι)
    (SSet.const (lTopVertex (LTopStrict.of hX)))
    (SSet.const_comp (EtaleSliceFunctor.etaleVertex hX) EtaleSliceFunctor.lTopEt.{u}.ι)]
  let pEt : (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}) :=
    SSet.const (EtaleSliceFunctor.etaleVertex hX)
  change HigherToposTheory.simplicialUndercategoryPostcomp pEt EtaleSliceFunctor.lTopEt.{u}.ι ≫
      HigherToposTheory.simplicialUndercategoryProjection (pEt ≫ EtaleSliceFunctor.lTopEt.{u}.ι) =
    HigherToposTheory.simplicialUndercategoryProjection pEt ≫ EtaleSliceFunctor.lTopEt.{u}.ι
  rw [HigherToposTheory.simplicialUndercategoryProjection_homEquiv,
    ← Category.id_comp (HigherToposTheory.simplicialUndercategoryPostcomp pEt
      EtaleSliceFunctor.lTopEt.{u}.ι),
    HigherToposTheory.simplicialUndercategoryHomEquiv_postcomp,
    ← Category.assoc, ← HigherToposTheory.simplicialUndercategoryProjection_homEquiv,
    Category.id_comp]

/-- **Unconditional fiber identification `(LTop^{ét})_{X/} ≃ (Fun^{ét}(Δ¹, LTop))_X`.**
The comparison `etaleUndercategoryToEtaleArrowsFiber hX` is a categorical equivalence for every
∞-topos `X`. -/
theorem categoricalEquivalences_etaleUndercategoryToEtaleArrowsFiber {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (etaleUndercategoryToEtaleArrowsFiber hX) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let vX := lTopVertex (LTopStrict.of hX)
  let underL := simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
  have : underL.Quasicategory := quasicategory_simplicialUndercategory (SSet.const vX)
  have : (fixedSourceArrows vX).Quasicategory := by
    have : InnerFibration (pullback.snd (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0)
        (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))) :=
      (innerFibration_iff _).2 (SSet.innerFibrations.of_isPullback
        (IsPullback.of_hasPullback (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0)
          (SSet.const vX)) ((innerFibration_iff _).1 innerFibration_arrowEndpoint_zero))
    exact quasicategory_of_innerFibration (pullback.snd _ _)
  let Φ : underL ⟶ fixedSourceArrows vX :=
    (simplicialUndercategoryIsoShared (SSet.const vX)).hom ≫
      pointUndercategoryToFixedSourceArrows vX
  have hΦ : SSet.categoricalEquivalences Φ :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_pointUndercategoryToFixedSourceArrows vX)
  let Q : ObjectProperty (fixedSourceArrows vX).HomotopyCategory := fun y ↦
    SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
        (LTop.{u} : SSet.{u + 2})).symm
      ((fixedSourceArrowsInclusion vX).app (op ⦋0⦌) (HomotopyCategory.objEquiv y))) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
  have hPQ : ∀ y : underL _⦋0⦌,
      EtaleSliceFunctor.IsEtaleUnderVertex hX (HomotopyCategory.mk y) ↔
        Q (HomotopyCategory.mk (Φ.app (op ⦋0⦌) y)) := by
    intro y
    change EtaleSliceFunctor.underVertexEdge hX y ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
          (LTop.{u} : SSet.{u + 2})).symm
        ((Φ ≫ fixedSourceArrowsInclusion vX).app (op ⦋0⦌) y)) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
    have hEq := underToArr_vertex_edge vX y
    change (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) (LTop.{u} : SSet.{u + 2})).symm
        ((Φ ≫ fixedSourceArrowsInclusion vX).app (op ⦋0⦌) y) = _ at hEq
    rw [hEq]
    dsimp only [EtaleSliceFunctor.underVertexEdge]
    rfl
  have hQiso : ∀ {y₁ y₂ : (fixedSourceArrows vX) _⦋0⦌},
      Nonempty (HomotopyCategory.mk y₁ ≅ HomotopyCategory.mk y₂) →
      (Q (HomotopyCategory.mk y₁) ↔ Q (HomotopyCategory.mk y₂)) := by
    intro y₁ y₂ ⟨iso⟩
    have : ((ihom (Δ[1] : SSet.{u + 2})).obj (LTop.{u} : SSet.{u + 2})).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let isoA := (mapHomotopyCategory (fixedSourceArrowsInclusion vX)).mapIso iso
    obtain ⟨eA, heA⟩ := exists_edge_of_homotopyCategory_hom isoA.hom
    have heAIso : IsIso (homMk eA) := heA.symm ▸ inferInstance
    let e0 := eA.map (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0)
    let e1 := eA.map (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 1)
    have he0Iso : IsIso (homMk e0) :=
      Functor.map_isIso (mapHomotopyCategory (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 0)) (homMk eA)
    have he1Iso : IsIso (homMk e1) :=
      Functor.map_isIso (mapHomotopyCategory (arrowEndpoint (LTop.{u} : SSet.{u + 2}) 1)) (homMk eA)
    obtain ⟨h00, h10, h01, h11, hComm⟩ := homMk_arrowEdge_square_comm eA
    have hClosed : ∀ {a b c d : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
        (p₁ : Edge a b) (p₂ : Edge c d) (u : Edge a c) (v : Edge b d),
        IsIso (homMk u) → IsIso (homMk v) →
        homMk p₁ ≫ homMk v = homMk u ≫ homMk p₂ →
        (p₁.edge ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) ↔
          p₂.edge ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)) := by
      intro a b c d p₁ p₂ u v hu hv hEq
      have huEt : EtaleSliceFunctor.lTopEtaleHom.{u} (homMk u) :=
        (EtaleSliceFunctor.lTopEtaleHom_homMk_iff u).2
          ((EtaleSliceFunctor.edge_mem_lTopEt_iff u).1
            (EtaleSliceFunctor.edge_mem_lTopEt_of_isIso u))
      have hvEt : EtaleSliceFunctor.lTopEtaleHom.{u} (homMk v) :=
        (EtaleSliceFunctor.lTopEtaleHom_homMk_iff v).2
          ((EtaleSliceFunctor.edge_mem_lTopEt_iff v).1
            (EtaleSliceFunctor.edge_mem_lTopEt_of_isIso v))
      obtain ⟨uInv, huInv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk u))
      have huInvIso : IsIso (homMk uInv) := huInv.symm ▸ inferInstance
      have huInvEt : EtaleSliceFunctor.lTopEtaleHom.{u} (homMk uInv) :=
        (EtaleSliceFunctor.lTopEtaleHom_homMk_iff uInv).2
          ((EtaleSliceFunctor.edge_mem_lTopEt_iff uInv).1
            (EtaleSliceFunctor.edge_mem_lTopEt_of_isIso uInv))
      obtain ⟨vInv, hvInv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk v))
      have hvInvIso : IsIso (homMk vInv) := hvInv.symm ▸ inferInstance
      have hvInvEt : EtaleSliceFunctor.lTopEtaleHom.{u} (homMk vInv) :=
        (EtaleSliceFunctor.lTopEtaleHom_homMk_iff vInv).2
          ((EtaleSliceFunctor.edge_mem_lTopEt_iff vInv).1
            (EtaleSliceFunctor.edge_mem_lTopEt_of_isIso vInv))
      rw [EtaleSliceFunctor.edge_mem_lTopEt_iff, EtaleSliceFunctor.edge_mem_lTopEt_iff,
        ← EtaleSliceFunctor.lTopEtaleHom_homMk_iff, ← EtaleSliceFunctor.lTopEtaleHom_homMk_iff]
      constructor
      · intro hp₁
        have h : homMk p₂ = homMk uInv ≫ homMk p₁ ≫ homMk v := by
          rw [huInv, hEq, IsIso.inv_hom_id_assoc]
        rw [h]
        exact EtaleSliceFunctor.isMultiplicative_lTopEtaleHom.comp_mem _ _ huInvEt
          (EtaleSliceFunctor.isMultiplicative_lTopEtaleHom.comp_mem _ _ hp₁ hvEt)
      · intro hp₂
        have h : homMk p₁ = homMk u ≫ homMk p₂ ≫ homMk vInv := by
          rw [hvInv, ← Category.assoc, ← hEq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [h]
        exact EtaleSliceFunctor.isMultiplicative_lTopEtaleHom.comp_mem _ _ huEt
          (EtaleSliceFunctor.isMultiplicative_lTopEtaleHom.comp_mem _ _ hp₂ hvInvEt)
    exact hClosed _ _ e0 e1 he0Iso he1Iso hComm
  have hSubEquiv := HigherToposTheory.AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
    (EtaleSliceFunctor.IsEtaleUnderVertex hX) Q Φ hΦ hPQ hQiso
  let liftΦ := Subcomplex.lift ((fullSubcategory underL (EtaleSliceFunctor.IsEtaleUnderVertex hX)).ι ≫ Φ)
    (range_le_fullSubcategory_of_vertices Q _ fun x ↦
      (hPQ x.val).1 ((mem_fullSubcategory_obj_zero _ x.val).1 x.property))
  have hLiftΦι : liftΦ ≫ (fullSubcategory (fixedSourceArrows vX) Q).ι =
      (fullSubcategory underL (EtaleSliceFunctor.IsEtaleUnderVertex hX)).ι ≫ Φ :=
    Subcomplex.lift_ι _ _
  let pbHomFst : (fullSubcategory (fixedSourceArrows vX) Q : SSet.{u + 2}) ⟶
      (lTopEtaleArrows.{u} : SSet.{u + 2}) :=
    Subcomplex.lift ((fullSubcategory (fixedSourceArrows vX) Q).ι ≫
        fixedSourceArrowsInclusion vX)
      (range_le_fullSubcategory_of_vertices _ _ fun z ↦
        (mem_fullSubcategory_obj_zero Q z.val).1 z.property)
  have hPbHomFstι : pbHomFst ≫ lTopEtaleArrows.{u}.ι =
      (fullSubcategory (fixedSourceArrows vX) Q).ι ≫ fixedSourceArrowsInclusion vX :=
    Subcomplex.lift_ι _ _
  let pbHom : (fullSubcategory (fixedSourceArrows vX) Q : SSet.{u + 2}) ⟶
      pullback lTopEtaleArrowsSource.{u}
        (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :=
    pullback.lift pbHomFst (stdSimplex.isTerminalObj₀.from _) (by
      rw [lTopEtaleArrowsSource, ← Category.assoc, hPbHomFstι, Category.assoc,
        fixedSourceArrowsInclusion, pullback.condition, SSet.comp_const, SSet.comp_const]
      exact (SSet.comp_const _ _).symm)
  let pbInvRaw : pullback lTopEtaleArrowsSource.{u}
        (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) ⟶
      fixedSourceArrows vX :=
    pullback.lift (pullback.fst _ _ ≫ lTopEtaleArrows.{u}.ι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  let pbInv : pullback lTopEtaleArrowsSource.{u}
        (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) ⟶
      (fullSubcategory (fixedSourceArrows vX) Q : SSet.{u + 2}) :=
    Subcomplex.lift pbInvRaw (range_le_fullSubcategory_of_vertices Q _ fun z ↦ by
      have hFst : (pbInvRaw ≫ fixedSourceArrowsInclusion vX).app (op ⦋0⦌) z =
          ((pullback.fst lTopEtaleArrowsSource.{u} (SSet.const vX)).app (op ⦋0⦌) z).val := by
        dsimp only [pbInvRaw]
        rw [fixedSourceArrowsInclusion, pullback.lift_fst]
        rfl
      change SSet.yonedaEquiv ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2})
          (LTop.{u} : SSet.{u + 2})).symm
        ((pbInvRaw ≫ fixedSourceArrowsInclusion vX).app (op ⦋0⦌) z)) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
      rw [hFst]
      exact (mem_fullSubcategory_obj_zero _ _).1
        ((pullback.fst lTopEtaleArrowsSource.{u} (SSet.const vX)).app (op ⦋0⦌) z).property)
  have hPbInvι : pbInv ≫ (fullSubcategory (fixedSourceArrows vX) Q).ι = pbInvRaw :=
    Subcomplex.lift_ι _ _
  let pbIso :
      (fullSubcategory (fixedSourceArrows vX) Q : SSet.{u + 2}) ≅
        pullback lTopEtaleArrowsSource.{u}
          (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :=
    { hom := pbHom
      inv := pbInv
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory (fixedSourceArrows vX) Q).ι).1
        rw [Category.assoc, hPbInvι, Category.id_comp]
        apply pullback.hom_ext
        · dsimp only [pbInvRaw, pbHom]
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hPbHomFstι]
          rfl
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · dsimp only [pbHom]
          rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply (cancel_mono lTopEtaleArrows.{u}.ι).1
          rw [Category.assoc, hPbHomFstι, ← Category.assoc, hPbInvι]
          dsimp only [pbInvRaw]
          rw [fixedSourceArrowsInclusion, pullback.lift_fst]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hFactor :
      etaleUndercategoryToEtaleArrowsFiber hX =
        (EtaleSliceFunctor.etaleUndercategoryIsoFullSub hX).hom ≫ liftΦ ≫ pbIso.hom := by
    apply pullback.hom_ext
    · apply (cancel_mono lTopEtaleArrows.{u}.ι).1
      dsimp only [etaleUndercategoryToEtaleArrowsFiber, pbIso, pbHom]
      rw [pullback.lift_fst, Subcomplex.lift_ι, Category.assoc, Category.assoc, Category.assoc,
        pullback.lift_fst_assoc, hPbHomFstι, ← Category.assoc liftΦ, hLiftΦι, Category.assoc,
        ← Category.assoc (EtaleSliceFunctor.etaleUndercategoryIsoFullSub hX).hom,
        EtaleSliceFunctor.etaleUndercategoryIsoFullSub_hom_ι]
      dsimp only [Φ]
      rw [Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso pbIso.hom := Iso.isIso_hom pbIso
  rw [hFactor]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hSubEquiv (categoricalEquivalences.of_isIso pbIso.hom))

/-- The canonical composite comparison functor
`Xᵒᵖ ⟶ (LTop^{ét})_{X/} ⟶ (Fun^{ét}(Δ¹, LTop))_X` from `(sliceBase X)ᵒᵖ` into the strict vertex
fiber of `lTopEtaleArrowsSource.{u}` over `X`. -/
@[expose] def sliceOpToEtaleArrowsFiber {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (EtaleSliceFunctor.sliceBase X).op ⟶
      pullback lTopEtaleArrowsSource.{u}
        (SSet.const (lTopVertex (LTopStrict.of hX)) :
          (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :=
  EtaleSliceFunctor.etaleSliceFunctor hX ≫ etaleUndercategoryToEtaleArrowsFiber hX

/-- **`#4991` fiberwise equivalence for `lTopEtaleArrowsSource.{u}`.**
Given full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor hX`, the canonical functor
`sliceOpToEtaleArrowsFiber hX : (sliceBase X)ᵒᵖ ⟶ (Fun^{ét}(Δ¹, LTop))_X` is a categorical
equivalence. -/
theorem categoricalEquivalences_sliceOpToEtaleArrowsFiber {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX)) :
    SSet.categoricalEquivalences (sliceOpToEtaleArrowsFiber hX) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful hX hFF)
    (categoricalEquivalences_etaleUndercategoryToEtaleArrowsFiber hX)

/-- Given global `#4991` full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor`, every strict
vertex fiber of `lTopEtaleArrowsSource.{u}` is categorically equivalent to `(sliceBase X)ᵒᵖ` for
the ∞-topos `X` at that vertex, hence is an essentially `(u + 1)`-small quasicategory. -/
theorem isEssentiallySmallQuasicategory_lTopEtaleArrowsSource_fiber
    (hFF : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX))
    (s : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :
    IsEssentiallySmallQuasicategory.{u + 1} (pullback lTopEtaleArrowsSource.{u} s) := by
  let v := SSet.yonedaEquiv s
  let X := lTopStrictOfVertex v
  have hX : lTopVertex X = v := lTopVertex_lTopStrictOfVertex v
  have hs : s = SSet.const (lTopVertex X) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, hX]
  rw [hs]
  have : X.val.1.Quasicategory := X.val.2
  have : X.val.1.op.Quasicategory := quasicategory_op
  rw [isEssentiallySmallQuasicategory_iff_exists_ulift]
  refine ⟨⟨X.val.1.op, inferInstance⟩,
    (HigherToposTheory.uliftOpIso.{u + 1, u + 2} X.val.1).inv ≫
      sliceOpToEtaleArrowsFiber X.property, ?_⟩
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_sliceOpToEtaleArrowsFiber X.property (hFF X.property)))

/-- **Global classification of `lTopEtaleArrowsSource.{u}` as a large coCartesian fibration.**
Given only global `#4991` full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor`, the
coCartesian fibration `lTopEtaleArrowsSource.{u} : Fun^{ét}(Δ¹, LTop) ⟶ LTop` admits a global
classifying functor `χ : LTop.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_classifiesLargeCocartesianFibration_lTopEtaleArrowsSource
    (hFF : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX)) :
    ∃ χ : (LTop.{u} : SSet.{u + 2}) ⟶ largeCatInfinity.{u},
      ClassifiesLargeCocartesianFibration lTopEtaleArrowsSource.{u} χ :=
  (exists_classifiesLargeCocartesianFibration_iff isCocartesianFibration_lTopEtaleArrowsSource).2
    (isEssentiallySmallQuasicategory_lTopEtaleArrowsSource_fiber hFF)

/-! ### Section 4: Global `CoherentSliceClassifier.{u}` and wiring into `EtaleRepresentabilityClassifier` + `EtaleRepresentabilityAssembly` -/

/-- **Unconditional canonical global `CoherentSliceClassifier.{u}`** on `lTopEtaleArrows.{u}`,
discharging `IsCocartesianFibration lTopEtaleArrowsSource.{u}` unconditionally. -/
@[expose] def canonicalCoherentSliceClassifier : CoherentSliceClassifier.{u} :=
  coherentSliceClassifier_of_etaleArrows isCocartesianFibration_lTopEtaleArrowsSource.{u}

/-- Unconditional discharge of the `hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}`
hypothesis in `CoherentSliceClassifier.categoricalEquivalences_comparison`. -/
theorem categoricalEquivalences_comparison_of_coherentSliceClassifier
    (C : CoherentSliceClassifier.{u}) :
    SSet.categoricalEquivalences C.comparison :=
  C.categoricalEquivalences_comparison isCocartesianFibration_lTopEtaleArrowsSource.{u}

/-- **General `#4991` + pushout-square constructor for `CoherentSliceClassifier.{u}`.**
Given any coCartesian family `p : A ⟶ LTop` with left-adjoint initial section `s ⊣ p`, slice
classifier `χ : A ⟶ LTop`, and over-`LTop` comparison `T : A ⟶ Fun^{ét}(Δ¹, LTop)` such that:
1. `T` carries `p`-coCartesian edges to pushout squares in `LTop.{u}`, and
2. for every ∞-topos `X`, the strict vertex fiber map `baseChangeMap hSrc (SSet.const vX)` is
   identified up to equivalence with `sliceOpToEtaleArrowsFiber hX` (i.e. factors through
   `EtaleSliceFunctor.etaleSliceFunctor hX` via an equivalence `eX : A_X ≃ (sliceBase X)ᵒᵖ`),
global `#4991` full faithfulness discharges both `preserves_cocartesian` and
`fiber_comparison_equiv`, yielding a `CoherentSliceClassifier.{u}` whose comparison `T` is a
categorical equivalence over `LTop.{u}`. -/
def coherentSliceClassifier_of_sliceFactoring
    (hFF : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX))
    (total : SSet.{u + 2})
    (proj : total ⟶ (LTop.{u} : SSet.{u + 2}))
    (isCocartesian : IsCocartesianFibration proj)
    (initialSection : (LTop.{u} : SSet.{u + 2}) ⟶ total)
    (section_proj : initialSection ≫ proj = 𝟙 (LTop.{u} : SSet.{u + 2}))
    (isLeftAdjoint : IsQuasicategoryLeftAdjoint initialSection proj)
    (classifier : total ⟶ (LTop.{u} : SSet.{u + 2}))
    (classifier_section : AreHomotopic (initialSection ≫ classifier) (𝟙 (LTop.{u} : SSet.{u + 2})))
    (comparison : total ⟶ (lTopEtaleArrows.{u} : SSet.{u + 2}))
    (comparison_source : comparison ≫ lTopEtaleArrowsSource.{u} = proj)
    (comparison_target : comparison ≫ lTopEtaleArrowsTarget.{u} = classifier)
    (hPushout : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ total,
      IsCocartesianEdge proj e →
      IsPushoutSquare (uncurry (e ≫ comparison ≫ lTopEtaleArrows.{u}.ι)))
    (hFiberFactor : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      ∃ eX : (EtaleSliceFunctor.sliceBase X).op ⟶
          pullback proj (SSet.const (lTopVertex (LTopStrict.of hX))),
        SSet.categoricalEquivalences eX ∧
        AreHomotopic (eX ≫ baseChangeMap comparison_source
          (SSet.const (lTopVertex (LTopStrict.of hX)))) (sliceOpToEtaleArrowsFiber hX)) :
    CoherentSliceClassifier.{u} where
  total := total
  proj := proj
  isCocartesian := isCocartesian
  initialSection := initialSection
  section_proj := section_proj
  isLeftAdjoint := isLeftAdjoint
  classifier := classifier
  classifier_section := classifier_section
  comparison := comparison
  comparison_source := comparison_source
  comparison_target := comparison_target
  preserves_cocartesian := fun e he ↦
    (isCocartesianEdge_lTopEtaleArrowsSource_iff_isPushoutSquare (e ≫ comparison)).2
      (by simpa only [Category.assoc] using hPushout e he)
  fiber_comparison_equiv := fun s ↦ by
    let v := SSet.yonedaEquiv s
    let X := lTopStrictOfVertex v
    let cX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
      SSet.const (lTopVertex (LTopStrict.of X.property))
    have hs : s = cX := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact (lTopVertex_lTopStrictOfVertex v).symm
    have key : ∀ (s' : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})),
        s' = cX → SSet.categoricalEquivalences (baseChangeMap comparison_source s') := by
      rintro _ rfl
      obtain ⟨eX, heX, hHom⟩ := hFiberFactor X.property
      have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
      have : (pullback proj cX).Quasicategory := by
        have hIn : InnerFibration (pullback.snd proj cX) :=
          (innerFibration_iff _).2 (SSet.innerFibrations.of_isPullback
            (IsPullback.of_hasPullback proj cX)
            ((innerFibration_iff _).1
              ((isCocartesianFibration_iff_exists_isCocartesianEdge proj).1 isCocartesian).1))
        exact quasicategory_of_innerFibration (pullback.snd _ _)
      have : (pullback lTopEtaleArrowsSource.{u} cX).Quasicategory := by
        have hIn : InnerFibration (pullback.snd lTopEtaleArrowsSource.{u} cX) :=
          (innerFibration_iff _).2 (SSet.innerFibrations.of_isPullback
            (IsPullback.of_hasPullback lTopEtaleArrowsSource.{u} cX)
            ((innerFibration_iff _).1 innerFibration_lTopEtaleArrowsSource))
        exact quasicategory_of_innerFibration (pullback.snd _ _)
      have hCompEquiv : SSet.categoricalEquivalences (eX ≫ baseChangeMap comparison_source cX) :=
        (categoricalEquivalences_iff_of_areHomotopic hHom).2
          (categoricalEquivalences_sliceOpToEtaleArrowsFiber X.property (hFF X.property))
      exact categoricalEquivalences.of_precomp _ _ heX hCompEquiv
    exact key s hs

/-- **Wired étale representability bridge summary (for any `C : CoherentSliceClassifier.{u}`).**
Discharges `hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}` unconditionally in
`EtaleRepresentabilityAssembly.etaleRepresentability_classifier_and_transport_summary`. -/
theorem etaleRepresentability_bridge_summary_of_classifier
    (C : CoherentSliceClassifier.{u})
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX))
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedPrismData.{u} α hX d gρ m) :
    SSet.categoricalEquivalences (EtaleSliceFunctor.etaleSliceFunctor hX) ∧
      SSet.categoricalEquivalences (sliceOpToEtaleArrowsFiber hX) ∧
      SSet.categoricalEquivalences C.comparison ∧
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      (∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1})))) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) := by
  obtain ⟨hSlice, hComp, hEq, hPt, hSheaf, hHom, hTrans⟩ :=
    etaleRepresentability_classifier_and_transport_summary C
      isCocartesianFibration_lTopEtaleArrowsSource.{u} hUniv hX hFF htX d P
  exact ⟨hSlice, categoricalEquivalences_sliceOpToEtaleArrowsFiber hX hFF,
    hComp, hEq, hPt, hSheaf, hHom, hTrans⟩

/-- **Wired `#4991`-only étale representability bridge summary.**
Discharges BOTH `C : CoherentSliceClassifier.{u}` (via `canonicalCoherentSliceClassifier`) AND
`hE : IsCocartesianFibration lTopEtaleArrowsSource.{u}` (via
`isCocartesianFibration_lTopEtaleArrowsSource`), requiring only `#4991`'s full faithfulness and the
chosen-lift prism data. -/
theorem etaleRepresentability_bridge_summary
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX))
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α hX tX η)
    {H : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
    {gρ : ((ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1}).Edge H (edgeTgt α).val}
    {m : MarkedArrowOver (lTopEdgeUnderlying.{u} α) gρ}
    (P : EtaleMarkedPrismData.{u} α hX d gρ m) :
    IsCocartesianFibration lTopEtaleArrowsSource.{u} ∧
      SSet.categoricalEquivalences (EtaleSliceFunctor.etaleSliceFunctor hX) ∧
      SSet.categoricalEquivalences (sliceOpToEtaleArrowsFiber hX) ∧
      SSet.categoricalEquivalences canonicalCoherentSliceClassifier.{u}.comparison ∧
      IsEquivalenceEdge (SSet.yonedaEquiv.symm m.hom.edge) ∧
      (∀ v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (m.hom.map (evalAtVertex v spaces.{u + 1})))) ∧
      IsLTopSheaf.{u}
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H) ∧
      AreHomotopic
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm H)
        ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
          (edgeSrc α).val) ∧
      (∀ {Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) (V : Y _⦋0⦌),
        let : Y.Quasicategory := f.sourceTopos.quasicategory
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) d.repObj)
        let L := (largeGeometricMorphism.{u} f).inverseImage
        let evV := evalLargeSheaf.{u} Y V
        ∃ tr : EtaleTransportData.{u} α f d,
          IsPullbackSquare (tr.squareY ≫ evV) ∧
          IsFinal spaces.{u + 1} (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) tX)) ∧
          Nonempty (SSet.HomotopyCategory.mk (evV.app (op ⦋0⦌) (L.app (op ⦋0⦌) d.fiber)) ≅
            SSet.HomotopyCategory.mk
              (spaces.ofKan
                (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) d.repObj)))))) :=
  ⟨isCocartesianFibration_lTopEtaleArrowsSource.{u},
    etaleRepresentability_bridge_summary_of_classifier canonicalCoherentSliceClassifier.{u}
      hUniv hX hFF htX d P⟩

end

end HigherToposTheory.EtaleRepresentabilityClassifierBridge
