module

public import HigherToposTheory.Chapter7.ProOpenInverseImage

import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter7.MonotoneCollage
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter7.ProOpenInverseImage

import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.OpenRestriction
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.PosetColocalization

/-!
# The collapse unit for pro-open restriction

The collage used to compute inverse images along pro-open inclusions has a collapse onto the
compact opens of the core. Its counit on the underlying posets induces a unit on presheaves
via precomposition on opposite nerves. The mixed edge at an ambient compact open runs from
that open to its literal trace in the core. Restricting the collapse unit along the chosen
pointwise extension gives the unit on compact-open presheaves and compact-open sheaves.

This is part of the pro-open inverse image computation (Hub #4676 and #4112), toward HTT 7.3.6.12.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

open MonotoneCollage

universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X]
variable (𝓕 : CompactOpenFilter X)

private theorem targetCollapse_le (x : MonotoneCollage 𝓕.trace) :
    targetHom 𝓕.trace (collapseOrderHom 𝓕.trace x) ≤ x := by
  cases x with
  | source U => exact target_le_source.2 (le_refl (𝓕.trace U))
  | target K => exact target_le_target.2 (le_refl K)

private abbrev targetNerve := nerveMap (targetHom 𝓕.trace).monotone.functor.op
private abbrev collapseNerve := nerveMap (collapseOrderHom 𝓕.trace).monotone.functor.op

private abbrev collapseCylinder :=
  counitCylinder (targetHom 𝓕.trace) (collapseOrderHom 𝓕.trace) (𝓕.targetCollapse_le)

private theorem targetNerve_comp_collapseNerve :
    𝓕.targetNerve ≫ 𝓕.collapseNerve = 𝟙 _ :=
  congrArg nerveMap (CategoryTheory.Functor.ext (G := 𝟭 _) (fun _ ↦ rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem targetNerve_whisker_collapseCylinder :
    (𝓕.targetNerve ▷ (Δ[1] : SSet.{u + 1})) ≫ 𝓕.collapseCylinder =
      fst _ _ ≫ 𝓕.targetNerve := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (𝓕.targetCollapse_le)
    (op (target (z.1.obj k).unop))
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim id id

private theorem collapseCylinder_comp_collapseNerve :
    𝓕.collapseCylinder ≫ 𝓕.collapseNerve = fst _ _ ≫ 𝓕.collapseNerve := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (𝓕.targetCollapse_le) (z.1.obj k)
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim
    (congrArg (collapseOrderHom 𝓕.trace).monotone.functor.op.obj)
    (congrArg (collapseOrderHom 𝓕.trace).monotone.functor.op.obj)

/-- The unit transformation on presheaves of spaces induced by the original collapse cylinder. -/
noncomputable def collapsePrecompositionUnit :
    AdjunctionUnitTransformation
      ((MonoidalClosed.pre (nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u})
      ((MonoidalClosed.pre (nerveMap (collapseOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}) := by
  refine simplicialHomotopyOfCylinder (IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _) ?_ ?_
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl,
      show SSet.ι₀ ≫ 𝓕.collapseCylinder = 𝟙 _ from ι₀_nerveNatTransCylinder _,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl,
      show SSet.ι₁ ≫ 𝓕.collapseCylinder = 𝓕.collapseNerve ≫ 𝓕.targetNerve from
        ι₁_nerveNatTransCylinder _, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- The prescribed transformation is a unit for the collapse adjunction. -/
theorem collapsePrecompositionUnit_isUnit : 𝓕.collapsePrecompositionUnit.IsUnit := by
  let : ((ihom (nerve (MonotoneCollage 𝓕.trace)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine 𝓕.collapsePrecompositionUnit.isUnit_of_strict ?_ ?_ ?_
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, 𝓕.targetNerve_comp_collapseNerve,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · change IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ ≫
        (MonoidalClosed.pre 𝓕.targetNerve).app _ = _
    rw [IrreducibleSpaceShape.preCylinder_pre, 𝓕.targetNerve_whisker_collapseCylinder,
      IrreducibleSpaceShape.preCylinder_fst]
  · change ((MonoidalClosed.pre 𝓕.collapseNerve).app _ ▷ (Δ[1] : SSet.{u + 1})) ≫
        IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ = _
    rw [IrreducibleSpaceShape.pre_preCylinder, 𝓕.collapseCylinder_comp_collapseNerve,
      IrreducibleSpaceShape.preCylinder_fst]

private theorem collapseCylinder_source (U : CompactOpen X) :
    cylinderEdge 𝓕.collapseCylinder (posetOpVertex (source U)) =
      (nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl (𝓕.trace U)))).op)).edge :=
  WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the prescribed unit at an original compact open gives the mixed collage
edge from that open to its trace. -/
theorem collapsePrecompositionUnit_evalSource
    (G : nerve (MonotoneCollage 𝓕.trace)ᵒᵖ ⟶ spaces.{u}) (U : CompactOpen X) :
    ((𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} G)).map
      (evalAtVertex (posetOpVertex (source U)) spaces.{u})).edge =
    (posetRestrictionEdge G (target_le_source.2 (le_refl (𝓕.trace U)))).edge := by
  rw [Edge.map_edge, show (𝓕.collapsePrecompositionUnit.component
      (functionSpaceVertexEquiv _ spaces.{u} G)).edge =
      cylinderEdge 𝓕.collapsePrecompositionUnit.h (functionSpaceVertexEquiv _ spaces.{u} G)
    from SSet.yonedaEquiv.symm.injective (by
      rw [AdjunctionUnitTransformation.component_yoneda, cylinderEdge, Equiv.symm_apply_apply]), ← cylinderEdge_comp]
  change cylinderEdge (IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ ≫
    evalAtVertex (posetOpVertex (source U)) spaces.{u}) _ = _
  rw [cylinderEdge_preCylinder, Equiv.symm_apply_apply, 𝓕.collapseCylinder_source]
  unfold posetRestrictionEdge
  rfl

/-! ### The prescribed unit on the compact-open site -/

variable [Small.{u} X]

open HigherToposTheory.FullInclusionKanExtension in
set_option maxHeartbeats 1200000 in
private theorem chosenSourceAdjunction (𝓕 : CompactOpenFilter X) :
    IsQuasicategoryLeftAdjoint 𝓕.extension
      ((MonoidalClosed.pre (nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}) := by
  let C := nerve (CompactOpen X)ᵒᵖ
  let B := nerve (MonotoneCollage 𝓕.trace)ᵒᵖ
  let P := posetObjProp (IsSource 𝓕.trace)
  let A := (fullSubcategory B P : SSet.{u + 1})
  let j := (fullSubcategory B P).ι
  let D := spaces.{u}
  let p := terminal.from D
  let G := terminal.from B
  let eA := terminalSectionSpaceIso (D := D) (j ≫ G)
  let eB := terminalSectionSpaceIso (D := D) G
  let q := sectionSpaceRestriction j p G
  let o : C ≅ A := sourceIso 𝓕.trace
  let k := (MonoidalClosed.pre o.hom).app D
  let r := (MonoidalClosed.pre (nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app D
  have hr : eB.hom ≫ r = q ≫ eA.hom ≫ k := by
    rw [← Category.assoc q, terminalSectionSpaceIso_restriction, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, sourceIso_hom_ι]
  let kIso : (ihom A).obj D ≅ (ihom C).obj D :=
    { hom := k
      inv := (MonoidalClosed.pre o.inv).app D
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }
  let e : (sectionSpace p (j ≫ G)) ≅ (ihom C).obj D := eA ≪≫ kIso
  let s := e.hom ≫ 𝓕.extension ≫ eB.inv
  have hs : s ≫ q = 𝟙 _ := by
    apply (cancel_mono e.hom).1
    change (e.hom ≫ 𝓕.extension ≫ eB.inv) ≫ q ≫ e.hom = 𝟙 _ ≫ e.hom
    rw [show q ≫ e.hom = eB.hom ≫ r from hr.symm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
    rw [𝓕.extension_comp_pre_source, Category.comp_id]
  let t : sectionSpace p (j ≫ G) ⟶ (pointwiseExtensions P p G : SSet.{u + 1}) :=
    Subcomplex.lift s (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let x := s.app (op ⦋0⦌) v
      let F := (functionSpaceVertexEquiv C D).symm (e.hom.app (op ⦋0⦌) v)
      have hdiagram : (strictSectionVertexEquiv p G x).val = 𝓕.extensionDiagram F := by
        apply (functionSpaceVertexEquiv B D).injective
        rw [strictSectionVertex_projection]
        change eB.hom.app (op ⦋0⦌) (s.app (op ⦋0⦌) v) = _
        have hx : s ≫ eB.hom = e.hom ≫ 𝓕.extension := by simp [s, Category.assoc]
        have h := ConcreteCategory.congr_hom (congr_app hx (op ⦋0⦌)) v
        rw [CompactOpenFilter.extensionDiagram, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h
      change IsPointwiseRelativeLeftKanExtension P
        (j ≫ (strictSectionVertexEquiv p G x).val) p G (strictSectionVertexEquiv p G x).val
      rw [hdiagram]
      refine ⟨rfl, terminal.hom_ext _ _, fun z ↦ ?_⟩
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
      exact (isPointwiseLeftKan_posetObjProp_iff _ _).2
        (fun y _ ↦ 𝓕.isColimitDiagram_extensionDiagram F y) z)
  have ht : t ≫ (pointwiseExtensions P p G).ι = s := Subcomplex.lift_ι _ _
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have htq : t ≫ (pointwiseExtensions P p G).ι ≫ q = 𝟙 _ := by
    rw [← Category.assoc t, ht, hs]
  let : FunctorToTypes.Small.{u} B := small_nerve_op
  have hPointwise : HasPointwiseExtensions P p G :=
    SmallLeftKanAdjoint.hasPointwiseExtensions_of_admitsSmallColimits P
      exists_colimitDiagram_spaces
  have htriv : trivialKanFibrations ((pointwiseExtensions P p G).ι ≫ q) := by
    change trivialKanFibrations ((pointwiseExtensions P p G).ι ≫
      sectionSpaceRestriction j p G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_pointwiseRestriction P p G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P p G hPointwise).hom)
  have hlift : (MorphismProperty.monomorphisms SSet).rlp
      ((pointwiseExtensions P p G).ι ≫ q) := by
    rwa [SSet.rlp_monomorphisms]
  have himg := pointwiseExtensionSection_essImage P p G hp t htq hlift
  rw [ht] at himg
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (pointwiseKanExtensionSection_isLeftAdjoint P p G hp s hs himg).of_endpointIso
    e.symm eB.symm (by simp [s]) (by
      change eB.inv ≫ q = r ≫ e.inv
      have he : eB.hom ≫ r = q ≫ e.hom := hr
      calc
        eB.inv ≫ q = eB.inv ≫ (q ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
        _ = r ≫ e.inv := by simp [← he, Category.assoc])

-- The right adjoint on homs represents the unit of a strict section.
set_option backward.isDefEq.respectTransparency false in
private theorem strictSourceReceiver {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {s : A ⟶ B} {r : B ⟶ A} (hs : s ≫ r = 𝟙 A)
    (η : AdjunctionUnitTransformation s r) (hη : η.IsUnit)
    (x : A _⦋0⦌) (y : B _⦋0⦌) :
    Function.Bijective (fun φ :
        HomotopyCategory.mk (s.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y ↦
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x)).symm ≫
        (mapHomotopyCategory r).map φ) := by
  have hfun : hoFunctor.map s ≫ hoFunctor.map r = 𝟙 (hoFunctor.obj A) := by
    rw [← hoFunctor.map_comp, hs, hoFunctor.map_id]
  have hcat : mapHomotopyCategory s ⋙ mapHomotopyCategory r = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor hfun
  refine CoveringSievePlus.strictSection_map_bijective _ _ hcat (CoveringSievePlus.hoUnit η)
    (HomotopyCategory.mk x) ?_ (HomotopyCategory.mk y)
  intro z
  obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  rw [CoveringSievePlus.hoUnit_app]
  exact η.bijective_component_comp hη x z


private theorem strictIdentityUnit_component_class {A B : SSet.{u}} {s : A ⟶ B} {r : B ⟶ A}
    (hs : s ≫ r = 𝟙 A) (x : A _⦋0⦌) :
    homMk ((IrreducibleSpaceShape.strictIdentityUnit hs).component x) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x)).symm := by
  let hx : (s ≫ r).app (op ⦋0⦌) x = x := ConcreteCategory.congr_hom (congr_app hs _) x
  have he : (IrreducibleSpaceShape.strictIdentityUnit hs).component x = (Edge.id x).ofEq rfl hx.symm := by
    apply Edge.ext
    apply yonedaEquiv.symm.injective
    rw [AdjunctionUnitTransformation.component_yoneda]
    have h := CartesianMonoidalCategory.lift_fst (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))
    change _ = yonedaEquiv.symm (Edge.id x).edge
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
    exact h
  rw [he]
  have id_class {b : A _⦋0⦌} (h : x = b) :
      homMk ((Edge.id x).ofEq rfl h) = eqToHom (congrArg HomotopyCategory.mk h) := by
    subst b
    exact HomotopyCategory.homMk_id x
  exact id_class hx.symm

-- For an adjoint strict section, the identity transformation is a unit.
set_option backward.isDefEq.respectTransparency false in
private theorem strictIdentityUnitReceiver {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {s : A ⟶ B} {r : B ⟶ A} (hs : s ≫ r = 𝟙 A)
    (hadj : IsQuasicategoryLeftAdjoint s r) :
    (IrreducibleSpaceShape.strictIdentityUnit hs).IsUnit := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation s r).1 hadj
  apply hadj.isUnit_of_bijective_component_comp
  intro x y
  rw [strictIdentityUnit_component_class]
  exact strictSourceReceiver hs η hη x y


private abbrev preSource :=
  (MonoidalClosed.pre (nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}

private abbrev preTrace := (MonoidalClosed.pre (nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}

omit [Small.{u} X] in
private theorem preCollapse_comp_preSource :
    (MonoidalClosed.pre 𝓕.collapseNerve).app spaces.{u} ≫ 𝓕.preSource = 𝓕.preTrace := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  rfl

private noncomputable def traceCompositeUnit :
    AdjunctionUnitTransformation 𝓕.traceExtension
      ((MonoidalClosed.pre 𝓕.collapseNerve).app spaces.{u} ≫ 𝓕.preSource) := by
  let W := 𝓕.collapsePrecompositionUnit.whiskered 𝓕.extension 𝓕.preSource
  exact simplicialHomotopyOfCylinder W.h (W.h₀.trans 𝓕.extension_comp_pre_source) W.h₁

set_option backward.isDefEq.respectTransparency false in
private theorem traceCompositeUnit_isUnit :
    𝓕.traceCompositeUnit.IsUnit := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (MonotoneCollage 𝓕.trace)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h := strictIdentityUnitReceiver 𝓕.extension_comp_pre_source (chosenSourceAdjunction 𝓕)
  refine h.comp 𝓕.collapsePrecompositionUnit_isUnit 𝓕.traceCompositeUnit fun x ↦ ?_
  rw [strictIdentityUnit_component_class]
  have he :
      ((𝓕.collapsePrecompositionUnit.component (𝓕.extension.app (op ⦋0⦌) x)).map
        𝓕.preSource).edge = (𝓕.traceCompositeUnit.component x).edge :=
    (𝓕.collapsePrecompositionUnit.whiskered_component 𝓕.extension 𝓕.preSource x).symm
  simpa only [eqToHom_refl, Category.comp_id] using
    eqToHom_homMk_eqToHom _ _ he _ rfl

/-- The unit on ambient compact-open presheaves obtained by restricting the original collage
collapse unit along the chosen extension and then along the inclusion of the source. -/
noncomputable def tracePrecompositionUnit :
    AdjunctionUnitTransformation 𝓕.traceExtension
      ((MonoidalClosed.pre (nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}) :=
  𝓕.traceCompositeUnit.ofEqRight 𝓕.preCollapse_comp_preSource

/-- The trace unit is the composite of the strict source unit and the collapse unit. -/
theorem tracePrecompositionUnit_isUnit : 𝓕.tracePrecompositionUnit.IsUnit :=
  𝓕.traceCompositeUnit_isUnit.ofEqRight _

set_option backward.isDefEq.respectTransparency false in
/-- The trace unit evaluates to the same mixed edge as the original collapse unit. -/
theorem tracePrecompositionUnit_eval
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (U : CompactOpen X) :
    ((𝓕.tracePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} F₀)).map
      (evalAtVertex (posetOpVertex U) spaces.{u})).edge =
      (posetRestrictionEdge (𝓕.extensionDiagram F₀) (target_le_source.2 (le_refl (𝓕.trace U)))).edge := by
  let x := functionSpaceVertexEquiv _ spaces.{u} F₀
  let G := 𝓕.extensionDiagram F₀
  have hG : 𝓕.extension.app (op ⦋0⦌) x = functionSpaceVertexEquiv _ spaces.{u} G :=
    (Equiv.apply_symm_apply _ _).symm
  have he :
      (𝓕.tracePrecompositionUnit.component x).edge =
        ((𝓕.collapsePrecompositionUnit.component (𝓕.extension.app (op ⦋0⦌) x)).map
          𝓕.preSource).edge := by
    change (Edge.ofSimplicialObjectHomotopy
      (𝓕.collapsePrecompositionUnit.whiskered 𝓕.extension 𝓕.preSource).toSimplicialObjectHomotopy x).edge = _
    exact 𝓕.collapsePrecompositionUnit.whiskered_component 𝓕.extension 𝓕.preSource x
  rw [Edge.map_edge, he, hG, Edge.map_edge]
  have hev : 𝓕.preSource ≫ evalAtVertex (posetOpVertex U) spaces.{u} =
      evalAtVertex (posetOpVertex (MonotoneCollage.source U)) spaces.{u} := by
    unfold preSource
    rw [evalAtVertex_pre]
    congr 1
  change ((𝓕.preSource ≫ evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌))
    (𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} G)).edge = _
  rw [hev]
  exact 𝓕.collapsePrecompositionUnit_evalSource G U

private theorem exists_compactOpenUnit :
    ∃ θ : AdjunctionUnitTransformation 𝓕.compactOpenExtension 𝓕.compactOpenTrace,
      θ.IsUnit ∧
      θ.h ≫ (compactOpenSheaves X spaces.{u}).ι =
        (compactOpenSheaves X spaces.{u}).ι ▷ Δ[1] ≫ 𝓕.tracePrecompositionUnit.h := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨θ, hθ⟩ := 𝓕.tracePrecompositionUnit.exists_restrict_fullSubcategories
    𝓕.compactOpenExtension_ι 𝓕.compactOpenTrace_ι
  exact ⟨θ, 𝓕.tracePrecompositionUnit_isUnit.restrict_fullSubcategories 𝓕.compactOpenExtension_ι
    𝓕.compactOpenTrace_ι θ hθ, hθ⟩

/-- The original collapse unit restricted to compact-open sheaves. -/
noncomputable def compactOpenUnit :
    AdjunctionUnitTransformation 𝓕.compactOpenExtension 𝓕.compactOpenTrace :=
  𝓕.exists_compactOpenUnit.choose

/-- The original collapse unit is still a unit on compact-open sheaves. -/
theorem compactOpenUnit_isUnit : 𝓕.compactOpenUnit.IsUnit :=
  𝓕.exists_compactOpenUnit.choose_spec.1

private theorem compactOpenUnit_h :
    𝓕.compactOpenUnit.h ≫ (compactOpenSheaves X spaces.{u}).ι =
      (compactOpenSheaves X spaces.{u}).ι ▷ Δ[1] ≫ 𝓕.tracePrecompositionUnit.h :=
  𝓕.exists_compactOpenUnit.choose_spec.2

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
