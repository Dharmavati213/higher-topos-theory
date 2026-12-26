module

public import HigherToposTheory.Chapter7.WielandOuterSieveFiber
public import HigherToposTheory.Chapter6.CoveringSievePlusConstruction
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter5.CompactDiagramUndercategories
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter6.ConnectivityUniverseLift

/-! # Right Kan extension over the outer Wieland sieve arrows

For the finite-site comparison in
[HTT Warning 7.2.2.31, p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the input diagram on orbit probes pulls back to the total category of sieve
factorizations. Its outer extension is along the lifted opposite nerve of
the Grothendieck projection to the original sieve arrows.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.CoveringSievePlus (IsPointwiseRightExtensionFunctor)
open HigherToposTheory.PointwiseKanExtension (relativeCoLink coLinkProjection coLinkEvaluation)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

local notation "I" => orbitInclusion p

/-- The presheaf index of the actual outer Grothendieck projection. -/
abbrev orbitOuterIndexMap :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op ⟶ (SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (outerProjection I R)))

/-- The input on factorizations, evaluated on the original orbit probes. -/
abbrev orbitFactorizationDiagram
    (F : (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0}) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (totalProj I R))) ≫ F

/-- Restriction along the actual outer projection has a right adjoint given
by pointwise right Kan extension. -/
theorem exists_orbitOuterRightExtension :
    ∃ E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0},
      IsQuasicategoryLeftAdjoint ((pre (orbitOuterIndexMap R)).app spaces.{0}) E ∧
      IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E := by
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) :=
    fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) :=
    fun _ ↦ small_ulift _
  exact CoveringSievePlus.exists_rightExtension_spaces (orbitOuterIndexMap R)

private abbrev U₁ := SSet.uliftFunctor.{1,0}

/-- The vertex of the original outer index given by a sieve arrow. -/
abbrev orbitOuterVertex (s : R.arrows.category) :
    ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (nerveVertex s))

private def commaOpIso {A B : Type} [SmallCategory A] [SmallCategory B]
    (P : A ⥤ B) (s : B) :
    Cat.of (CostructuredArrow P s)ᵒᵖ ≅ Cat.of (StructuredArrow (op s) P.op) where
  hom := (costructuredArrowOpEquivalence P s).functor.toCatHom
  inv := (costructuredArrowOpEquivalence P s).inverse.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨z⟩
      obtain ⟨_, _, rfl⟩ := z.mk_surjective
      rfl
    · rintro ⟨a⟩ ⟨b⟩ f
      obtain ⟨_, _, rfl⟩ := a.mk_surjective
      obtain ⟨_, _, rfl⟩ := b.mk_surjective
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Quiver.Hom.unop_inj
      exact CostructuredArrow.hom_ext _ _ rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro z
      obtain ⟨_, _, rfl⟩ := z.mk_surjective
      rfl
    · intro a b f
      obtain ⟨_, _, rfl⟩ := a.mk_surjective
      obtain ⟨_, _, rfl⟩ := b.mk_surjective
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact StructuredArrow.hom_ext _ _ rfl

set_option backward.isDefEq.respectTransparency false in
private def outerSliceIso (s : R.arrows.category) :
    U₁.obj (simplicialUndercategory
      (SSet.const (nerveVertex (op s)) : (Δ[0] : SSet.{0}) ⟶ _)) ≅
      simplicialUndercategory (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _) := by
  let e := U₁.mapIso (nerveOpIso R.arrows.category)
  let a : (Δ[0] : SSet.{1}) ⟶ U₁.obj (nerve (R.arrows.category)ᵒᵖ) :=
    SSet.const (ULift.up (nerveVertex (op s)))
  let b : (Δ[0] : SSet.{1}) ⟶ U₁.obj (nerve R.arrows.category).op :=
    SSet.const (orbitOuterVertex R s)
  have hab : 𝟙 _ ≫ a ≫ e.hom = b := by
    dsimp only [a, b]
    rw [Category.id_comp, SSet.const_comp]
    apply congrArg (SSet.const (X := (Δ[0] : SSet.{1})))
    apply ULift.ext
    apply opObjEquiv.injective
    apply nerveEquiv.injective
    exact nerveOpIso_hom_app_obj R.arrows.category (nerveVertex (op s)) 0
  have hba : 𝟙 _ ≫ b ≫ e.inv = a := by
    rw [← hab, Category.id_comp, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine IndAmbient.liftUnderIso.{0,1} (nerveVertex (op s)) ≪≫
    ⟨simplicialUndercategoryChange a (𝟙 _) e.hom hab,
      simplicialUndercategoryChange b (𝟙 _) e.inv hba, ?_, ?_⟩
  · rw [simplicialUndercategoryChange_comp]
    simp only [Iso.hom_inv_id, Category.id_comp]
    exact simplicialUndercategoryChange_id_self a
  · rw [simplicialUndercategoryChange_comp]
    simp only [Iso.inv_hom_id, Category.id_comp]
    exact simplicialUndercategoryChange_id_self b

private theorem outerSliceIso_projection (s : R.arrows.category) :
    (outerSliceIso R s).hom ≫ simplicialUndercategoryProjection _ =
      U₁.map (simplicialUndercategoryProjection _) ≫ (U₁.mapIso (nerveOpIso _)).hom := by
  unfold outerSliceIso
  rw [Iso.trans_hom, Category.assoc, simplicialUndercategoryChange_projection,
    ← Category.assoc, IndAmbient.liftUnderIso_projection]

private theorem outerCommaPullback (s : R.arrows.category) :
    IsPullback
      (U₁.map (pullback.fst (nerveMap (outerProjection I R).op)
        (simplicialUndercategoryProjection (SSet.const (nerveVertex (op s))))) ≫
          (U₁.mapIso (nerveOpIso (Total I R))).hom)
      (U₁.map (pullback.snd (nerveMap (outerProjection I R).op)
        (simplicialUndercategoryProjection (SSet.const (nerveVertex (op s))))) ≫
          (outerSliceIso R s).hom)
      (orbitOuterIndexMap R)
      (simplicialUndercategoryProjection (SSet.const (orbitOuterVertex R s))) := by
  let : PreservesLimitsOfShape WalkingCospan U₁ := by
    unfold U₁ SSet.uliftFunctor
    infer_instance
  apply ((IsPullback.of_hasPullback (nerveMap (outerProjection I R).op)
    (simplicialUndercategoryProjection (SSet.const (nerveVertex (op s))))).map U₁).of_iso
    (Iso.refl _) (U₁.mapIso (nerveOpIso (Total I R))) (outerSliceIso R s)
    (U₁.mapIso (nerveOpIso R.arrows.category))
  · simp
  · simp
  · rw [orbitOuterIndexMap, Functor.mapIso_hom, Functor.mapIso_hom,
      ← Functor.map_comp, ← Functor.map_comp, nerveMap_op_comp_nerveOpIso_hom]
  · rw [outerSliceIso_projection]

/-- The native outgoing comma index at an outer arrow is the lifted opposite
nerve of the original ordinary costructured arrow category. -/
@[no_expose] def orbitOuterCommaIso (s : R.arrows.category) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (CostructuredArrow (outerProjection I R) s)).op ≅
      relativeCoLink (orbitOuterIndexMap R)
        (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _) :=
  let P := outerProjection I R
  U₁.mapIso ((nerveOpIso (CostructuredArrow P s)).symm ≪≫
    nerveFunctor.mapIso (commaOpIso P s) ≪≫ nerveStructuredArrowIso P.op (op s)) ≪≫
    (outerCommaPullback R s).isoPullback ≪≫ pullbackSymmetry _ _

set_option backward.isDefEq.respectTransparency false in
/-- The comma comparison preserves the projection to the original
factorization diagram. -/
@[reassoc] theorem orbitOuterCommaIso_projection (s : R.arrows.category) :
    (orbitOuterCommaIso R s).hom ≫ coLinkProjection (orbitOuterIndexMap R)
        (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _) =
      (SSet.uliftFunctor.{1,0}).map (opFunctor.map
        (nerveMap (CostructuredArrow.proj (outerProjection I R) s))) := by
  let P := outerProjection I R
  change (orbitOuterCommaIso R s).hom ≫ pullback.snd _ _ = _
  simp only [orbitOuterCommaIso, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd,
    IsPullback.isoPullback_hom_fst, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  congr 1
  simp only [Category.assoc, asIso_hom, nerveStructuredArrowToPullback_fst_assoc]
  change (nerveOpIso (CostructuredArrow P s)).inv ≫
      nerveMap (CostructuredArrow.toStructuredArrow P s) ≫
        nerveMap (StructuredArrow.proj (op s) P.op) ≫ (nerveOpIso (Total I R)).hom = _
  rw [← Category.assoc (nerveMap (CostructuredArrow.toStructuredArrow P s))]
  change (nerveOpIso (CostructuredArrow P s)).inv ≫
    nerveMap (CostructuredArrow.proj P s).op ≫ (nerveOpIso (Total I R)).hom = _
  rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A cone on the native comma shape is limiting if its restriction to the
probes with identity outer triangle is limiting. -/
theorem orbitOuterComma_limit_iff (s : R.arrows.category)
    (q : simplicialLeftCone (relativeCoLink (orbitOuterIndexMap R)
        (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _)) ⟶ spaces.{0}) :
    IsLimitDiagram q ↔ IsLimitDiagram (liftedConeMap (includeProbe I R s) ≫
      simplicialLeftConeFunctor.map (orbitOuterCommaIso R s).hom ≫ q) := by
  rw [← Category.assoc (liftedConeMap (includeProbe I R s))]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (opFunctor.map (orbitOuterCommaIso R s).hom)) q).trans
    (outerFiber_limit_iff I R s _)

end
end HigherToposTheory.WielandProfiniteSite
