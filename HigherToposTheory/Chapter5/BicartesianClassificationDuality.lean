module

public import HigherToposTheory.Chapter3.CatInfinityColimitTotalSpace
public import HigherToposTheory.Chapter3.UnmarkedCartesianEquivalence
public import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Bicartesian equivalence duality and coCartesian classification existence

This module collects general classification results for Cartesian, coCartesian, and bicartesian
fibrations used in the proof of
[HTT Corollary 5.5.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485) (April 9, 2017,
printed p. 467, PDF p. 485) and reusable for analogous dualities such as HTT Proposition 6.3.1.8:

1. **Bicartesian equivalence duality (`cartesianFibrationsEquivalent_iff_op`)**: for two maps
   `p : X ⟶ S` and `q : Y ⟶ S` that are both Cartesian and coCartesian fibrations, an equivalence
   of Cartesian fibrations over `S` exists if and only if an equivalence of coCartesian fibrations
   over `S` exists (`CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q)`). The proof
   extracts a coherent homotopy inverse over `S` via `MarkedSSet.unmarkedCartesianEquivalence_tfae`,
   passes to opposites using the self-duality `coherentIsoOpIso : coherentIso.op ≅ coherentIso`,
   and invokes `isCartesianEdge_comp_of_coherentInverse`.
2. **Same-universe coCartesian classifier existence (`exists_small_classifiesCocartesianFibration`)**:
   every functor `χ : S↑ ⟶ Cat_∞` on the universe lift of a simplicial set `S : SSet.{v}`
   classifies a coCartesian fibration `p : E ⟶ S` in the same universe `SSet.{v}`, obtained by
   applying `exists_small_classifiesCartesianFibration` to `oppositeClassifier χ` on `Sᵒᵖ` and
   taking opposites.
3. **Large-universe coCartesian classification (`ClassifiesLargeCocartesianFibration`)**: the
   coCartesian counterpart of `ClassifiesLargeCartesianFibration` for simplicial sets in
   `SSet.{v + 1}` (the same universe as `Cat_∞`), with existence, homotopy uniqueness, base change,
   essential-smallness characterization of fibers, and edge-pushforward comparison
   `ClassifiesLargeCocartesianFibration.areEquivalentFunctors`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

private instance : PreservesLimits opFunctor.{u} :=
  SSet.opEquivalence.{u}.toAdjunction.rightAdjoint_preservesLimits

/-! ### Section 1: Self-duality of `coherentIso` and bicartesian equivalence duality -/

private def coherentIsoOpHom : SSet.coherentIso.{u}.op ⟶ SSet.coherentIso.{u} :=
  (SSet.coherentIso.homEquivVertices _).symm fun v ↦
    (SSet.opObjEquiv (X := SSet.coherentIso.{u}) v).obj 0

private theorem coherentIsoOpHom_app_zero (v : SSet.coherentIso.{u}.op _⦋0⦌) :
    (coherentIsoOpHom.app (op ⦋0⦌) v).obj 0 =
      (SSet.opObjEquiv (X := SSet.coherentIso.{u}) v).obj 0 :=
  congrFun ((SSet.coherentIso.homEquivVertices SSet.coherentIso.{u}.op).apply_symm_apply
    (fun w : SSet.coherentIso.{u}.op _⦋0⦌ ↦
      (SSet.opObjEquiv (X := SSet.coherentIso.{u}) w).obj 0)) v

/-- Self-duality `coherentIso.op ≅ coherentIso` preserving the vertex labels `x₀` and `x₁`. -/
def coherentIsoOpIso : SSet.coherentIso.{u}.op ≅ SSet.coherentIso.{u} where
  hom := coherentIsoOpHom
  inv := SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u} ≫
    SSet.opFunctor.map coherentIsoOpHom
  inv_hom_id := by
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    rw [SSet.coherentIso.homEquivVertices_comp_apply]
    change (coherentIsoOpHom.app (op ⦋0⦌)
      ((SSet.opFunctor.map coherentIsoOpHom).app (op ⦋0⦌)
        ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v))).obj 0 =
      v.obj 0
    rw [coherentIsoOpHom_app_zero]
    change (coherentIsoOpHom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)).obj 0 = v.obj 0
    rw [coherentIsoOpHom_app_zero]
    rfl
  hom_inv_id := by
    apply SSet.opEquivalence.{u}.functor.map_injective
    apply (cancel_mono (SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u})).1
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    change (coherentIsoOpHom.app (op ⦋0⦌) (SSet.opObjEquiv
      ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌)
        (coherentIsoOpHom.app (op ⦋0⦌) (SSet.opObjEquiv v))))).obj 0 =
      (SSet.opObjEquiv v).obj 0
    rw [coherentIsoOpHom_app_zero]
    change (coherentIsoOpHom.app (op ⦋0⦌) (SSet.opObjEquiv v)).obj 0 = _
    rw [coherentIsoOpHom_app_zero]
    rfl

private theorem coherentIsoOpIso_inv_app_zero (v : SSet.coherentIso.{u} _⦋0⦌) :
    coherentIsoOpIso.{u}.inv.app (op ⦋0⦌) v = SSet.opObjEquiv.symm v := by
  have hhom : coherentIsoOpHom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v) = v := by
    apply ComposableArrows.ext₀
    exact coherentIsoOpHom_app_zero (SSet.opObjEquiv.symm v)
  change SSet.opObjEquiv.symm (coherentIsoOpHom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) =
    SSet.opObjEquiv.symm v
  exact congrArg SSet.opObjEquiv.symm hhom

private def oppositeCoherentCylinderIso (X : SSet.{u}) :
    X.op ⊗ SSet.coherentIso.{u} ≅ (X ⊗ SSet.coherentIso.{u}).op :=
  whiskerLeftIso X.op coherentIsoOpIso.{u}.symm ≪≫
    (prodComparisonIso opFunctor X SSet.coherentIso.{u}).symm

private theorem oppositeCoherentCylinderIso_hom_fst (X : SSet.{u}) :
    (oppositeCoherentCylinderIso X).hom ≫ opFunctor.map (fst X SSet.coherentIso.{u}) =
      fst X.op SSet.coherentIso.{u} := by
  have h : (prodComparisonIso opFunctor X SSet.coherentIso.{u}).inv ≫
      opFunctor.map (fst X SSet.coherentIso.{u}) = fst X.op SSet.coherentIso.{u}.op :=
    ((prodComparisonIso opFunctor X SSet.coherentIso.{u}).inv_comp_eq).2
      (CartesianMonoidalCategory.prodComparison_fst opFunctor X SSet.coherentIso.{u}).symm
  change X.op ◁ coherentIsoOpIso.{u}.inv ≫
    (prodComparisonIso opFunctor X SSet.coherentIso.{u}).inv ≫
      opFunctor.map (fst X SSet.coherentIso.{u}) = _
  rw [h, whiskerLeft_fst]

private theorem oppositeCoherentCylinderIso_hom_snd (X : SSet.{u}) :
    (oppositeCoherentCylinderIso X).hom ≫ opFunctor.map (snd X SSet.coherentIso.{u}) =
      snd X.op SSet.coherentIso.{u} ≫ coherentIsoOpIso.{u}.inv := by
  have h : (prodComparisonIso opFunctor X SSet.coherentIso.{u}).inv ≫
      opFunctor.map (snd X SSet.coherentIso.{u}) = snd X.op SSet.coherentIso.{u}.op :=
    ((prodComparisonIso opFunctor X SSet.coherentIso.{u}).inv_comp_eq).2
      (CartesianMonoidalCategory.prodComparison_snd opFunctor X SSet.coherentIso.{u}).symm
  change X.op ◁ coherentIsoOpIso.{u}.inv ≫
    (prodComparisonIso opFunctor X SSet.coherentIso.{u}).inv ≫
      opFunctor.map (snd X SSet.coherentIso.{u}) = _
  rw [h, whiskerLeft_snd]

private theorem oppositeCoherentCylinderIso_endpoint (X : SSet.{u})
    (v : SSet.coherentIso.{u} _⦋0⦌) :
    lift (𝟙 X.op) (SSet.const v) ≫ (oppositeCoherentCylinderIso X).hom =
      opFunctor.map (lift (𝟙 X) (SSet.const v)) := by
  apply BinaryFan.IsLimit.hom_ext
    (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor X SSet.coherentIso.{u})
  · change (lift (𝟙 X.op) (SSet.const v) ≫ (oppositeCoherentCylinderIso X).hom) ≫
        opFunctor.map (fst X SSet.coherentIso.{u}) =
      opFunctor.map (lift (𝟙 X) (SSet.const v)) ≫ opFunctor.map (fst X SSet.coherentIso.{u})
    rw [Category.assoc, oppositeCoherentCylinderIso_hom_fst, lift_fst,
      ← Functor.map_comp, lift_fst]
    exact (opFunctor.map_id X).symm
  · change (lift (𝟙 X.op) (SSet.const v) ≫ (oppositeCoherentCylinderIso X).hom) ≫
        opFunctor.map (snd X SSet.coherentIso.{u}) =
      opFunctor.map (lift (𝟙 X) (SSet.const v)) ≫ opFunctor.map (snd X SSet.coherentIso.{u})
    rw [Category.assoc, oppositeCoherentCylinderIso_hom_snd, lift_snd_assoc, ← Functor.map_comp,
      lift_snd, SSet.const_comp, coherentIsoOpIso_inv_app_zero]
    ext d x
    rfl

/-- An equivalence of Cartesian fibrations between two bicartesian fibrations automatically
induces an equivalence of the opposite Cartesian fibrations (i.e. preserves coCartesian edges). -/
theorem CartesianFibrationsEquivalent.op_of_isCocartesian {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hpc : IsCocartesianFibration p) (hqc : IsCocartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) :
    CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) := by
  obtain ⟨f, hf, hfe, hfc⟩ := h
  have h1 : ∃ m : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
      MarkedSSetOver.mk (MarkedSSet.natural q hq) q,
      m.left.hom = f ∧ MarkedSSet.IsCartesianEquivalence m := by
    let m : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
        MarkedSSetOver.mk (MarkedSSet.natural q hq) q :=
      (MarkedSSet.naturalOverHomEquiv hp hq).symm ⟨Over.homMk f hf, hfe⟩
    have hm : MarkedSSet.IsCartesianEquivalence m :=
      ((cartesianFibrationEquivalence_tfae hp hq f hf hfe).out 1 3).1 hfc
    exact ⟨m, rfl, hm⟩
  obtain ⟨r, hL, hR⟩ := ((MarkedSSet.unmarkedCartesianEquivalence_tfae hp hq f hf).out 1 3).1 h1
  let fOver : Over.mk p ⟶ Over.mk q := Over.homMk f hf
  rw [show (𝟙 ((MarkedSSet.flatOver S).obj (Over.mk p))) =
      (MarkedSSet.flatOver S).map (𝟙 (Over.mk p)) from
    ((MarkedSSet.flatOver S).map_id _).symm] at hL
  rw [show (𝟙 ((MarkedSSet.flatOver S).obj (Over.mk q))) =
      (MarkedSSet.flatOver S).map (𝟙 (Over.mk q)) from
    ((MarkedSSet.flatOver S).map_id _).symm] at hR
  obtain ⟨HX, hHX, hX₀, hX₁⟩ :=
    (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder (fOver ≫ r) (𝟙 _)).1 hL
  obtain ⟨HY, hHY, hY₀, hY₁⟩ :=
    (MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder (r ≫ fOver) (𝟙 _)).1 hR
  change HX ≫ p = fst X _ ≫ p at hHX
  change HY ≫ q = fst Y _ ≫ q at hHY
  change lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ HX = f ≫ r.left at hX₀
  change lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ HX = 𝟙 X at hX₁
  change lift (𝟙 Y) (SSet.const coherentIso.x₀) ≫ HY = r.left ≫ f at hY₀
  change lift (𝟙 Y) (SSet.const coherentIso.x₁) ≫ HY = 𝟙 Y at hY₁
  have hrw : r.left ≫ p = q := r.w
  let HXop : X.op ⊗ SSet.coherentIso.{u} ⟶ X.op :=
    (oppositeCoherentCylinderIso X).hom ≫ opFunctor.map HX
  let HYop : Y.op ⊗ SSet.coherentIso.{u} ⟶ Y.op :=
    (oppositeCoherentCylinderIso Y).hom ≫ opFunctor.map HY
  have hHXop : HXop ≫ opFunctor.map p = fst X.op SSet.coherentIso.{u} ≫ opFunctor.map p := by
    dsimp only [HXop]
    rw [Category.assoc, ← opFunctor.map_comp, hHX, opFunctor.map_comp,
      ← Category.assoc, oppositeCoherentCylinderIso_hom_fst]
  have hHYop : HYop ≫ opFunctor.map q = fst Y.op SSet.coherentIso.{u} ≫ opFunctor.map q := by
    dsimp only [HYop]
    rw [Category.assoc, ← opFunctor.map_comp, hHY, opFunctor.map_comp,
      ← Category.assoc, oppositeCoherentCylinderIso_hom_fst]
  have hX₀op : lift (𝟙 X.op) (SSet.const coherentIso.x₀) ≫ HXop =
      opFunctor.map f ≫ opFunctor.map r.left := by
    dsimp only [HXop]
    rw [← Category.assoc, oppositeCoherentCylinderIso_endpoint, ← opFunctor.map_comp, hX₀]
    exact opFunctor.map_comp f r.left
  have hX₁op : lift (𝟙 X.op) (SSet.const coherentIso.x₁) ≫ HXop = 𝟙 X.op := by
    dsimp only [HXop]
    rw [← Category.assoc, oppositeCoherentCylinderIso_endpoint, ← opFunctor.map_comp, hX₁,
      opFunctor.map_id]
  have hY₀op : lift (𝟙 Y.op) (SSet.const coherentIso.x₀) ≫ HYop =
      opFunctor.map r.left ≫ opFunctor.map f := by
    dsimp only [HYop]
    rw [← Category.assoc, oppositeCoherentCylinderIso_endpoint, ← opFunctor.map_comp, hY₀]
    exact opFunctor.map_comp r.left f
  have hY₁op : lift (𝟙 Y.op) (SSet.const coherentIso.x₁) ≫ HYop = 𝟙 Y.op := by
    dsimp only [HYop]
    rw [← Category.assoc, oppositeCoherentCylinderIso_endpoint, ← opFunctor.map_comp, hY₁,
      opFunctor.map_id]
  refine ⟨opFunctor.map f, by rw [← opFunctor.map_comp, hf], fun e he ↦ ?_,
    .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff f).2 hfc.categoricalEquivalences)⟩
  exact isCartesianEdge_comp_of_coherentInverse hpc hqc
    (by rw [← opFunctor.map_comp, hf]) (by rw [← opFunctor.map_comp, hrw])
    HXop HYop hHXop hHYop hX₀op hX₁op hY₀op hY₁op he

private theorem isCocartesianFibration_op_of_isCartesian {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : IsCocartesianFibration (opFunctor.map p) := by
  change IsCartesianFibration (opFunctor.map (opFunctor.map p))
  have pb : IsPullback (opFunctorCompOpFunctorIso.hom.app X) (opFunctor.map (opFunctor.map p))
      p (opFunctorCompOpFunctorIso.hom.app S) :=
    IsPullback.of_horiz_isIso ⟨opFunctorCompOpFunctorIso.hom.naturality p⟩
  exact isCartesianFibration_of_isPullback pb hp

private theorem opFunctor_map_op_comp_hom {X Y : SSet.{u}} (f : X ⟶ Y) :
    opFunctorCompOpFunctorIso.inv.app X ≫ opFunctor.map (opFunctor.map f) ≫
      opFunctorCompOpFunctorIso.hom.app Y = f := by
  ext d x; rfl

private theorem opFunctor_map_op_hom {X Y : SSet.{u}} (f : X ⟶ Y) :
    opFunctor.map (opFunctor.map f) ≫ opFunctorCompOpFunctorIso.hom.app Y =
      opFunctorCompOpFunctorIso.hom.app X ≫ f := by
  ext d x; rfl

/-- **Bicartesian equivalence duality.** Two bicartesian fibrations over `S` are equivalent as
Cartesian fibrations if and only if they are equivalent as coCartesian fibrations. -/
theorem cartesianFibrationsEquivalent_iff_op {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hpc : IsCocartesianFibration p) (hqc : IsCocartesianFibration q) :
    CartesianFibrationsEquivalent p q ↔
      CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) := by
  refine ⟨fun h ↦ h.op_of_isCocartesian hp hq hpc hqc, fun h ↦ ?_⟩
  have hpp : IsCartesianFibration (opFunctor.map (opFunctor.map p)) :=
    isCocartesianFibration_op_of_isCartesian hp
  have h2 := h.op_of_isCocartesian hpc hqc hpp (isCocartesianFibration_op_of_isCartesian hq)
  let eX := opFunctorCompOpFunctorIso.app X
  let eY := opFunctorCompOpFunctorIso.app Y
  let eS := opFunctorCompOpFunctorIso.app S
  have hpIso : CartesianFibrationsEquivalent p
      (opFunctor.map (opFunctor.map p) ≫ eS.hom) :=
    CartesianFibrationsEquivalent.of_iso eX.symm (opFunctor_map_op_comp_hom p)
  have hqIso : CartesianFibrationsEquivalent (opFunctor.map (opFunctor.map q) ≫ eS.hom) q :=
    CartesianFibrationsEquivalent.of_iso eY (opFunctor_map_op_hom q).symm
  obtain ⟨g, hg, hge, hgc⟩ := h2
  have hg' : CartesianFibrationsEquivalent (opFunctor.map (opFunctor.map p) ≫ eS.hom)
      (opFunctor.map (opFunctor.map q) ≫ eS.hom) := by
    refine ⟨g, by rw [← Category.assoc, hg], fun e he ↦ ?_, hgc⟩
    have hpbP : IsPullback (𝟙 _) (opFunctor.map (opFunctor.map p))
        (opFunctor.map (opFunctor.map p) ≫ eS.hom) eS.hom :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
    have hpbQ : IsPullback (𝟙 _) (opFunctor.map (opFunctor.map q) ≫ eS.hom)
        (opFunctor.map (opFunctor.map q)) eS.inv :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, eS.hom_inv_id]; exact (Category.comp_id _).symm⟩
    have he1 : IsCartesianEdge (opFunctor.map (opFunctor.map p)) e :=
      isCartesianEdge_of_isPullback hpbP e (by simpa only [Category.comp_id] using he)
    exact isCartesianEdge_of_isPullback hpbQ (e ≫ g) (by simpa only [Category.comp_id] using hge e he1)
  exact hpIso.trans (hg'.trans hqIso)

/-! ### Section 2: Same-universe coCartesian classifier existence and equivalence invariance -/

/-- Equivalence invariance of `ClassifiesCartesianFibration` in the total space. -/
private theorem classifiesCartesianFibration_of_equiv {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S} {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hp : IsCartesianFibration p) (hχ : ClassifiesCartesianFibration q χ)
    (heq : CartesianFibrationsEquivalent p q) :
    ClassifiesCartesianFibration p χ := by
  let L := SSet.uliftFunctor.{v + 1, v}
  obtain ⟨f, hf, hfe, hfc⟩ := heq
  have hL : CartesianFibrationsEquivalent (L.map p) (L.map q) := by
    refine ⟨L.map f, by rw [← L.map_comp, hf], fun e he ↦ ?_,
      .of_categoricalEquivalences _ (categoricalEquivalences_uliftFunctor_map hfc.categoricalEquivalences)⟩
    obtain ⟨e₀, rfl⟩ : ∃ e₀ : (Δ[1] : SSet.{v}) ⟶ X,
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e₀ = e := by
      obtain ⟨e₀, he₀⟩ := fullyFaithfulSSetULift.map_surjective ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e)
      exact ⟨e₀, by rw [he₀, Iso.inv_hom_id_assoc]⟩
    rw [Category.assoc, ← L.map_comp]
    exact isCartesianEdge_uliftFunctor_map (hfe e₀ (isCartesianEdge_of_uliftFunctor_map he))
  exact ⟨hp, hL.trans hχ.classifiesLarge.2⟩

/-- Two Cartesian fibrations in `SSet.{v}` classified by the same functor are equivalent. -/
theorem ClassifiesCartesianFibration.cartesianFibrationsEquivalent {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hp : ClassifiesCartesianFibration p χ) (hq : ClassifiesCartesianFibration q χ) :
    CartesianFibrationsEquivalent p q := by
  have hqL : IsCartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map q) :=
    isCartesianFibration_uliftFunctor_map hq.1
  have hPb : IsCartesianFibration (pullback.snd ambientUniversalProjection.{v}.hom χ) :=
    isCartesianFibration_ambientPullback χ
  exact CartesianFibrationsEquivalent.of_uliftFunctor_map
    (hp.classifiesLarge.2.trans (hq.classifiesLarge.2.symm hqL hPb))

/-- Equivalence invariance of `ClassifiesCocartesianFibration` in the total space. -/
theorem ClassifiesCocartesianFibration.of_cartesianFibrationsEquivalent_op {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S} {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hp : IsCocartesianFibration p) (hχ : ClassifiesCocartesianFibration q χ)
    (heq : CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q)) :
    ClassifiesCocartesianFibration p χ :=
  ⟨hp, classifiesCartesianFibration_of_equiv hp hχ.2 heq⟩

/-- Two coCartesian fibrations in `SSet.{v}` classified by the same functor have equivalent
opposite Cartesian fibrations. -/
theorem ClassifiesCocartesianFibration.cartesianFibrationsEquivalent_op {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S} {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hp : ClassifiesCocartesianFibration p χ) (hq : ClassifiesCocartesianFibration q χ) :
    CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) :=
  hp.2.cartesianFibrationsEquivalent hq.2

/-- **Existence of small classified coCartesian fibrations.** Every functor
`χ : S↑ ⟶ Cat_∞` on the universe lift of `S : SSet.{v}` classifies a coCartesian fibration
`p : E ⟶ S` in the same universe `SSet.{v}`. -/
theorem exists_small_classifiesCocartesianFibration {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
    ∃ (E : SSet.{v}) (p : E ⟶ S), ClassifiesCocartesianFibration p χ := by
  obtain ⟨Y, q, hq⟩ := exists_small_classifiesCartesianFibration (S := S.op) (oppositeClassifier χ)
  let p : Y.op ⟶ S := opFunctor.map q ≫ opFunctorCompOpFunctorIso.hom.app S
  have hcomm : opFunctorCompOpFunctorIso.hom.app Y ≫ q = opFunctor.map p := by
    ext d x; rfl
  have hpOp : IsCartesianFibration (opFunctor.map p) := by
    have hpb' : IsPullback (opFunctorCompOpFunctorIso.hom.app Y) (opFunctor.map p) q (𝟙 S.op) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hcomm]⟩
    exact isCartesianFibration_of_isPullback hpb' hq.1
  have heq : CartesianFibrationsEquivalent (opFunctor.map p) q :=
    CartesianFibrationsEquivalent.of_iso (opFunctorCompOpFunctorIso.app Y) hcomm
  exact ⟨Y.op, p, hpOp, classifiesCartesianFibration_of_equiv hpOp hq heq⟩

/-! ### Section 3: Large-universe (`SSet.{v + 1}`) coCartesian classification -/

/-- The functor `Sᵒᵖ ⟶ Cat_∞ᵒᵖ` obtained from `χ : S ⟶ Cat_∞` (for `S : SSet.{v + 1}`) by
composing with `C ↦ Cᵒᵖ` and passing to opposites. -/
@[expose] def largeOppositeClassifier {S : SSet.{v + 1}} (χ : S ⟶ catInfinity.{v}) :
    S.op ⟶ ambientOppositeCatInfinity.{v} :=
  opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom

/-- A functor `χ : S ⟶ Cat_∞` (for `S : SSet.{v + 1}`) classifies a coCartesian fibration
`p : X ⟶ S` between simplicial sets in `SSet.{v + 1}`. -/
@[expose] def ClassifiesLargeCocartesianFibration {X S : SSet.{v + 1}} (p : X ⟶ S)
    (χ : S ⟶ catInfinity.{v}) : Prop :=
  IsCocartesianFibration p ∧
    ClassifiesLargeCartesianFibration (opFunctor.map p) (largeOppositeClassifier χ)

namespace ClassifiesLargeCartesianFibration

variable {X Y S : SSet.{v + 1}} {p : X ⟶ S} {q : Y ⟶ S}
  {χ : S ⟶ ambientOppositeCatInfinity.{v}}

/-- Equivalence invariance of `ClassifiesLargeCartesianFibration`. -/
theorem of_cartesianFibrationsEquivalent (hp : IsCartesianFibration p)
    (hq : ClassifiesLargeCartesianFibration q χ) (heq : CartesianFibrationsEquivalent p q) :
    ClassifiesLargeCartesianFibration p χ :=
  ⟨hp, heq.trans hq.2⟩

/-- Two large Cartesian fibrations classified by the same functor are equivalent. -/
theorem cartesianFibrationsEquivalent (hp : ClassifiesLargeCartesianFibration p χ)
    (hq : ClassifiesLargeCartesianFibration q χ) :
    CartesianFibrationsEquivalent p q :=
  hp.2.trans (hq.2.symm hq.1 (isCartesianFibration_ambientPullback χ))

/-- Base change of `ClassifiesLargeCartesianFibration`. -/
theorem of_isPullback {X' S' : SSet.{v + 1}} {p' : X' ⟶ S'} {r : X' ⟶ X} {f : S' ⟶ S}
    (hχ : ClassifiesLargeCartesianFibration p χ) (pb : IsPullback r p' p f) :
    ClassifiesLargeCartesianFibration p' (f ≫ χ) := by
  let qAmb := ambientUniversalProjection.{v}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection
  have hqχ : IsCartesianFibration (pullback.snd qAmb χ) :=
    isCartesianFibration_ambientPullback χ
  refine ⟨isCartesianFibration_of_isPullback pb hχ.1, ?_⟩
  exact ((CartesianFibrationsEquivalent.of_iso pb.isoPullback pb.isoPullback_hom_snd).trans
    (hχ.2.pullback_snd hχ.1 hqχ f)).trans
      (.of_iso (pullbackLeftPullbackSndIso qAmb χ f)
        (pullbackLeftPullbackSndIso_hom_snd qAmb χ f))

end ClassifiesLargeCartesianFibration

/-- Every functor `χ : S ⟶ Cat_∞ᵒᵖ` classifies the pullback of the universal Cartesian fibration. -/
theorem exists_large_classifiesCartesianFibration {S : SSet.{v + 1}}
    (χ : S ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ (X : SSet.{v + 1}) (p : X ⟶ S), ClassifiesLargeCartesianFibration p χ :=
  ⟨pullback ambientUniversalProjection.{v}.hom χ,
    pullback.snd ambientUniversalProjection.{v}.hom χ,
    isCartesianFibration_ambientPullback χ, .refl _⟩

private theorem areHomotopic_of_op_large {T C : SSet.{u}} [C.Quasicategory] {f g : T ⟶ C}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map g)) : AreHomotopic f g := by
  have : C.op.Quasicategory := quasicategory_op
  have h' := (h.op.comp_left (opFunctorCompOpFunctorIso.inv.app T)).comp_right
    (opFunctorCompOpFunctorIso.hom.app C)
  have key (f : T ⟶ C) : (opFunctorCompOpFunctorIso.inv.app T ≫
      opFunctor.map (opFunctor.map f)) ≫ opFunctorCompOpFunctorIso.hom.app C = f := rfl
  rwa [key, key] at h'

private theorem areHomotopic_largeOppositeClassifier_iff {S : SSet.{v + 1}}
    {χ₀ χ₁ : S ⟶ catInfinity.{v}} :
    AreHomotopic (largeOppositeClassifier χ₀) (largeOppositeClassifier χ₁) ↔
      AreHomotopic χ₀ χ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_right catInfinityOpposite).op.comp_right _⟩
  obtain ⟨s, hs, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityOpposite_equivalence.{v}
  replace hs := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs
  have h₁ : AreHomotopic (opFunctor.map (χ₀ ≫ catInfinityOpposite))
      (opFunctor.map (χ₁ ≫ catInfinityOpposite)) := by
    have h' := h.comp_right catInfinity.oppositeIso.inv
    simp only [largeOppositeClassifier, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    exact h'
  have h₂ := areHomotopic_of_op_large h₁
  have key (χ : S ⟶ catInfinity.{v}) : AreHomotopic ((χ ≫ catInfinityOpposite) ≫ s) χ := by
    simpa only [Category.assoc, Category.comp_id] using hs.comp_left χ
  exact (key χ₀).symm.trans ((h₂.comp_right s).trans (key χ₁))

namespace ClassifiesLargeCocartesianFibration

variable {X Y S : SSet.{v + 1}} {p : X ⟶ S} {q : Y ⟶ S}
  {χ χ₀ χ₁ : S ⟶ catInfinity.{v}}

/-- The functor classifying a large coCartesian fibration is unique up to homotopy. -/
theorem areHomotopic (h₀ : ClassifiesLargeCocartesianFibration p χ₀)
    (h₁ : ClassifiesLargeCocartesianFibration p χ₁) : AreHomotopic χ₀ χ₁ :=
  areHomotopic_largeOppositeClassifier_iff.1 (h₀.2.areHomotopic h₁.2)

/-- A functor homotopic to a classifying functor classifies the same large coCartesian fibration. -/
theorem of_areHomotopic (h₀ : ClassifiesLargeCocartesianFibration p χ₀) (h : AreHomotopic χ₀ χ₁) :
    ClassifiesLargeCocartesianFibration p χ₁ :=
  ⟨h₀.1, h₀.2.of_areHomotopic (areHomotopic_largeOppositeClassifier_iff.2 h)⟩

/-- Equivalence invariance of `ClassifiesLargeCocartesianFibration`. -/
theorem of_cartesianFibrationsEquivalent_op (hp : IsCocartesianFibration p)
    (hq : ClassifiesLargeCocartesianFibration q χ)
    (heq : CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q)) :
    ClassifiesLargeCocartesianFibration p χ :=
  ⟨hp, hq.2.of_cartesianFibrationsEquivalent hp heq⟩

/-- Two large coCartesian fibrations classified by the same functor have equivalent opposites. -/
theorem cartesianFibrationsEquivalent_op (hp : ClassifiesLargeCocartesianFibration p χ)
    (hq : ClassifiesLargeCocartesianFibration q χ) :
    CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) :=
  hp.2.cartesianFibrationsEquivalent hq.2

/-- Base change of `ClassifiesLargeCocartesianFibration`. -/
theorem of_isPullback {X' S' : SSet.{v + 1}} {p' : X' ⟶ S'} {r : X' ⟶ X} {f : S' ⟶ S}
    (hχ : ClassifiesLargeCocartesianFibration p χ) (pb : IsPullback r p' p f) :
    ClassifiesLargeCocartesianFibration p' (f ≫ χ) := by
  have h := hχ.2.of_isPullback (pb.map opFunctor)
  have heq : opFunctor.map f ≫ largeOppositeClassifier χ = largeOppositeClassifier (f ≫ χ) := by
    rw [largeOppositeClassifier, largeOppositeClassifier, ← Category.assoc, ← opFunctor.map_comp,
      Category.assoc]
  exact ⟨h.1, heq ▸ h⟩

/-- Every fiber of a classified large coCartesian fibration is equivalent to the lifted value of
its classifier, hence is essentially `v`-small. -/
theorem exists_fiber_equivalence (hχ : ClassifiesLargeCocartesianFibration p χ)
    (s : (Δ[0] : SSet.{v + 1}) ⟶ S) :
    ∃ (C : SmallQuasicategory.{v}) (f : (SSet.uliftFunctor.{v + 1, v}).obj C.1 ⟶ pullback p s),
      SimplicialMap.IsCategoricalEquivalence f := by
  let s' : (Δ[0] : SSet.{v + 1}) ⟶ S.op := (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s
  obtain ⟨f, hf⟩ := hχ.2.exists_fiber_equivalence s'
  let C := ambientOppositeVertex (s' ≫ largeOppositeClassifier χ)
  let pb : IsPullback (opFunctor.map (pullback.fst p s))
      (opFunctor.map (pullback.snd p s) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (opFunctor.map p) s' :=
    ((IsPullback.of_hasPullback p s).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [s'])
  let eFib : (pullback p s).op ≅ pullback (opFunctor.map p) s' := pb.isoPullback
  let : C.1.Quasicategory := C.2
  refine ⟨⟨C.1.op, quasicategory_op⟩,
    opFunctor.map (f ≫ eFib.inv) ≫ opFunctorCompOpFunctorIso.hom.app (pullback p s), ?_⟩
  refine .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _ ?_
    (categoricalEquivalences.of_isIso _))
  exact (categoricalEquivalences_op_iff _).2 (categoricalEquivalences.comp_mem _ _
    hf.categoricalEquivalences (categoricalEquivalences.of_isIso _))

end ClassifiesLargeCocartesianFibration

/-- Every functor `χ : S ⟶ Cat_∞` (for `S : SSet.{v + 1}`) classifies a coCartesian fibration
`p : X ⟶ S` in `SSet.{v + 1}`. -/
theorem exists_large_classifiesCocartesianFibration {S : SSet.{v + 1}}
    (χ : S ⟶ catInfinity.{v}) :
    ∃ (X : SSet.{v + 1}) (p : X ⟶ S), ClassifiesLargeCocartesianFibration p χ := by
  let Y := pullback ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)
  let q : Y ⟶ S.op := pullback.snd ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)
  have hq : ClassifiesLargeCartesianFibration q (largeOppositeClassifier χ) :=
    ⟨isCartesianFibration_ambientPullback _, .refl _⟩
  let p : Y.op ⟶ S := opFunctor.map q ≫ opFunctorCompOpFunctorIso.hom.app S
  have hcomm : opFunctorCompOpFunctorIso.hom.app Y ≫ q = opFunctor.map p := by
    ext d x; rfl
  have hpOp : IsCartesianFibration (opFunctor.map p) := by
    have hpb' : IsPullback (opFunctorCompOpFunctorIso.hom.app Y) (opFunctor.map p) q (𝟙 S.op) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hcomm]⟩
    exact isCartesianFibration_of_isPullback hpb' hq.1
  have heq : CartesianFibrationsEquivalent (opFunctor.map p) q :=
    CartesianFibrationsEquivalent.of_iso (opFunctorCompOpFunctorIso.app Y) hcomm
  exact ⟨Y.op, p, hpOp, hq.of_cartesianFibrationsEquivalent hpOp heq⟩

/-- A large coCartesian fibration `p : X ⟶ S` (in `SSet.{v + 1}`) is classified by a functor
`χ : S ⟶ Cat_∞` if and only if its fibers are essentially `v`-small. -/
theorem exists_classifiesLargeCocartesianFibration_iff {X S : SSet.{v + 1}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) :
    (∃ χ : S ⟶ catInfinity.{v}, ClassifiesLargeCocartesianFibration p χ) ↔
      ∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, IsEssentiallySmallQuasicategory.{v} (pullback p s) := by
  constructor
  · rintro ⟨χ, hχ⟩ s
    obtain ⟨C, f, hf⟩ := hχ.exists_fiber_equivalence s
    exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2 ⟨C, f, hf⟩
  · intro h
    have hop : ∀ s' : (Δ[0] : SSet.{v + 1}) ⟶ S.op,
        IsEssentiallySmallQuasicategory.{v} (pullback (opFunctor.map p) s') := by
      intro s'
      let s : (Δ[0] : SSet.{v + 1}) ⟶ S :=
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s' ≫ opFunctorCompOpFunctorIso.hom.app S
      have hs : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s = s' := by
        dsimp only [s]
        have h1 : (stdSimplex.opIso.{v + 1} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋0⦌).inv =
            opFunctorCompOpFunctorIso.inv.app Δ[0] := by
          ext ⟨⟨n⟩⟩ x
          apply stdSimplex.ext
          intro i
          exact Fin.ext (by have := (x i).isLt; omega)
        have h2 : opFunctorCompOpFunctorIso.inv.app Δ[0] ≫
            opFunctor.map (opFunctor.map s') ≫ opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) =
            s' := by
          ext d x; rfl
        rw [opFunctor.map_comp, opFunctor.map_comp, ← Category.assoc, h1, h2]
      obtain ⟨C, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift _).1 (h s)
      let pb : IsPullback (opFunctor.map (pullback.fst p s))
          (opFunctor.map (pullback.snd p s) ≫ (stdSimplex.opIso ⦋0⦌).hom)
          (opFunctor.map p) s' :=
        ((IsPullback.of_hasPullback p s).map opFunctor).of_iso
          (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
          (by simp) (by simp) (by simp)
          (by rw [Iso.refl_hom, Category.comp_id, ← hs, Iso.hom_inv_id_assoc])
      let : C.1.Quasicategory := C.2
      refine (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
        ⟨⟨C.1.op, quasicategory_op⟩, opFunctor.map f ≫ pb.isoPullback.hom, ?_⟩
      exact .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
        ((categoricalEquivalences_op_iff f).2 hf.categoricalEquivalences)
        (categoricalEquivalences.of_isIso _))
    obtain ⟨χ', hχ'⟩ := (exists_classifiesLargeCartesianFibration_iff hp).2 hop
    obtain ⟨ψ, hψ⟩ := opEquivalence.functor.map_surjective (χ' ≫ catInfinity.oppositeIso.inv)
    obtain ⟨s, -, hs⟩ := (categoricalEquivalences_iff_exists_inverse _).1
      catInfinityOpposite_equivalence.{v}
    replace hs := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs).comp_left ψ
    rw [Category.comp_id, ← Category.assoc] at hs
    have hψ' : opFunctor.map ψ ≫ catInfinity.oppositeIso.hom = χ' := by
      have h : opFunctor.map ψ = χ' ≫ catInfinity.oppositeIso.inv := hψ
      rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hHom : AreHomotopic χ' (largeOppositeClassifier (ψ ≫ s)) := by
      have h1 := hs.op.symm.comp_right catInfinity.oppositeIso.hom
      rwa [hψ'] at h1
    exact ⟨ψ ≫ s, hp, hχ'.of_areHomotopic hHom⟩

/-- A functor classifies a small coCartesian fibration iff it classifies its universe lift. -/
theorem classifiesCocartesianFibration_iff_large {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
    ClassifiesCocartesianFibration p χ ↔
      ClassifiesLargeCocartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map p) χ :=
  ⟨fun h ↦ ⟨isCartesianFibration_uliftFunctor_map hp, h.2.classifiesLarge⟩,
   fun h ↦ ⟨hp, (classifiesCartesianFibration_iff hp).2 h.2⟩⟩

/-! ### Section 4: Edge pullback and pushforward comparison for large classifiers -/

private theorem intervalFace_naturality' {K K' : SSet.{u}} (k : K ⟶ K') (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ k ▷ (Δ[1] : SSet.{u}) =
      k ≫ IntervalCorrespondence.intervalFace K' i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem intervalEdge_naturality' {K K' : SSet.{u}} (k : K ⟶ K') (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ k ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (k.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

private theorem exists_isAssociatedRight_of_iso' {C D C' D' : SSet.{u}}
    (M : IntervalCorrespondence C D) (M' : IntervalCorrespondence C' D')
    [IsIso M.source] [IsIso M.target] [IsIso M'.source] [IsIso M'.target]
    (φ : M.total ≅ M'.total) (hφ : φ.hom ≫ M'.projection = M.projection) {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    ∃ (c : C ≅ C') (d : D ≅ D'), M'.IsAssociatedRight (d.inv ≫ g ≫ c.hom) := by
  have hφ' : φ.inv ≫ M.projection = M'.projection := by rw [Iso.inv_comp_eq, hφ]
  let fib (i : Fin 2) : correspondenceFiber M.projection i ≅ correspondenceFiber M'.projection i :=
    asIso (pullback.map _ _ _ _ φ.hom (𝟙 _) (𝟙 _) (by simp [hφ]) (by simp))
  have hfib (i : Fin 2) : (fib i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.hom :=
    pullback.lift_fst _ _ _
  let c : C ≅ C' := asIso M.source ≪≫ fib 0 ≪≫ (asIso M'.source).symm
  let d : D ≅ D' := asIso M.target ≪≫ fib 1 ≪≫ (asIso M'.target).symm
  have hc : c.hom ≫ M'.sourceInclusion = M.sourceInclusion ≫ φ.hom := by
    simp [c, hfib]
  have hd : d.hom ≫ M'.targetInclusion = M.targetInclusion ≫ φ.hom := by
    simp [d, hfib]
  obtain ⟨G, hG⟩ := hg
  refine ⟨c, d, ⟨⟨d.inv ▷ _ ≫ G.hom ≫ φ.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩⟩
  · rw [Category.assoc, Category.assoc, hφ, G.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_naturality', Category.assoc, ← Category.assoc _ G.hom,
      G.atSource]
    simp only [Category.assoc, hc]
  · rw [← Category.assoc, intervalFace_naturality', Category.assoc, ← Category.assoc _ G.hom,
      G.atTarget, ← hd, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, intervalEdge_naturality', ← Category.assoc]
    have pb : IsPullback φ.inv M'.projection M.projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ']⟩
    apply isCartesianEdge_of_isPullback pb
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hG _

private abbrev oppositeEdge' {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) : Δ[1] ⟶ S.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e

private theorem exists_isAssociatedRight_op' {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) {g : pullback p (edgeEndpointPoint e 0) ⟶
      pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
    ∃ g' : pullback (opFunctor.map p) (edgeEndpointPoint (oppositeEdge' e) 1) ⟶
        pullback (opFunctor.map p) (edgeEndpointPoint (oppositeEdge' e) 0),
      (IntervalCorrespondence.ofEdge (opFunctor.map p) (oppositeEdge' e)).IsAssociatedRight g' ∧
        AreEquivalentFunctors g' (opFunctor.map g) := by
  let M := IntervalCorrespondence.ofEdge p e
  let M' := IntervalCorrespondence.ofEdge (opFunctor.map p) (oppositeEdge' e)
  let pb : IsPullback (opFunctor.map (pullback.fst p e))
      (opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (opFunctor.map p) (oppositeEdge' e) :=
    ((IsPullback.of_hasPullback p e).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [oppositeEdge'])
  have : IsIso M.source := (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).isIso_inv
  have : IsIso M.target := (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).isIso_inv
  have : IsIso M'.source := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 0).isIso_inv
  have : IsIso M'.target := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 1).isIso_inv
  have : IsIso M.opposite.source := IsIso.comp_isIso' (Functor.map_isIso opFunctor M.target)
    (IntervalCorrespondence.oppositeFiberIso M.projection 1).isIso_hom
  have : IsIso M.opposite.target := IsIso.comp_isIso' (Functor.map_isIso opFunctor M.source)
    (IntervalCorrespondence.oppositeFiberIso M.projection 0).isIso_hom
  obtain ⟨c, d, h⟩ := exists_isAssociatedRight_of_iso' M.opposite M' pb.isoPullback
    pb.isoPullback_hom_snd ((M.isAssociatedRight_opposite_iff g).2 hg)
  exact ⟨_, h, .of_iso d.symm c.symm (by simp)⟩

private theorem uliftTensor_app' {X Y : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v + 1, v}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{v + 1, v}).obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} X Y) d) ⟨a, b⟩)

private def walkingIsoLift' : WalkingIso.{v} ⥤ WalkingIso.{v + 1} where
  obj w := Codiscrete.mk (ULift.up w.as.down)
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def walkingIsoDown' : WalkingIso.{v + 1} ⥤ WalkingIso.{v} where
  obj w := Codiscrete.mk (ULift.up w.as.down)
  map _ := ⟨⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def uliftCoherentIso' :
    (SSet.uliftFunctor.{v + 1, v}).obj coherentIso.{v} ≅ coherentIso.{v + 1} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ walkingIsoLift'.{v}
      invFun := fun x ↦ ULift.up (x ⋙ walkingIsoDown'.{v})
      left_inv := fun ⟨x⟩ ↦ by
        apply ULift.ext
        dsimp only
        apply CategoryTheory.Functor.ext
        · intro i j f; exact Subsingleton.elim _ _
        · intro i; rfl
      right_inv := fun x ↦ by
        dsimp only
        apply CategoryTheory.Functor.ext
        · intro i j f; exact Subsingleton.elim _ _
        · intro i; rfl })
    (fun _ ↦ by ext ⟨x⟩; rfl)

private theorem areHomotopic_ulift {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) :
    AreHomotopic ((SSet.uliftFunctor.{v + 1, v}).map f) ((SSet.uliftFunctor.{v + 1, v}).map g) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  have : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let cIso := uliftCoherentIso'.{v}
  let μ := Functor.LaxMonoidal.μ L A coherentIso.{v}
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let H' : L.obj A ⊗ coherentIso.{v + 1} ⟶ L.obj B :=
    (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ ≫ L.map H
  have hAt (v₀ : coherentIso.{v} _⦋0⦌) (v₁ : coherentIso.{v + 1} _⦋0⦌)
      (hv : cIso.inv.app (op ⦋0⦌) v₁ = ULift.up v₀) (k : A ⟶ B)
      (hk : lift (𝟙 A) (SSet.const v₀) ≫ H = k) :
      lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H' = L.map k := by
    have hPre : lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ =
        L.map (lift (𝟙 A) (SSet.const v₀)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      change μ.app d ⟨a, cIso.inv.app d ((SSet.const v₁).app d a)⟩ = _
      rw [uliftTensor_app']
      apply ULift.ext; apply Prod.ext
      · rfl
      · have hNat := ConcreteCategory.congr_hom
          (cIso.inv.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) v₁
        exact congrArg ULift.down (hNat.trans (congrArg ((L.obj coherentIso.{v}).map _) hv))
    calc lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ H'
        = (lift (𝟙 (L.obj A)) (SSet.const v₁) ≫ (𝟙 (L.obj A) ⊗ₘ cIso.inv) ≫ μ) ≫ L.map H := by
          simp only [H', Category.assoc]
      _ = L.map k := by rw [hPre, ← Functor.map_comp, hk]
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
      (hAt coherentIso.x₀ coherentIso.x₀ (by apply ULift.ext; apply ComposableArrows.ext₀; rfl) f h₀)
      (hAt coherentIso.x₁ coherentIso.x₁ (by apply ULift.ext; apply ComposableArrows.ext₀; rfl) g h₁))

/-- `AreEquivalentFunctors` is preserved by `SSet.uliftFunctor`. -/
theorem AreEquivalentFunctors.ulift {A B A' B' : SSet.{v}} [B.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    AreEquivalentFunctors ((SSet.uliftFunctor.{v + 1, v}).map f)
      ((SSet.uliftFunctor.{v + 1, v}).map f') := by
  let L := SSet.uliftFunctor.{v + 1, v}
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨L.map a, L.map b, categoricalEquivalences_uliftFunctor_map ha,
    categoricalEquivalences_uliftFunctor_map hb, ?_⟩
  rw [← L.map_comp, ← L.map_comp]
  exact areHomotopic_ulift hab

set_option backward.isDefEq.respectTransparency false in
/-- Equivalent Cartesian fibrations over `S` have equivalent pullback functors along every edge
`e : Δ[1] ⟶ S`. -/
theorem areEquivalentFunctors_of_cartesianFibrationsEquivalent {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    {g' : pullback q (edgeEndpointPoint e 1) ⟶ pullback q (edgeEndpointPoint e 0)}
    (hg' : (IntervalCorrespondence.ofEdge q e).IsAssociatedRight g') :
    AreEquivalentFunctors g g' := by
  obtain ⟨f, hw, hfCart, hfCat⟩ := h
  have hqEdge : IsCartesianFibration (pullback.snd q e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hq
  have : InnerFibration q := hq.innerFibration
  have : (pullback q (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd q _)
  have hAll : ∀ t : (Δ[0] : SSet.{u}) ⟶ S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
    ((cartesianFibrationEquivalence_tfae hp hq f hw hfCart).out 1 2).1 hfCat
  let fEdge : pullback p e ⟶ pullback q e := baseChangeMap hw e
  let fFib (i : Fin 2) : pullback p (edgeEndpointPoint e i) ⟶ pullback q (edgeEndpointPoint e i) :=
    baseChangeMap hw (edgeEndpointPoint e i)
  have hfFib_incl (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ fEdge =
        fFib i ≫ (SimplicialCorrespondence.edgeEndpointFiberIso q e i).inv ≫
          pullback.fst (pullback.snd q e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeMap_fst, Category.assoc, Category.assoc]
      have hL : (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
            pullback.fst p e = pullback.fst p (edgeEndpointPoint e i) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e i, Iso.inv_hom_id_assoc]
      have hR : (SimplicialCorrespondence.edgeEndpointFiberIso q e i).inv ≫
          pullback.fst (pullback.snd q e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
            pullback.fst q e = pullback.fst q (edgeEndpointPoint e i) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q e i, Iso.inv_hom_id_assoc]
      rw [← Category.assoc _ _ f, ← Category.assoc _ _ f, hL, hR, baseChangeMap_fst]
    · rw [Category.assoc, Category.assoc, baseChangeMap_snd, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const, SSet.comp_const, SSet.comp_const]
  let M : IntervalCorrespondence (pullback q (edgeEndpointPoint e 0))
      (pullback p (edgeEndpointPoint e 1)) :=
    { total := pullback q e
      projection := pullback.snd q e
      source := (IntervalCorrespondence.ofEdge q e).source
      target := fFib 1 ≫ (IntervalCorrespondence.ofEdge q e).target
      sourceEquivalence := (IntervalCorrespondence.ofEdge q e).sourceEquivalence
      targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _
        (hAll (edgeEndpointPoint e 1)).categoricalEquivalences
        (IntervalCorrespondence.ofEdge q e).targetEquivalence }
  have hM1 : M.IsAssociatedRight (g ≫ fFib 0) := by
    obtain ⟨G, hG⟩ := hg
    let Ghom : pullback p (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p e := G.hom
    have hGover : Ghom ≫ pullback.snd p e =
        snd (pullback p (edgeEndpointPoint e 1)) (Δ[1] : SSet.{u}) := G.over
    have hGsrc : IntervalCorrespondence.intervalFace _ 0 ≫ Ghom =
        g ≫ (IntervalCorrespondence.ofEdge p e).sourceInclusion := G.atSource
    have hGtgt : IntervalCorrespondence.intervalFace _ 1 ≫ Ghom =
        (IntervalCorrespondence.ofEdge p e).targetInclusion := G.atTarget
    refine ⟨⟨Ghom ≫ fEdge,
      by change Ghom ≫ fEdge ≫ pullback.snd q e = _; rw [baseChangeMap_snd, hGover],
      ?_, ?_⟩, fun x ↦ ?_⟩
    · rw [← Category.assoc, hGsrc, Category.assoc]
      change g ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ fEdge = _
      rw [Category.assoc, hfFib_incl 0, ← Category.assoc]
      rfl
    · rw [← Category.assoc, hGtgt]
      change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ fEdge = _
      rw [Category.assoc, hfFib_incl 1, ← Category.assoc]
      rfl
    · have hxBase : IsCartesianEdge p ((IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫
          pullback.fst p e) :=
        (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) _).1 (hG x)
      apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback q e)
      rw [Category.assoc, Category.assoc, baseChangeMap_fst, ← Category.assoc, ← Category.assoc]
      exact hfCart _ hxBase
  have hM2 : M.IsAssociatedRight (fFib 1 ≫ g') := by
    obtain ⟨G', hG'⟩ := hg'
    let G'hom : pullback q (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{u}) ⟶ pullback q e := G'.hom
    have hG'over : G'hom ≫ pullback.snd q e =
        snd (pullback q (edgeEndpointPoint e 1)) (Δ[1] : SSet.{u}) := G'.over
    have hG'src : IntervalCorrespondence.intervalFace _ 0 ≫ G'hom =
        g' ≫ (IntervalCorrespondence.ofEdge q e).sourceInclusion := G'.atSource
    have hG'tgt : IntervalCorrespondence.intervalFace _ 1 ≫ G'hom =
        (IntervalCorrespondence.ofEdge q e).targetInclusion := G'.atTarget
    refine ⟨⟨(fFib 1 ▷ (Δ[1] : SSet.{u})) ≫ G'hom,
      by change (fFib 1 ▷ (Δ[1] : SSet.{u})) ≫ G'hom ≫ pullback.snd q e = _;
         rw [hG'over, whiskerRight_snd], ?_, ?_⟩, fun x ↦ ?_⟩
    · rw [← Category.assoc, intervalFace_naturality', Category.assoc, hG'src, ← Category.assoc]
      rfl
    · rw [← Category.assoc, intervalFace_naturality', Category.assoc, hG'tgt]
      exact (Category.assoc _ _ _).symm
    · rw [← Category.assoc, intervalEdge_naturality']
      exact hG' _
  exact ⟨fFib 1, fFib 0, (hAll _).categoricalEquivalences, (hAll _).categoricalEquivalences,
    M.areHomotopic_of_isAssociatedRight hqEdge hM1 hM2⟩

private theorem areEquivalentFunctors_pullback_edge {E B S : SSet.{u}}
    (q : E ⟶ B) (hq : IsCartesianFibration q) (χ : S ⟶ B) (e : (Δ[1] : SSet.{u}) ⟶ S)
    {g : pullback (pullback.snd q χ) (edgeEndpointPoint e 1) ⟶
      pullback (pullback.snd q χ) (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge (pullback.snd q χ) e).IsAssociatedRight g)
    {g' : pullback q (edgeEndpointPoint (e ≫ χ) 1) ⟶ pullback q (edgeEndpointPoint (e ≫ χ) 0)}
    (hg' : (IntervalCorrespondence.ofEdge q (e ≫ χ)).IsAssociatedRight g') :
    AreEquivalentFunctors g g' := by
  have hqEdge : IsCartesianFibration (pullback.snd q (e ≫ χ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q (e ≫ χ)) hq
  have : InnerFibration q := hq.innerFibration
  have : (pullback q (edgeEndpointPoint (e ≫ χ) 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd q _)
  let M₁ := IntervalCorrespondence.ofEdge (pullback.snd q χ) e
  let M₂ := IntervalCorrespondence.ofEdge q (e ≫ χ)
  have : IsIso M₁.source := (SimplicialCorrespondence.edgeEndpointFiberIso _ e 0).isIso_inv
  have : IsIso M₁.target := (SimplicialCorrespondence.edgeEndpointFiberIso _ e 1).isIso_inv
  have : IsIso M₂.source := (SimplicialCorrespondence.edgeEndpointFiberIso _ (e ≫ χ) 0).isIso_inv
  have : IsIso M₂.target := (SimplicialCorrespondence.edgeEndpointFiberIso _ (e ≫ χ) 1).isIso_inv
  let φ : pullback (pullback.snd q χ) e ≅ pullback q (e ≫ χ) :=
    ((IsPullback.of_hasPullback (pullback.snd q χ) e).flip.paste_vert
      (IsPullback.of_hasPullback q χ).flip).flip.isoPullback
  obtain ⟨c, d, hAssoc⟩ := exists_isAssociatedRight_of_iso' M₁ M₂ φ
    (IsPullback.isoPullback_hom_snd _) hg
  have hHom : AreHomotopic (d.inv ≫ g ≫ c.hom) g' :=
    M₂.areHomotopic_of_isAssociatedRight hqEdge hAssoc hg'
  refine ⟨d.hom, c.hom, SSet.categoricalEquivalences.of_isIso _,
    SSet.categoricalEquivalences.of_isIso _, ?_⟩
  have h := hHom.comp_left d.hom
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h

set_option maxHeartbeats 600000 in
/-- For a large Cartesian fibration `p : X ⟶ S` classified by `χ : S ⟶ Cat_∞ᵒᵖ`, any pullback
functor of `p` along an edge `e : Δ[1] ⟶ S` is equivalent to the lifted functor assigned by `χ` to
`e`. -/
theorem ClassifiesLargeCartesianFibration.areEquivalentFunctors_ambientOppositeEdgeFunctor
    {X S : SSet.{v + 1}} {p : X ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{v}}
    (hχ : ClassifiesLargeCartesianFibration p χ) (e : (Δ[1] : SSet.{v + 1}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    AreEquivalentFunctors g
      ((SSet.uliftFunctor.{v + 1, v}).map (ambientOppositeEdgeFunctor (e ≫ χ))) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let qAmb := ambientUniversalProjection.{v}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{v}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χ) := isCartesianFibration_ambientPullback χ
  have hqPbEdge : IsCartesianFibration (pullback.snd (pullback.snd qAmb χ) e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hqPb
  have hqEdge : IsCartesianFibration (pullback.snd qAmb (e ≫ χ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb (e ≫ χ)) hqAmb
  have : InnerFibration qAmb := hqAmb.innerFibration
  have : InnerFibration (pullback.snd qAmb χ) := hqPb.innerFibration
  have : (pullback (pullback.snd qAmb χ) (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  have : (pullback qAmb (edgeEndpointPoint (e ≫ χ) 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  have : (pullback qAmb (edgeEndpointPoint (e ≫ χ) 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let C := ambientOppositeEdgeSource (e ≫ χ)
  let D := ambientOppositeEdgeTarget (e ≫ χ)
  have : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  obtain ⟨gPb, hgPb⟩ :=
    (IntervalCorrespondence.ofEdge (pullback.snd qAmb χ) e).exists_isAssociatedRight hqPbEdge
  obtain ⟨gUniv, hgUniv⟩ :=
    (IntervalCorrespondence.ofEdge qAmb (e ≫ χ)).exists_isAssociatedRight hqEdge
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomUniv⟩ :=
    ambientUniversalEdgePullback_areHomotopic (e ≫ χ) gUniv hgUniv
  have h1 : AreEquivalentFunctors g gPb :=
    areEquivalentFunctors_of_cartesianFibrationsEquivalent hχ.1 hqPb hχ.2 e hg hgPb
  have h2 : AreEquivalentFunctors gPb gUniv :=
    areEquivalentFunctors_pullback_edge qAmb hqAmb χ e hgPb hgUniv
  have h3 : AreEquivalentFunctors (L.map (ambientOppositeEdgeFunctor (e ≫ χ))) gUniv :=
    ⟨u₁, u₀, hu₁, hu₀, hHomUniv.symm⟩
  exact h1.trans (h2.trans h3.symm)

/-- For a large coCartesian fibration `p : X ⟶ S` classified by `χ : S ⟶ Cat_∞`, any pushforward
functor of `p` along an edge `e : Δ[1] ⟶ S` is equivalent to the lifted functor assigned by `χ` to
`e`. -/
theorem ClassifiesLargeCocartesianFibration.areEquivalentFunctors {X S : SSet.{v + 1}} {p : X ⟶ S}
    {χ : S ⟶ catInfinity.{v}} (hχ : ClassifiesLargeCocartesianFibration p χ)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g)
    {C D : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1} (hF : e ≫ χ = catInfinityEdgeOf F) :
    AreEquivalentFunctors g ((SSet.uliftFunctor.{v + 1, v}).map F) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  have := C.2
  have := D.2
  have : D.1.op.Quasicategory := quasicategory_op
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have hp' : InnerFibration (opFunctor.map p) := hχ.2.1.innerFibration
  have (t : (Δ[0] : SSet.{v + 1}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have (t : (Δ[0] : SSet.{v + 1}) ⟶ S.op) : (pullback (opFunctor.map p) t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ t)
  have (A : SSet.{v + 1}) [A.Quasicategory] : A.op.Quasicategory := quasicategory_op
  have (A : SSet.{v}) [A.Quasicategory] : (L.obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨g', hg', hgg'⟩ := exists_isAssociatedRight_op' p e hg
  obtain ⟨F', hF'⟩ := exists_eq_catInfinityEdgeOf ((e ≫ χ) ≫ catInfinityOpposite) rfl rfl
  have hFF' : AreEquivalentFunctors F' (opFunctor.map F) := .of_opposite
    ((congrArg (· ≫ catInfinityOpposite) hF).symm.trans hF')
  have := (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
    (e ≫ χ) ≫ catInfinityOpposite))).2
  have := (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
    (e ≫ χ) ≫ catInfinityOpposite))).2
  let E := oppositeEdge' e ≫ largeOppositeClassifier χ
  have hEeq : E = (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map ((e ≫ χ) ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom := by
    dsimp only [E, oppositeEdge', largeOppositeClassifier]
    rw [Category.assoc, Category.assoc, ← opFunctor.map_comp_assoc]
  have := (ambientOppositeEdgeSource E).2
  have := (ambientOppositeEdgeTarget E).2
  have hE : AreEquivalentFunctors (ambientOppositeEdgeFunctor E) F' := by
    have h := areEquivalentFunctors_ambientOppositeEdgeFunctor F'
    rwa [← hF', ← hEeq] at h
  have h1 := hχ.2.areEquivalentFunctors_ambientOppositeEdgeFunctor (oppositeEdge' e) hg'
  have h2 : AreEquivalentFunctors (L.map (ambientOppositeEdgeFunctor E)) (L.map (opFunctor.map F)) :=
    (hE.trans hFF').ulift
  exact .of_op (hgg'.symm.trans (h1.trans h2))

end

end HigherToposTheory
