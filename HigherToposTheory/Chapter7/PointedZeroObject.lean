module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.FinalVertexSubcategory
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter4.InitialObjectDuality
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# The zero object of the pointed arrow quasicategory

[HTT Lemma 7.2.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=744),
April 2017 edition, printed p. 726. The identity of a final vertex is zero
among arrows out of final vertices. When the vertex is also initial, the
original target evaluation is a categorical equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod MonoidalCategory Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The full subcomplex of the original arrow simplicial set on arrows with final source. -/
@[expose] def finalSourceArrows (C : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  (fullSubcategory C (stronglyFinal C)).preimage (arrowEndpoint C 0)

/-- The vertex condition selecting arrows whose source is final. -/
def hasFinalSource (C : SSet.{u}) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory :=
  fun e ↦ stronglyFinal C ((mapHomotopyCategory (arrowEndpoint C 0)).obj e)

/-- The inverse image description imposes precisely the full subcategory condition. -/
theorem finalSourceArrows_eq_fullSubcategory (C : SSet.{u}) :
    finalSourceArrows C = fullSubcategory _ (hasFinalSource C) := by
  ext d e
  rw [mem_fullSubcategory_obj]
  change (∀ v : ⦋0⦌ ⟶ d.unop,
    stronglyFinal C (HomotopyCategory.mk (C.map v.op ((arrowEndpoint C 0).app d e)))) ↔ _
  apply forall_congr'
  intro v
  change stronglyFinal C (HomotopyCategory.mk (C.map v.op ((arrowEndpoint C 0).app d e))) ↔
    stronglyFinal C (HomotopyCategory.mk ((arrowEndpoint C 0).app _
      (((ihom (Δ[1] : SSet.{u})).obj C).map v.op e)))
  rw [← NatTrans.naturality_apply]

/-- Forget the point by evaluating the original arrow at its target. -/
@[expose] def finalSourceArrowsTarget (C : SSet.{u}) : (finalSourceArrows C : SSet.{u}) ⟶ C :=
  (finalSourceArrows C).ι ≫ arrowEndpoint C 1

private abbrev finalVerticesBook (C : SSet.{u}) := fullSubcategory C (stronglyFinal C)

private def source {C : SSet.{u}} :
    (finalSourceArrows C : SSet.{u}) ⟶ (finalVerticesBook C : SSet.{u}) :=
  (finalVerticesBook C).fromPreimage (arrowEndpoint C 0)

private theorem sourcePullback (C : SSet.{u}) :
    IsPullback (finalSourceArrows C).ι (source (C := C)) (arrowEndpoint C 0)
      (finalVerticesBook C).ι :=
  (SSet.Subcomplex.isPullback_fromPreimage _ _).flip

private theorem sourceCartesian (C : SSet.{u}) [C.Quasicategory] :
    IsCartesianFibration (source (C := C)) := by
  apply isCartesianFibration_of_isPullback (sourcePullback C)
  have h := (isBifibration_arrowEndpoint C).isCartesianFibration_snd
  rwa [lift_snd] at h

private def finalVertex {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    (finalVerticesBook C : SSet.{u}) _⦋0⦌ :=
  ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((stronglyFinal_iff_isFinal _).2 ht)⟩

private theorem finalVerticesTrivial {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    trivialKanFibrations (terminal.from (finalVerticesBook C : SSet.{u})) :=
  (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).2

private theorem pointEquivalence {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    categoricalEquivalences (SSet.const (finalVertex ht) :
      (Δ[0] : SSet.{u}) ⟶ (finalVerticesBook C : SSet.{u})) := by
  have h := finalVerticesTrivial ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  apply categoricalEquivalences.of_postcomp _ (terminal.from _) (categoricalEquivalence_of_rlp_monomorphisms h)
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  rw [show SSet.const (finalVertex ht) ≫ terminal.from (finalVerticesBook C : SSet.{u}) = e.hom
    from terminalIsTerminal.hom_ext _ _]
  exact categoricalEquivalences.of_isIso e.hom

private def fixedToFinalSource {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedSourceArrows t ⟶ (finalSourceArrows C : SSet.{u}) := by
  change pullback (arrowEndpoint C 0) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) ⟶
    (finalSourceArrows C : SSet.{u})
  let pt : (Δ[0] : SSet.{u}) ⟶ (finalVerticesBook C : SSet.{u}) := SSet.const (finalVertex ht)
  let π := pullback.snd (arrowEndpoint C 0) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  have hpt : pt ≫ (finalVerticesBook C).ι = SSet.const t := by
    dsimp only [pt]
    rw [SSet.const_comp]
    rfl
  refine (sourcePullback C).lift (pullback.fst _ _) (π ≫ pt) ?_
  calc
    pullback.fst (arrowEndpoint C 0) (SSet.const t) ≫ arrowEndpoint C 0 =
        π ≫ SSet.const t := pullback.condition
    _ = π ≫ pt ≫ (finalVerticesBook C).ι := congrArg (π ≫ ·) hpt.symm
    _ = (π ≫ pt) ≫ (finalVerticesBook C).ι := (Category.assoc _ _ _).symm

@[reassoc] private theorem fixedToFinalSource_ι {C : SSet.{u}} {t : C _⦋0⦌}
    (ht : IsFinal C t) :
    fixedToFinalSource ht ≫ (finalSourceArrows C).ι = fixedSourceArrowsInclusion t :=
  (sourcePullback C).lift_fst _ _ _

private theorem fixedToFinalSource_equivalence {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) :
    categoricalEquivalences (fixedToFinalSource ht) := by
  let pt : (Δ[0] : SSet.{u}) ⟶ (finalVerticesBook C : SSet.{u}) := SSet.const (finalVertex ht)
  let π := pullback.snd (arrowEndpoint C 0) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  have hsrc : fixedToFinalSource ht ≫ source = π ≫ pt := (sourcePullback C).lift_snd _ _ _
  have hpb : IsPullback (fixedToFinalSource ht) π source pt := by
    apply IsPullback.flip
    refine IsPullback.of_bot ?_ hsrc.symm (sourcePullback C).flip
    rw [fixedToFinalSource_ι, show pt ≫ (finalVerticesBook C).ι = SSet.const t by
      rw [SSet.const_comp]; rfl]
    exact (IsPullback.of_hasPullback (arrowEndpoint C 0) (SSet.const t)).flip
  rw [← hpb.isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    ((sourceCartesian C).isCategoricalEquivalence_pullback_fst
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (pointEquivalence ht))).categoricalEquivalences

/-- The pointed identity of the chosen final vertex, using the original arrow simplicial set. -/
def finalSourceIdentity {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    (finalSourceArrows C : SSet.{u}) _⦋0⦌ :=
  (fixedToFinalSource ht).app _
    ((pointUndercategoryToFixedSourceArrows t).app _ (pointUndercategoryIdentity t))

private theorem joinIdentity_value {C : SSet.{u}} (t : C _⦋0⦌) :
    (joinExtensionsSimplexEquiv (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) ⦋0⦌
      (pointUndercategoryIdentity t)).val = SSet.const t := by
  unfold pointUndercategoryIdentity
  rw [Equiv.apply_symm_apply]

/-- Evaluate the inverse join adjunction at the standard vertex.
Adapted under Apache-2.0 from Keima Akasaka's `leftUncurry_const` in
[lean-formalizations at add9228c](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/StrongFinalUndercategories.lean).
-/
private theorem joinAdjunction_point {A C : SSet.{u}} (p : A ⟶ C)
    (v : (joinExtensions p) _⦋0⦌) :
    (((simplicialJoinUnderLeftAdjunction A).homEquiv (Δ[0] : SSet.{u}) (Under.mk p)).symm
      (SSet.const v)).right = (joinExtensionsSimplexEquiv p ⦋0⦌ v).val := by
  let D := (Δ[0] : SSet.{u})
  let a := (SSet.const v : D ⟶ joinExtensions p)
  let x : D _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let E := (simplicialJoinUnderLeftAdjunction A).homEquiv D (Under.mk p)
  let f := E.symm a
  have ev := simplicialJoinUnderLeft_homEquiv_app_right f (op ⦋0⦌) x
  change ((E f).app (op ⦋0⦌) x).right =
    simplicialJoinBifunctor.map (𝟙 A ×ₘ SSet.yonedaEquiv.symm x) ≫ f.right at ev
  have hf : E f = a := E.apply_symm_apply a
  rw [hf, stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm x) (𝟙 D)] at ev
  have hid : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 D) = 𝟙 (simplicialJoin A D) :=
    simplicialJoinBifunctor.map_id (A, D)
  have hv : a.app (op ⦋0⦌) x = v := by
    change (joinExtensions p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [SimplexCategory.const_eq_id, op_id, (joinExtensions p).map_id]
    rfl
  have hRight := congrArg (· ≫ (f.right : simplicialJoin A D ⟶ C)) hid
  exact ((ev.trans hRight).trans (Category.id_comp _)).symm.trans (congrArg Under.Hom.right hv)

private theorem uncurryPointIdentity {C : SSet.{u}} (t : C _⦋0⦌) :
    uncurry ((SSet.const (pointUndercategoryIdentity t) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      pointUndercategoryToFixedSourceArrows t ≫ fixedSourceArrowsInclusion t) =
        SSet.const t := by
  rw [← Category.assoc, ← fixedSourceArrowsHomEquiv_uncurry,
    pointUndercategoryToFixedSourceArrows_computation]
  have h := (joinAdjunction_point (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    (pointUndercategoryIdentity t)).trans (joinIdentity_value t)
  exact (congrArg (cylinderToPrefixPointJoin 0 ≫ ·) h).trans
    (SSet.comp_const (cylinderToPrefixPointJoin 0) t)

private theorem constEdgeFromPoint {C : SSet.{u}} (t : C _⦋0⦌)
    (e : 𝟙_ SSet.{u} ≅ (Δ[0] : SSet.{u})) :
    SSet.yonedaEquiv (e.inv ≫ curry' (SSet.const (X := (Δ[1] : SSet.{u})) t)) =
      constFunctorVertex Δ[1] t := by
  let z := curry' (SSet.const (X := (Δ[1] : SSet.{u})) t)
  change z.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
    z.app (op ⦋0⦌) PUnit.unit
  exact congrArg (fun x : PUnit ↦ z.app (op ⦋0⦌) x) (Subsingleton.elim _ _)

/-- The underlying arrow of the pointed identity is literally the constant edge at the final vertex. -/
theorem finalSourceIdentity_val {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    (finalSourceIdentity ht).val = constFunctorVertex Δ[1] t := by
  let a : (Δ[0] : SSet.{u}) ⟶ joinExtensions (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) :=
    SSet.const (pointUndercategoryIdentity t)
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    stdSimplex.isTerminalObj₀.{u}
  have he : uncurry (e.inv ≫ curry' (SSet.const (X := (Δ[1] : SSet.{u})) t)) =
      SSet.const t := by
    rw [uncurry_natural_left, curry', uncurry_curry, SSet.comp_const, SSet.comp_const]
  have hmap : a ≫ pointUndercategoryToFixedSourceArrows t ≫ fixedSourceArrowsInclusion t =
      e.inv ≫ curry' (SSet.const (X := (Δ[1] : SSet.{u})) t) :=
    MonoidalClosed.uncurry_injective ((uncurryPointIdentity t).trans he.symm)
  calc
    (finalSourceIdentity ht).val =
        SSet.yonedaEquiv (a ≫ pointUndercategoryToFixedSourceArrows t ≫ fixedSourceArrowsInclusion t) := by
      simp only [SSet.yonedaEquiv_comp, a, SSet.yonedaEquiv_const]
      exact ConcreteCategory.congr_hom (congr_app (fixedToFinalSource_ι ht) (op ⦋0⦌)) _
    _ = SSet.yonedaEquiv (e.inv ≫ curry' (SSet.const (X := (Δ[1] : SSet.{u})) t)) :=
      congrArg SSet.yonedaEquiv hmap
    _ = constFunctorVertex Δ[1] t := constEdgeFromPoint t e

/-- The identity of a final vertex is a zero object of the pointed arrow quasicategory. -/
theorem finalSourceIdentity_isZero {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) :
    IsInitial (finalSourceArrows C : SSet.{u}) (finalSourceIdentity ht) ∧
    IsFinal (finalSourceArrows C : SSet.{u}) (finalSourceIdentity ht) := by
  let F : SSet.{u} := finalVerticesBook C
  let : F.KanComplex := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).1
  let : InnerFibration (source (C := C)) := (sourceCartesian C).innerFibration
  let := SSet.quasicategory_of_innerFibration (source (C := C))
  constructor
  · let e := pointUndercategoryToFixedSourceArrows t ≫ fixedToFinalSource ht
    have he := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_pointUndercategoryToFixedSourceArrows t)
      (fixedToFinalSource_equivalence ht)
    apply SimplicialMap.isInitial_of_isHInitial
    exact (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he) _).2
      (SimplicialMap.IsHInitial.of_isInitial (isInitial_pointUndercategoryIdentity t))
  · intro n f hf
    have hf' : (f ≫ (finalSourceArrows C).ι).app (op ⦋0⦌) (boundaryLastVertex n) =
        constFunctorVertex Δ[1] t := by
      change (f.app _ (boundaryLastVertex n)).val = _
      rw [hf, finalSourceIdentity_val]
    obtain ⟨g, hg⟩ := isFinal_constFunctor Δ[1] ht n _ hf'
    have hr : SSet.Subcomplex.range g ≤ finalSourceArrows C := by
      rw [finalSourceArrows_eq_fullSubcategory]
      apply range_le_fullSubcategory_of_boundary
      intro v
      have he := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) v
      change g.app _ v.val = (f.app _ v).val at he
      rw [he]
      exact (mem_fullSubcategory_obj_zero (hasFinalSource C) _).1
        (finalSourceArrows_eq_fullSubcategory C ▸ (f.app _ v).property)
    refine ⟨SSet.Subcomplex.lift g hr, (cancel_mono (finalSourceArrows C).ι).1 ?_⟩
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact hg

/-- If the final vertex of the original quasicategory is initial, the actual
target evaluation from pointed objects is a categorical equivalence. -/
theorem isCategoricalEquivalence_finalSourceArrowsTarget {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) (hi : IsInitial C t) :
    SimplicialMap.IsCategoricalEquivalence (finalSourceArrowsTarget C) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_precomp _ _ (fixedToFinalSource_equivalence ht)
  rw [finalSourceArrowsTarget, fixedToFinalSource_ι_assoc]
  change categoricalEquivalences (fixedSourceArrowsTarget t)
  apply categoricalEquivalences.of_precomp _ _ (categoricalEquivalences_pointUndercategoryToFixedSourceArrows t)
  rw [pointUndercategoryToFixedSourceArrows_target]
  have h := (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection t).1 hi
  rw [← simplicialUndercategoryIsoShared_projection] at h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalence_of_rlp_monomorphisms h)

end

end HigherToposTheory
