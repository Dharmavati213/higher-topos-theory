module

public import HigherToposTheory.Chapter7.ToposShape.ActualSlicePointwiseCanonicalSections
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter2.SimplicialSliceBaseChange
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalSectionPairs
import all HigherToposTheory.Chapter7.ToposShape.ActualSlicePointwiseCanonicalSections
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping

/-!
# Fixing the canonical spaces section in the actual comparison

A pair with a varying spaces coefficient lifts to a pair with the fixed
canonical section, up to homotopy over its entire base. When the varying
comparison is pointwise an equivalence, the fixed comparison is one too.
The same fixed comparison lifts through the marked span to the unmarked
universal overcategory, with its marked leg retained exactly.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev fixedSectionPairOver (K : spaces.{u} _⦋0⦌) :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left)

private abbrev varyingSectionPairOver (K : spaces.{u} _⦋0⦌) :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
    lTopInverseImageCoeffProj spaces.{u})

private def varyingSectionPairSpaces (K : spaces.{u} _⦋0⦌) :
    varyingSectionPairOver K ⟶ Over.mk (lTopInverseImageCoeffProj spaces.{u}) :=
  Over.homMk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left) rfl

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_fixedSectionPair_homotopicOver
    (K : spaces.{u} _⦋0⦌) {R : Over (LTop.{u} : SSet.{u + 2}).op}
    (f : R ⟶ varyingSectionPairOver K) :
    ∃ r : R ⟶ fixedSectionPairOver K,
      SimplicialHomotopicOver (r ≫ lTopCanonicalSectionPairInclusion K) f := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  let Z := Over.mk (lTopInverseImageCoeffProj spaces.{u})
  let w : R ⟶ Over.mk (𝟙 S) := Over.homMk R.hom (Category.comp_id _)
  let c : R ⟶ Z := w ≫ lTopSpacesCoeffSection.{u}
  let g := varyingSectionPairSpaces K
  have hg : rightFibrations g.left := rightFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) rightFibrations_lTopArrowInitialEvalZero.{u}
  have htriv : (monomorphisms SSet.{u + 2}).rlp Z.hom :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u}
  obtain ⟨f', h', H⟩ := exists_lift_homotopy_of_rightFibration g hg f c
    (homotopicOver_of_codomain_rlp_monomorphisms htriv c (f ≫ g))
  let p := lTopArrowInitialEvalZero.{u}.left
  let t := (lTopSpaceCoeffPointSection K).left
  let a := f' ≫ lTopSliceSectionPairArrow K
  have hSecond : f'.left ≫ pullback.snd p (lTopSpacesEvalAt K).left =
      R.hom ≫ lTopSpacesCoeffSection.{u}.left := by
    exact congrArg Over.Hom.left h'
  have hComm : a.left ≫ p = R.hom ≫ t := by
    change (f'.left ≫ pullback.fst p (lTopSpacesEvalAt K).left) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hSecond, Category.assoc]
    rfl
  let r : R ⟶ fixedSectionPairOver K :=
    Over.homMk (pullback.lift a.left R.hom hComm) (pullback.lift_snd _ _ _)
  have hr : r ≫ lTopCanonicalSectionPairInclusion K = f' := by
    apply Over.OverMorphism.ext
    change pullback.lift a.left R.hom hComm ≫ pullback.lift _ _ _ = f'.left
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      change pullback.lift a.left R.hom hComm ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, pullback.lift_snd]
      change pullback.lift a.left R.hom hComm ≫
        pullback.snd _ _ ≫ lTopSpacesCoeffSection.{u}.left = _
      rw [pullback.lift_snd_assoc, hSecond]
  exact ⟨r, hr.symm ▸ H⟩


set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_fixedSectionPair_homotopicOver_baseChange
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B}
    (f : R ⟶ (Over.pullback b).obj (varyingSectionPairOver K)) :
    ∃ r : R ⟶ (Over.pullback b).obj (fixedSectionPairOver K),
      SimplicialHomotopicOver (r ≫ (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)) f := by
  let A := Over.mapPullbackAdj b
  let w := (A.homEquiv R (varyingSectionPairOver K)).symm f
  obtain ⟨t, H⟩ := exists_fixedSectionPair_homotopicOver K w
  let r := A.homEquiv R (fixedSectionPairOver K) t
  refine ⟨r, ?_⟩
  have H' := homotopicOver_homEquiv_of_homotopicOver b H
  change SimplicialHomotopicOver
    (A.homEquiv R _ (t ≫ lTopCanonicalSectionPairInclusion K)) (A.homEquiv R _ w) at H'
  rw [A.homEquiv_naturality_right] at H'
  simpa only [w, Equiv.apply_symm_apply] using H'


set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp
    {B : SSet.{u}} {P Q R : Over B} (f : P ⟶ Q) (g : Q ⟶ R) (h : P ⟶ R)
    (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom) (hR : rightFibrations R.hom)
    (H : SimplicialHomotopicOver (f ≫ g) h)
    (hg : RightFibrationPointwiseEquivalence g) (hh : RightFibrationPointwiseEquivalence h) :
    RightFibrationPointwiseEquivalence f := by
  intro v
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (strictFiber P v).KanComplex := kanComplex_pullback_of_rightFibrations _ hP v
  let : (strictFiber Q v).KanComplex := kanComplex_pullback_of_rightFibrations _ hQ v
  let : (strictFiber R v).KanComplex := kanComplex_pullback_of_rightFibrations _ hR v
  let X : KanHomotopyCategory := ⟨strictFiber P v, inferInstance⟩
  let Y : KanHomotopyCategory := ⟨strictFiber R v, inferInstance⟩
  let a : X ⟶ Y := KanHomotopyCategory.classOf (strictFiberMap (f ≫ g) v)
  let b : X ⟶ Y := KanHomotopyCategory.classOf (strictFiberMap h v)
  have hAb : a = b := (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 (homotopicOver_strictFiber H v)
  have hb : IsIso b := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) (strictFiberMap h v)).2 (hh v)
  have he : IsIso a := hAb.symm ▸ hb
  have H' := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) (strictFiberMap (f ≫ g) v)).1 he
  rw [← strictFiberMap_comp] at H'
  exact hasSimplicialHomotopyInverse_of_comp_right_v (hg v) H'

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the fixed canonical section retains the same marked arrow. -/
theorem lTopCanonicalSectionPairInclusion_comp_arrow (K : spaces.{u} _⦋0⦌) :
    lTopCanonicalSectionPairInclusion K ≫ lTopSliceSectionPairArrow K =
      lTopCanonicalSectionPairArrow K := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift a pointwise equivalence to the varying section pairs to a pointwise
equivalence to the fixed canonical section pairs, keeping the same original base. -/
theorem exists_fixedCanonicalSectionPair_comparison
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B} (hR : rightFibrations R.hom)
    (f : R ⟶ (Over.pullback b).obj (Over.mk
      (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u})))
    (hf : RightFibrationPointwiseEquivalence f) :
    ∃ r : R ⟶ (Over.pullback b).obj
        (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left)),
      RightFibrationPointwiseEquivalence r ∧
      SimplicialHomotopicOver (r ≫ (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)) f := by
  obtain ⟨r, H⟩ := exists_fixedSectionPair_homotopicOver_baseChange b K f
  let i := (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)
  have hQ := rightFibrations_lTopCanonicalSectionPairProj K
  have hT := rightFibrations_lTopSliceSectionPairsProj K
  have hq : rightFibrations ((Over.pullback b).obj (fixedSectionPairOver K)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ
  have ht : rightFibrations ((Over.pullback b).obj (varyingSectionPairOver K)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hT
  have hi : RightFibrationPointwiseEquivalence i := rightFibrationPointwiseEquivalence_baseChange b
    hQ hT (rightFibrationPointwiseEquivalence_lTopCanonicalSectionPairInclusion K)
  exact ⟨r, rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp r i f hR hq ht H hi hf, H⟩


set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the specified fixed section comparison through the same marked span.
The marked leg remains exact, and the unmarked leg gives a pointwise
equivalence into the pullback of the literal universal overcategory. -/
theorem exists_canonicalSectionPair_lift_to_universalSections
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B} (hR : rightFibrations R.hom) :
    let σ := lTopSpaceCoeffPointSection K
    let q := (coefficientProjectionPost (Δ[0] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
    let T := Over.mk (pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left)
    let P := Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left)
    let Q := Over.mk (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K))
    let Q₀ := Over.mk (pullback.snd lTopOverInitialProj.{u} (b ≫ lTopCartesianSpaceSection K))
    ∀ (r : R ⟶ (Over.pullback b).obj P), RightFibrationPointwiseEquivalence r →
    ∃ (f : T ⟶ P) (g : T ⟶ Q) (m : R ⟶ (Over.pullback b).obj T)
      (i : (Over.pullback b).obj Q ≅ Q₀),
      m ≫ (Over.pullback b).map f = r ∧
      RightFibrationPointwiseEquivalence (m ≫ (Over.pullback b).map g ≫ i.hom) ∧
      f.left ≫ pullback.fst lTopArrowInitialEvalZero.{u}.left σ.left =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalToArrowInitial.{u}.left ∧
      g.left ≫ pullback.fst lTopOverInitialProj.{u} (lTopCartesianSpaceSection K) =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalEvalZero.{u}.left ≫
          (coefficientProjectionPointIso lTopOverInitialMarked.{u}).hom.left ≫
          (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι := by
  intro σ q T P Q Q₀ r hr
  obtain ⟨f, g, hT, hf, hg, hfc, hgc⟩ := exists_arrowInitialPullback_matchedSpan σ
  let U := Over.pullback b
  have hP : rightFibrations P.hom := rightFibrations_lTopCanonicalSectionPairProj K
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : lTopMarkedFibration.{u}.left.obj.Quasicategory := quasicategory_of_innerFibration lTopMarkedFibration.{u}.hom.hom
  have hUnmarked : rightFibrations lTopOverInitialProj.{u} :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hQ : rightFibrations Q.hom := rightFibrations.pullback_snd _ _ hUnmarked
  have hQ₀ : rightFibrations Q₀.hom := rightFibrations.pullback_snd _ _ hUnmarked
  have hPull {A : Over (LTop.{u} : SSet.{u + 2}).op} (hA : rightFibrations A.hom) :
      rightFibrations (U.obj A).hom := rightFibrations.pullback_snd _ _ hA
  have hPullTriv {A C : Over (LTop.{u} : SSet.{u + 2}).op} {w : A ⟶ C}
      (hw : trivialKanFibrations w.left) : trivialKanFibrations (U.map w).left := by
    have h := HigherToposTheory.SimplicialSliceBaseChange.baseChangeMap_pullback b w
    exact trivialKanFibrations.of_isPullback h.flip hw
  let f' : U.obj T ⟶ U.obj P := U.map f
  obtain ⟨e, he⟩ := exists_section_of_trivialKanFibrations (hPullTriv (w := f) hf)
  let t : U.obj P ⟶ U.obj T := Over.homMk e (by
    rw [← Over.w f', ← Category.assoc]; exact he ▸ Category.id_comp _)
  have ht : t ≫ f' = 𝟙 _ := Over.OverMorphism.ext he
  let m := r ≫ t
  have hm : m ≫ f' = r := by rw [Category.assoc, ht, Category.comp_id]
  have H : SimplicialHomotopicOver (m ≫ f') r := by
    rw [hm]
    refine ⟨simplicialHomotopyOfCylinder (fst R.left Δ[1] ≫ r.left)
      (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _), ?_⟩
    change (fst R.left Δ[1] ≫ r.left) ≫ (U.obj P).hom = _
    rw [Category.assoc, Over.w r]
  have hf' := rightFibrationPointwiseEquivalence_of_trivialKanFibrations (hPull hT) (hPull hP) (hPullTriv hf)
  have hg' := rightFibrationPointwiseEquivalence_of_trivialKanFibrations (hPull hT) (hPull hQ) (hPullTriv hg)
  have hm' : RightFibrationPointwiseEquivalence m :=
    rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp m f' r hR (hPull hT) (hPull hP) H hf' hr
  let i : U.obj Q ≅ Q₀ := Over.isoMk
    (pullbackLeftPullbackSndIso lTopOverInitialProj.{u} (lTopCartesianSpaceSection K) b)
    (pullbackLeftPullbackSndIso_hom_snd _ _ _)
  exact ⟨f, g, m, i, hm, rightFibrationPointwiseEquivalence_comp hR (hPull hT) hQ₀ hm'
    (rightFibrationPointwiseEquivalence_comp (hPull hT) (hPull hQ) hQ₀ hg'
      (rightFibrationPointwiseEquivalence_of_iso i)), hfc, hgc⟩

end
end HigherToposTheory.ToposShape
