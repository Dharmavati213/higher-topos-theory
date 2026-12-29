module

public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.KanTruncationCharacterization
import all HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import all LeanFormalizations.Quasicategories.EdgeTransport
import HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.KanPullbackCospans
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Effective groupoids and n-categories

[HTT Proposition 6.4.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663),
April 2017, printed p. 645.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private abbrev pt : SSet.{u} := Δ[0]

private theorem kanFibration_of_pullback {P A B S : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (h : IsPullback a b p q) [Fibration p] : Fibration b :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback h
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

private theorem kanComplex_pullback {A B S : SSet.{u}} [B.KanComplex]
    (p : A ⟶ S) [Fibration p] (q : B ⟶ S) : (pullback p q).KanComplex := by
  let : Fibration (pullback.snd p q) := kanFibration_of_pullback (IsPullback.of_hasPullback p q)
  exact isFibrant_of_fibration (pullback.snd p q)

private theorem kanComplex_product (A B : SSet.{u}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  let : Fibration (terminalIsTerminal.from A) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
  let : Fibration (snd A B) := kanFibration_of_pullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) terminalIsTerminal)
  exact isFibrant_of_fibration (snd A B)

private theorem homotopyEquivalence_of_trivialTerminal {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (hA : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from A))
    (hB : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from B)) :
    HasSimplicialHomotopyInverse f := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1
  apply W.of_postcomp f (stdSimplex.isTerminalObj₀.from B)
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ hB))
  rw [stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from B)
    (stdSimplex.isTerminalObj₀.from A)]
  exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ hA)

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_arrowEndpoint_zero (Z : SSet.{u}) [Z.KanComplex] :
    (monomorphisms SSet.{u}).rlp (LeanFormalizations.Quasicategories.arrowEndpoint Z 0) := by
  let i : pt ⟶ (Δ[1] : SSet.{u}) := stdSimplex.δ (1 : Fin 2)
  have hi : anodyneExtensions i :=
    leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint
  have h : (pre i).app Z ≫ pointCotensorNatIso.hom.app Z =
      LeanFormalizations.Quasicategories.arrowEndpoint Z 0 := by
    rw [comp_pointCotensorNatIso_hom_app, uncurry_pre, ← Category.assoc]
    congr 1
  rw [← h]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ exponentRestriction_trivial hi)
    (rlp_of_isIso _ _)

private abbrev pathsFrom {Z : SSet.{u}} (x : Z _⦋0⦌) :=
  pullback (LeanFormalizations.Quasicategories.arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z)

private abbrev pathsFromTarget {Z : SSet.{u}} (x : Z _⦋0⦌) : pathsFrom x ⟶ Z :=
  pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint Z 0) (SSet.const x) ≫
    LeanFormalizations.Quasicategories.arrowEndpoint Z 1

private abbrev fixedFirst {Z : SSet.{u}} (x : Z _⦋0⦌) : Z ⟶ Z ⊗ Z :=
  lift (SSet.const x) (𝟙 Z)

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSource_isPullback {E X Z : SSet.{u}} (s : E ⟶ X) (t : E ⟶ Z)
    (x : X _⦋0⦌) :
    IsPullback (pullback.fst s (SSet.const x : pt ⟶ X))
      (pullback.fst s (SSet.const x : pt ⟶ X) ≫ t) (lift s t) (lift (SSet.const x) (𝟙 Z)) := by
  let u := (SSet.const x : pt ⟶ X)
  let a := pullback.fst s u
  let b := pullback.snd s u
  have hw : a ≫ lift s t = (a ≫ t) ≫ lift (SSet.const x) (𝟙 Z) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      exact (pullback.condition : a ≫ s = b ≫ u).trans (SSet.comp_const _ _)
    · simp
  apply IsPullback.mk' hw
  · intro T l r h _
    apply pullback.hom_ext h
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro T l r h
    have hc : l ≫ s = stdSimplex.isTerminalObj₀.from T ≫ u := by
      have h' := congrArg (· ≫ fst X Z) h
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const] at h'
      exact h'.trans (SSet.comp_const _ _).symm
    let m := pullback.lift l (stdSimplex.isTerminalObj₀.from T) hc
    refine ⟨m, pullback.lift_fst .., ?_⟩
    change m ≫ a ≫ t = r
    rw [← Category.assoc, pullback.lift_fst]
    have h' := congrArg (· ≫ snd X Z) h
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id] using h'

private theorem pathsFrom_isPullback {Z : SSet.{u}} (x : Z _⦋0⦌) :
    IsPullback (pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint Z 0) (SSet.const x))
      (pathsFromTarget x) (arrowEndpoints Z) (fixedFirst x) :=
  fixedSource_isPullback _ _ x

set_option backward.isDefEq.respectTransparency false in
private def pathsFromTargetFiberIso {Z : SSet.{u}} (x y : Z _⦋0⦌) :
    pullback (pathsFromTarget x) (SSet.const y : pt ⟶ Z) ≅ cylinderMappingFiber x y := by
  have hp := (IsPullback.of_hasPullback (pathsFromTarget x) (SSet.const y : pt ⟶ Z)).paste_horiz
    (pathsFrom_isPullback x)
  have he : (SSet.const y : pt ⟶ Z) ≫ fixedFirst x = SSet.const (x, y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rfl
  rw [he] at hp
  exact hp.isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem isHomotopyTruncated_pullback_of_trivialTerminal {A B Z : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [Z.KanComplex]
    (p : A ⟶ Z) (q : B ⟶ Z) [Fibration p]
    (hA : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from A))
    (hB : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from B))
    {k : ℤ} (hk : -1 ≤ k) (hZ : IsHomotopyTruncated k Z) :
    let : (pullback p q).KanComplex := kanComplex_pullback p q
    IsHomotopyTruncated (k - 1) (pullback p q) := by
  let R := (monomorphisms SSet.{u}).rlp
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  obtain ⟨a, _⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ hA)
  obtain ⟨b, _⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ hB)
  let x := SSet.yonedaEquiv (a ≫ p)
  let y := SSet.yonedaEquiv (b ≫ q)
  have hx : SSet.const x = a ≫ p := by simp [x, ← SSet.yonedaEquiv_symm_zero]
  have hy : SSet.const y = b ≫ q := by simp [y, ← SSet.yonedaEquiv_symm_zero]
  let F := pathsFrom x
  let t := pathsFromTarget x
  have hF : R (stdSimplex.isTerminalObj₀.from F) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from F)
      (pullback.snd (LeanFormalizations.Quasicategories.arrowEndpoint Z 0) (SSet.const x))]
    exact R.of_isPullback (IsPullback.of_hasPullback _ _) (rlp_arrowEndpoint_zero Z)
  let : Fibration (arrowEndpoints Z) := fibration_arrowEndpoints Z
  let : Fibration t := kanFibration_of_pullback (pathsFrom_isPullback x)
  let : F.KanComplex := isFibrant_of_fibration t
  have hPt : R (stdSimplex.isTerminalObj₀.from pt) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from pt) (𝟙 pt)]
    exact R.id_mem _
  let s := pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z)
  let K := uncurry s
  let v := stdSimplex.isTerminalObj₀.from F ≫ a
  have hw : v ≫ p = leftCylinderEndpoint 0 F ≫ K := by
    rw [Category.assoc, ← hx, ← curry_arrowEndpoint, curry_uncurry]
    exact (pullback.condition : s ≫ LeanFormalizations.Quasicategories.arrowEndpoint Z 0 = _).symm
  have hleft : anodyneExtensions (leftCylinderEndpoint 0 F) := by
    rw [← ι₀_braiding_eq_leftCylinderEndpoint]
    exact anodyneExtensions.comp_mem _ _
      (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialCylinderEndpoint F))
      (of_isIso _ _)
  obtain ⟨L⟩ := ((hleft p ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)).sq_hasLift
    (CommSq.mk hw)).exists_lift
  let u := leftCylinderEndpoint 1 F ≫ L.l
  have hu : u ≫ p = t := by
    rw [Category.assoc, L.fac_right, ← curry_arrowEndpoint, curry_uncurry]
  have comp := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := t) (t := (SSet.const y : pt ⟶ Z)) (p' := p) (t' := q) b u (𝟙 Z)
    (by rw [Category.comp_id, hy]) (by rw [Category.comp_id, hu])
    (homotopyEquivalence_of_trivialTerminal b hPt hB) (homotopyEquivalence_of_trivialTerminal u hF hA)
    (hasSimplicialHomotopyInverse_of_isIso _)
  let : (pullback t (SSet.const y : pt ⟶ Z)).KanComplex := kanComplex_pullback t _
  let : (cylinderMappingFiber x y).KanComplex := kanComplex_pullback (arrowEndpoints Z) _
  have ht := ((kan_isHomotopyTruncated_iff_pathComplexes hk).1 hZ) x y
  have ht' := (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    (hasSimplicialHomotopyInverse_of_isIso (pathsFromTargetFiberIso x y).hom) (k - 1)).2 ht
  let : (pullback p q).KanComplex := kanComplex_pullback p q
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence comp (k - 1)).1 ht'

private theorem fibration_sectionRestriction_of_leftFibration {A B E C : SSet.{u}}
    (p : E ⟶ C) (hp : leftFibrations p) (g : B ⟶ C) (i : A ⟶ B) [Mono i] :
    Fibration (sectionSpaceRestriction i p g) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨j, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  let : (sectionSpace p (i ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  exact fibration_of_leftFibrations_of_kanComplex _
    (leftFibrations.of_isPullback h (leftFibrations_internalHomComparison hp q))

private theorem rlp_sectionRestriction_of_leftAnodyne {A B E C : SSet.{u}}
    (p : E ⟶ C) (hp : leftFibrations p) (g : B ⟶ C) (i : A ⟶ B)
    (hi : leftAnodyneExtensions i) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p g) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨j, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  exact (monomorphisms SSet.{u}).rlp.of_isPullback h
    (rlp_monomorphisms_internalHomComparison_of_leftAnodyne hi hp q)

private abbrev endpointPoint (b : Bool) : pt.{u} ⟶ endpointPair.{u} := SSet.const (ULift.up b)

private theorem discreteEndpoint_projection {T : SSet.{u}} (b : Bool) :
    discreteEndpoint b T ≫ fst endpointPair.{u} T = SSet.const (ULift.up b) :=
  CartesianMonoidalCategory.lift_fst _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pointSectionEvaluation_discrete {E C T : SSet.{u}} (p : E ⟶ C) (g : endpointPair.{u} ⟶ C)
    (h : T ⟶ sectionSpace p g) (b : Bool) :
    h ≫ pointSectionEvaluation p g (endpointPoint b) ≫ pullback.fst p (endpointPoint b ≫ g) =
      discreteEndpoint b T ≫ (sectionSpaceHomEquiv p g T h).val := by
  rw [pointSectionEvaluation_fst_eq_family, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private def endpointSectionsIso {E C : SSet.{u}} (p : E ⟶ C) (g : endpointPair.{u} ⟶ C) :
    sectionSpace p g ≅ (pullback p (endpointPoint false ≫ g) ⊗ pullback p (endpointPoint true ≫ g)) := by
  let e₀ := pointSectionEvaluation p g (endpointPoint false)
  let e₁ := pointSectionEvaluation p g (endpointPoint true)
  let A := pullback p (endpointPoint false ≫ g)
  let B := pullback p (endpointPoint true ≫ g)
  let f := fst A B ≫ pullback.fst p (endpointPoint false ≫ g)
  let k := snd A B ≫ pullback.fst p (endpointPoint true ≫ g)
  let F := assembleDiscreteEndpoints f k
  have hF : F ≫ p = fst endpointPair (A ⊗ B) ≫ g := by
    apply discreteEndpoint_hom_ext
    · rw [← Category.assoc, discreteEndpoint_assemble_false, ← Category.assoc, discreteEndpoint_projection]
      change (fst A B ≫ pullback.fst p (endpointPoint false ≫ g)) ≫ p = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change ((fst A B ≫ pullback.snd p (endpointPoint false ≫ g)) ≫
        SSet.const (ULift.up false)) ≫ g = _
      rw [SSet.comp_const]
    · rw [← Category.assoc, discreteEndpoint_assemble_true, ← Category.assoc, discreteEndpoint_projection]
      change (snd A B ≫ pullback.fst p (endpointPoint true ≫ g)) ≫ p = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change ((snd A B ≫ pullback.snd p (endpointPoint true ≫ g)) ≫
        SSet.const (ULift.up true)) ≫ g = _
      rw [SSet.comp_const]
  let r := (sectionSpaceHomEquiv p g (A ⊗ B)).symm ⟨F, hF⟩
  have hR : (sectionSpaceHomEquiv p g (A ⊗ B) r).val = F :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hr₀ : r ≫ e₀ = fst A B := by
    apply pullback.hom_ext
    · rw [Category.assoc, pointSectionEvaluation_discrete, hR]
      exact discreteEndpoint_assemble_false _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hr₁ : r ≫ e₁ = snd A B := by
    apply pullback.hom_ext
    · rw [Category.assoc, pointSectionEvaluation_discrete, hR]
      exact discreteEndpoint_assemble_true _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨lift e₀ e₁, r, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv p g (sectionSpace p g)).injective
    apply Subtype.ext
    apply discreteEndpoint_hom_ext
    · rw [← pointSectionEvaluation_discrete, ← pointSectionEvaluation_discrete, Category.id_comp]
      change ((lift e₀ e₁ ≫ r) ≫ e₀) ≫ _ = _
      rw [Category.assoc (lift e₀ e₁) r, hr₀, CartesianMonoidalCategory.lift_fst]
    · rw [← pointSectionEvaluation_discrete, ← pointSectionEvaluation_discrete, Category.id_comp]
      change ((lift e₀ e₁ ≫ r) ≫ e₁) ≫ _ = _
      rw [Category.assoc (lift e₀ e₁) r, hr₁, CartesianMonoidalCategory.lift_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hr₀, Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hr₁, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem pointSectionEvaluation_restrict {A B E C : SSet.{u}}
    (p : E ⟶ C) (g : B ⟶ C) (i : A ⟶ B) (v : pt ⟶ A) :
    sectionSpaceRestriction i p g ≫ pointSectionEvaluation p (i ≫ g) v =
      pointSectionEvaluation p g (v ≫ i) := by
  have h := sectionSpaceRestrictTo_comp p i v (rfl : i ≫ g = i ≫ g)
    (rfl : v ≫ (i ≫ g) = v ≫ (i ≫ g))
  change sectionSpaceRestriction i p g ≫ sectionSpaceRestriction v p (i ≫ g) =
    sectionSpaceRestriction (v ≫ i) p g at h
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pointSectionSpaceIso p _).hom) h)

set_option backward.isDefEq.respectTransparency false in
private theorem fibration_edgeSectionEndpoints {E C : SSet.{u}}
    (p : E ⟶ C) (hp : leftFibrations p) (g : (Δ[1] : SSet.{u}) ⟶ C) :
    Fibration (lift (pointSectionEvaluation p g (endpointPoint false ≫ endpointInclusion))
      (pointSectionEvaluation p g (endpointPoint true ≫ endpointInclusion))) := by
  let e := endpointSectionsIso p (endpointInclusion ≫ g)
  let r := sectionSpaceRestriction endpointInclusion p g
  let : Fibration r := fibration_sectionRestriction_of_leftFibration p hp g endpointInclusion
  have he : r ≫ e.hom = lift (pointSectionEvaluation p g (endpointPoint false ≫ endpointInclusion))
      (pointSectionEvaluation p g (endpointPoint true ≫ endpointInclusion)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, endpointSectionsIso, Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact pointSectionEvaluation_restrict p g endpointInclusion (endpointPoint false)
    · simp only [e, endpointSectionsIso, Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact pointSectionEvaluation_restrict p g endpointInclusion (endpointPoint true)
  rw [← he]
  infer_instance

private abbrev pairedSpanRestriction {A B X Y Z : SSet.{u}}
    (p : A ⟶ Z) (q : B ⟶ Z) (s : A ⟶ X) (t : B ⟶ Y) : pullback p q ⟶ X ⊗ Y :=
  lift (pullback.fst p q ≫ s) (pullback.snd p q ≫ t)

set_option backward.isDefEq.respectTransparency false in
private theorem fibration_pairedSpanRestriction {A B X Y Z : SSet.{u}} [Z.KanComplex]
    (p : A ⟶ Z) (q : B ⟶ Z) (s : A ⟶ X) (t : B ⟶ Y)
    [Fibration (lift s p)] [Fibration (lift t q)] :
    Fibration (pairedSpanRestriction p q s t) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro T U i hi
  constructor
  intro a b sq
  let z := a ≫ pullback.fst p q ≫ p
  let constantSq : CommSq z i (terminal.from Z) (terminal.from U) :=
    ⟨terminal.hom_ext _ _⟩
  let : constantSq.HasLift :=
    (((SSet.modelCategoryQuillen.fibration_iff (terminal.from Z)).1 inferInstance) i hi).sq_hasLift
      constantSq
  let d := constantSq.lift
  have hs : CommSq (a ≫ pullback.fst p q) i (lift s p) (lift (b ≫ fst X Y) d) := by
    constructor
    apply CartesianMonoidalCategory.hom_ext
    · have hw := congrArg (· ≫ fst X Y) sq.w
      simpa only [Category.assoc, pairedSpanRestriction, CartesianMonoidalCategory.lift_fst] using hw
    · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using constantSq.fac_left.symm
  have ht : CommSq (a ≫ pullback.snd p q) i (lift t q) (lift (b ≫ snd X Y) d) := by
    constructor
    apply CartesianMonoidalCategory.hom_ext
    · have hw := congrArg (· ≫ snd X Y) sq.w
      simp only [Category.assoc, pairedSpanRestriction, CartesianMonoidalCategory.lift_snd] at hw
      simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using hw
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      calc
        a ≫ pullback.snd p q ≫ q = z := congrArg (a ≫ ·) (pullback.condition (f := p) (g := q)).symm
        _ = i ≫ d := constantSq.fac_left.symm
  let : hs.HasLift := (((SSet.modelCategoryQuillen.fibration_iff (lift s p)).1 inferInstance) i hi).sq_hasLift hs
  let : ht.HasLift := (((SSet.modelCategoryQuillen.fibration_iff (lift t q)).1 inferInstance) i hi).sq_hasLift ht
  have hsp : hs.lift ≫ p = d := by
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using congrArg (· ≫ snd X Z) hs.fac_right
  have htq : ht.lift ≫ q = d := by
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using congrArg (· ≫ snd Y Z) ht.fac_right
  let ℓ := pullback.lift hs.lift ht.lift (hsp.trans htq.symm)
  refine ⟨⟨{ l := ℓ, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hs.fac_left]
    · rw [Category.assoc, pullback.lift_snd, ht.fac_left]
  · apply CartesianMonoidalCategory.hom_ext
    · change ℓ ≫ lift (pullback.fst p q ≫ s) (pullback.snd p q ≫ t) ≫ fst X Y = _
      rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc, pullback.lift_fst]
      simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using congrArg (· ≫ fst X Z) hs.fac_right
    · change ℓ ≫ lift (pullback.fst p q ≫ s) (pullback.snd p q ≫ t) ≫ snd X Y = _
      rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc, pullback.lift_snd]
      simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using congrArg (· ≫ fst Y Z) ht.fac_right

set_option backward.isDefEq.respectTransparency false in
private def pairedSpanRestrictionFiberIso {A B X Y Z : SSet.{u}}
    (p : A ⟶ Z) (q : B ⟶ Z) (s : A ⟶ X) (t : B ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    pullback (pullback.fst s (SSet.const x : pt ⟶ X) ≫ p)
      (pullback.fst t (SSet.const y : pt ⟶ Y) ≫ q) ≅
      pullback (pairedSpanRestriction p q s t) (SSet.const (x, y) : pt ⟶ X ⊗ Y) := by
  let a := pullback.fst s (SSet.const x : pt ⟶ X)
  let b := pullback.fst t (SSet.const y : pt ⟶ Y)
  let f := a ≫ p
  let g := b ≫ q
  let m := pullback.lift (pullback.fst f g ≫ a) (pullback.snd f g ≫ b) (by
    simp only [Category.assoc]
    exact pullback.condition)
  let d := stdSimplex.isTerminalObj₀.from (pullback f g)
  have hm₀ : m ≫ pullback.fst p q = pullback.fst f g ≫ a := pullback.lift_fst ..
  have hm₁ : m ≫ pullback.snd p q = pullback.snd f g ≫ b := pullback.lift_snd ..
  have hw : m ≫ pairedSpanRestriction p q s t = d ≫ SSet.const (x, y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, hm₀,
        Category.assoc, pullback.condition]
      simp only [SSet.comp_const, SSet.const_comp]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc, hm₁,
        Category.assoc, pullback.condition]
      simp only [SSet.comp_const, SSet.const_comp]
      rfl
  have hp : IsPullback m d (pairedSpanRestriction p q s t) (SSet.const (x, y)) := by
    apply IsPullback.mk' hw
    · intro T l r h _
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · have h' := congrArg (· ≫ pullback.fst p q) h
          simpa only [Category.assoc, hm₀] using h'
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply pullback.hom_ext
        · have h' := congrArg (· ≫ pullback.snd p q) h
          simpa only [Category.assoc, hm₁] using h'
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro T l r h
      have h₀ : (l ≫ pullback.fst p q) ≫ s = r ≫ SSet.const x := by
        have h' := congrArg (· ≫ fst X Y) h
        simp only [Category.assoc, pairedSpanRestriction, CartesianMonoidalCategory.lift_fst, SSet.comp_const, SSet.const_comp] at h'
        rw [SSet.comp_const]
        exact h'
      have h₁ : (l ≫ pullback.snd p q) ≫ t = r ≫ SSet.const y := by
        have h' := congrArg (· ≫ snd X Y) h
        simp only [Category.assoc, pairedSpanRestriction, CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.const_comp] at h'
        rw [SSet.comp_const]
        exact h'
      let l₀ := pullback.lift (l ≫ pullback.fst p q) r h₀
      let l₁ := pullback.lift (l ≫ pullback.snd p q) r h₁
      have hc : l₀ ≫ f = l₁ ≫ g := by
        change l₀ ≫ a ≫ p = l₁ ≫ b ≫ q
        rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
        simpa only [Category.assoc] using congrArg (l ≫ ·) (pullback.condition (f := p) (g := q))
      let k := pullback.lift l₀ l₁ hc
      refine ⟨k, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      apply pullback.hom_ext
      · rw [Category.assoc, hm₀, pullback.lift_fst_assoc, pullback.lift_fst]
      · rw [Category.assoc, hm₁, pullback.lift_snd_assoc, pullback.lift_fst]
  exact hp.isoPullback

/-- The two initial evaluations on an edge cospan of left-fibration
sections are one degree more truncated than the common target fibre. -/
private theorem isTruncatedKanMap_pairedSpanRestriction {A B X Y Z : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (p : A ⟶ Z) (q : B ⟶ Z) (s : A ⟶ X) (t : B ⟶ Y)
    [Fibration p] [Fibration (lift s p)] [Fibration (lift t q)]
    (hs : (monomorphisms SSet.{u}).rlp s) (ht : (monomorphisms SSet.{u}).rlp t)
    {k : ℤ} (hk : -1 ≤ k) (hZ : IsHomotopyTruncated k Z) :
    IsTruncatedKanMap (k - 1) (pairedSpanRestriction p q s t) := by
  let : (X ⊗ Y).KanComplex := kanComplex_product X Y
  let : (pullback p q).KanComplex := kanComplex_pullback p q
  let : Fibration (pairedSpanRestriction p q s t) := fibration_pairedSpanRestriction p q s t
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  apply (isTruncatedKanMap_iff_of_fibration _ _).2
  rintro ⟨x, y⟩
  let u := pullback.fst s (SSet.const x : pt ⟶ X) ≫ p
  let v := pullback.fst t (SSet.const y : pt ⟶ Y) ≫ q
  let : Fibration u := kanFibration_of_pullback (fixedSource_isPullback s p x)
  let : Fibration v := kanFibration_of_pullback (fixedSource_isPullback t q y)
  let : (pullback s (SSet.const x : pt ⟶ X)).KanComplex := isFibrant_of_fibration u
  let : (pullback t (SSet.const y : pt ⟶ Y)).KanComplex := isFibrant_of_fibration v
  let : (pullback u v).KanComplex := kanComplex_pullback u v
  let : (pullback (pairedSpanRestriction p q s t) (SSet.const (x, y) : pt ⟶ X ⊗ Y)).KanComplex :=
    kanComplex_pullback (pairedSpanRestriction p q s t) _
  have hS := (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback s (SSet.const x : pt ⟶ X)) hs
  have hT := (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback t (SSet.const y : pt ⟶ Y)) ht
  have hS' : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (pullback s (SSet.const x : pt ⟶ X))) :=
    by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
        (pullback.snd s (SSet.const x : pt ⟶ X))]
      exact hS
  have hT' : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (pullback t (SSet.const y : pt ⟶ Y))) :=
    by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
        (pullback.snd t (SSet.const y : pt ⟶ Y))]
      exact hT
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    (hasSimplicialHomotopyInverse_of_isIso (pairedSpanRestrictionFiberIso p q s t x y).hom) _).1
      (isHomotopyTruncated_pullback_of_trivialTerminal u v hS' hT' hk hZ)

private abbrev firstEndpoint : pt.{u} ⟶ (Δ[1] : SSet.{u}) := endpointPoint false ≫ endpointInclusion
private abbrev lastEndpoint : pt.{u} ⟶ (Δ[1] : SSet.{u}) := endpointPoint true ≫ endpointInclusion

private theorem firstEndpoint_eq : firstEndpoint.{u} = stdSimplex.δ (1 : Fin 2) := by
  rw [stdSimplex.δ_one_eq_const, firstEndpoint, SSet.const_comp]
  rfl

private theorem lastEndpoint_eq : lastEndpoint.{u} = stdSimplex.δ (0 : Fin 2) := by
  rw [stdSimplex.δ_zero_eq_const, lastEndpoint, SSet.const_comp]
  rfl

private abbrev cospan : SSet.{u} := Λ[2, 2]

private abbrev cospanLeft : (Δ[1] : SSet.{u}) ⟶ cospan.{u} := SSet.horn₂₂.ι₀₂
private abbrev cospanRight : (Δ[1] : SSet.{u}) ⟶ cospan.{u} := SSet.horn₂₂.ι₁₂

private theorem cospan_isPushout :
    IsPushout lastEndpoint.{u} lastEndpoint.{u} cospanLeft.{u} cospanRight.{u} := by
  rw [lastEndpoint_eq]
  exact SSet.horn₂₂.isPushout

/-- The source vertex of the chosen leg of the degree-one augmentation cospan. -/
abbrev effectiveGroupoidCospanSource (b : Bool) : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] :=
  ((SSet.const (ULift.up false) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫ endpointInclusion) ≫
    if b then SSet.horn₂₂.ι₁₂ else SSet.horn₂₂.ι₀₂

private abbrev cospanVertex := effectiveGroupoidCospanSource.{u}

private abbrev cospanApex : pt.{u} ⟶ cospan.{u} := lastEndpoint ≫ cospanLeft

private abbrev inputEval {E C : SSet.{u}} (p : E ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ C) :=
  pointSectionEvaluation p g firstEndpoint

private abbrev outputEval {E C : SSet.{u}} (p : E ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ C) :=
  pointSectionEvaluation p g lastEndpoint

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_inputEval {E C : SSet.{u}} (p : E ⟶ C) (hp : leftFibrations p)
    (g : (Δ[1] : SSet.{u}) ⟶ C) : (monomorphisms SSet.{u}).rlp (inputEval p g) := by
  apply rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp
  rw [firstEndpoint_eq]
  exact leftAnodyneExtensions_initialEndpoint

set_option backward.isDefEq.respectTransparency false in
private theorem fibration_outputEval {E C : SSet.{u}} (p : E ⟶ C) (hp : leftFibrations p)
    (g : (Δ[1] : SSet.{u}) ⟶ C) : Fibration (outputEval p g) := by
  let : Mono lastEndpoint.{u} := by
    rw [lastEndpoint_eq]
    infer_instance
  let : Fibration (sectionSpaceRestriction lastEndpoint p g) := fibration_sectionRestriction_of_leftFibration p hp g _
  change Fibration (sectionSpaceRestriction lastEndpoint p g ≫ (pointSectionSpaceIso p _).hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem cospanSections_isPullback {E C : SSet.{u}} (p : E ⟶ C) (g : cospan.{u} ⟶ C) :
    IsPullback (sectionSpaceRestriction cospanLeft p g) (sectionSpaceRestriction cospanRight p g)
      (outputEval p (cospanLeft ≫ g)) (outputEval p (cospanRight ≫ g)) := by
  have h := isPullback_sectionSpaceRestriction_of_isPushout cospan_isPushout p g
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (pointSectionSpaceIso p (cospanApex ≫ g)) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [pointSectionEvaluation]; rfl
  · simp [pointSectionEvaluation]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedKanMap_iff_precomp_equivalence {X X' Y : SSet.{u}}
    [X.KanComplex] [X'.KanComplex] [Y.KanComplex]
    (k : ℤ) (e : X ⟶ X') (h : HasSimplicialHomotopyInverse e) (f : X' ⟶ Y) :
    IsTruncatedKanMap k (e ≫ f) ↔ IsTruncatedKanMap k f :=
  isTruncatedKanMap_iff_of_homotopySquare (a := e) (b := 𝟙 _) h
    (hasSimplicialHomotopyInverse_of_isIso _)
    ⟨by rw [Category.comp_id]; exact homotopyRefl _⟩ k

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedKanMap_cospanSections {E C : SSet.{u}} (p : E ⟶ C)
    (hp : leftFibrations p) (g : cospan.{u} ⟶ C) {k : ℤ} (hk : -1 ≤ k)
    (hg : IsHomotopyTruncated k (pullback p (cospanApex ≫ g))) :
    IsTruncatedKanMap (k - 1)
      (lift (pointSectionEvaluation p g (cospanVertex false))
        (pointSectionEvaluation p g (cospanVertex true))) := by
  let g₀ := cospanLeft ≫ g
  let g₁ := cospanRight ≫ g
  let X := pullback p (firstEndpoint ≫ g₀)
  let Y := pullback p (firstEndpoint ≫ g₁)
  let Z := pullback p (lastEndpoint ≫ g₀)
  let E₀ := sectionSpace p g₀
  let E₁ := sectionSpace p g₁
  let p₀ := outputEval p g₀
  let p₁ := outputEval p g₁
  let s₀ := inputEval p g₀
  let s₁ := inputEval p g₁
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  let : X.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : Y.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : Z.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : E₀.KanComplex := kanComplex_sectionSpace_left hp _
  let : E₁.KanComplex := kanComplex_sectionSpace_left hp _
  let : (X ⊗ Y).KanComplex := kanComplex_product X Y
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_left hp _
  let : Fibration p₀ := fibration_outputEval p hp _
  let : Fibration (lift s₀ p₀) := fibration_edgeSectionEndpoints p hp _
  let : Fibration (lift s₁ p₁) := fibration_edgeSectionEndpoints p hp _
  let : (pullback p₀ p₁).KanComplex := kanComplex_pullback p₀ p₁
  let v := pairedSpanRestriction p₀ p₁ s₀ s₁
  have hv : IsTruncatedKanMap (k - 1) v :=
    isTruncatedKanMap_pairedSpanRestriction p₀ p₁ s₀ s₁ (rlp_inputEval p hp g₀)
      (rlp_inputEval p hp g₁) hk hg
  have pb := cospanSections_isPullback p g
  have he : pb.isoPullback.hom ≫ v =
      lift (pointSectionEvaluation p g (cospanVertex false)) (pointSectionEvaluation p g (cospanVertex true)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, v, pairedSpanRestriction, CartesianMonoidalCategory.lift_fst]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s₀) pb.isoPullback_hom_fst).trans
          ((pointSectionEvaluation_restrict p g cospanLeft firstEndpoint).trans
            (CartesianMonoidalCategory.lift_fst _ _).symm))
    · simp only [Category.assoc, v, pairedSpanRestriction, CartesianMonoidalCategory.lift_snd]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s₁) pb.isoPullback_hom_snd).trans
          ((pointSectionEvaluation_restrict p g cospanRight firstEndpoint).trans
            (CartesianMonoidalCategory.lift_snd _ _).symm))
  rw [← he]
  exact (isTruncatedKanMap_iff_precomp_equivalence _ _ (hasSimplicialHomotopyInverse_of_isIso _) v).2 hv

/-- The literal cospan horn compared to the cospan in the Čech square index. -/
def groupoidCospanIso :
    (Λ[2, 2] : SSet.{u}) ≅ nerve SimplicialObjectRestriction.FaceCospan.{u} := by
  let a : (nerve SimplicialObjectRestriction.FaceCospan.{u}).op ≅ (Λ[2, 0] : SSet.{u}) :=
    (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).symm ≪≫
      nerveFunctor.mapIso faceCospanOpIsoSpanIdx ≪≫ nerveSpanIsoHorn20
  exact ((opFunctorCompOpFunctorIso.app _).symm ≪≫ opFunctor.mapIso a ≪≫ horn20OpIsoHorn22).symm

/-- The original degree-one augmentation square with its base presented by the
literal cospan horn. -/
def effectiveGroupoidCospanCone {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ C :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫ augmentationPullbackSquare V

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem effectiveGroupoidCospanCone_apex {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ effectiveGroupoidCospanCone V =
      SSet.const (V.app (op ⦋0⦌) (augmentedSimplexVertex 1)) := by
  rw [effectiveGroupoidCospanCone, ← Category.assoc, simplicialJoinInl_naturality,
    Category.id_comp, augmentationPullbackSquare, ← Category.assoc, augmentationPullbackSquareIndex_inl,
    SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem cospanSource_to_augmentedVertex {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (b : Bool) :
    (effectiveGroupoidCospanSource b ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) ≫
      effectiveGroupoidCospanCone V = SSet.const (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)) := by
  have hbase : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      effectiveGroupoidCospanCone V = groupoidCospanIso.hom ≫ nerveMap augmentationCospanFunctor ≫ V := by
    rw [effectiveGroupoidCospanCone, ← Category.assoc, simplicialJoinInr_naturality]
    simp only [augmentationPullbackSquare, Category.assoc]
    exact congrArg (groupoidCospanIso.hom ≫ ·) ((reassoc_of% augmentationPullbackSquareIndex_inr) V)
  change (effectiveGroupoidCospanSource b ≫ simplicialJoinInr pt (Λ[2, 2] : SSet.{u})) ≫
    effectiveGroupoidCospanCone V = _
  rw [Category.assoc, hbase]
  have h : effectiveGroupoidCospanSource b ≫ groupoidCospanIso.hom ≫ nerveMap augmentationCospanFunctor =
      SSet.const (augmentedSimplexVertex 0) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply ComposableArrows.ext₀
    cases b <;> with_unfolding_all rfl
  calc
    _ = (effectiveGroupoidCospanSource b ≫ groupoidCospanIso.hom ≫
        nerveMap augmentationCospanFunctor) ≫ V := by simp only [Category.assoc]
    _ = _ := by
      rw [h, SSet.const_comp]
      rfl

/-- Each specified source vertex of the augmentation cospan is exactly degree zero
of the original augmented simplicial object. -/
theorem effectiveGroupoidCospanCone_baseVertex {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (b : Bool) :
    (effectiveGroupoidCospanSource b ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) ≫
      effectiveGroupoidCospanCone V = SSet.const (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)) :=
  cospanSource_to_augmentedVertex V b

private theorem isLimitDiagram_effectiveGroupoidCospanCone {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) (h : IsCechNerve V) :
    IsLimitDiagram (effectiveGroupoidCospanCone V) :=
  (isLimitDiagram_iff_of_iso groupoidCospanIso _).1 ((isCechNerve_iff V).1 h).2

private abbrev representableLeftFibration {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : pt ⟶ C)

private theorem representableLeftFibration_leftFibrations {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    leftFibrations (representableLeftFibration x) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private theorem truncation_representableFiber_iff {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    (v : pt ⟶ C) (k : ℤ) :
    IsHomotopyTruncated k (pullback (representableLeftFibration x) v) ↔
      IsHomotopyTruncated k (HigherToposTheory.rightMappingSpace x (SSet.yonedaEquiv v)) := by
  let y := SSet.yonedaEquiv v
  have hv : v = SSet.const y := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact (SSet.yonedaEquiv.symm_apply_apply v).symm
  change _ ↔ IsHomotopyTruncated k (HigherToposTheory.rightMappingSpace x y)
  rw [hv]
  let e := simplicialUndercategoryPointFiberIsoLeftMappingSpace x y
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  let : (pullback (representableLeftFibration x) (SSet.const y : pt ⟶ C)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (representableLeftFibration_leftFibrations x) _
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_of_isIso e.hom) k).trans
    ((isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
        (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y) k).trans
      (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber k x y).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The two face maps of the original augmentation square on the representable
test at x. Sections over the cone model maps to its apex, by the left-anodyne
inclusion of that apex. The two outputs are the strict representable fibers at
the two copies of the degree-zero object. -/
def effectiveGroupoidMatchingMap {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) (x : C _⦋0⦌) :
    let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    let c := effectiveGroupoidCospanCone V
    let v₀ := effectiveGroupoidCospanSource false ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})
    let v₁ := effectiveGroupoidCospanSource true ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})
    sectionSpace p c ⟶ pullback p (v₀ ≫ c) ⊗ pullback p (v₁ ≫ c) :=
  lift (pointSectionEvaluation _ _ _) (pointSectionEvaluation _ _ _)

/-- The actual degree-one matching map is tested on every representable. This
form makes sense in a quasicategory without binary products. The exponent
n minus two is the index in HTT Definition 6.4.3.1. -/
@[expose] def EffectiveGroupoidsAreNEfficient (C : SSet.{u}) (n : ℕ) : Prop :=
  ∀ V : AugmentedSimplicialObjectIn C, IsGeometricRealization V.forget V → IsCechNerve V →
    ∀ x : C _⦋0⦌, IsTruncatedKanMap ((n : ℤ) - 2) (effectiveGroupoidMatchingMap V x)

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedKanMap_effectiveGroupoidMatchingMap {C : SSet.{u}} [C.Quasicategory]
    {n : ℕ} (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1)
      (HigherToposTheory.rightMappingSpace x y))
    (V : AugmentedSimplicialObjectIn C) (hCech : IsCechNerve V) (x : C _⦋0⦌) :
    IsTruncatedKanMap ((n : ℤ) - 2) (effectiveGroupoidMatchingMap V x) := by
  let c := effectiveGroupoidCospanCone V
  let i := simplicialLeftConeDiagram.app cospan.{u}
  let p := representableLeftFibration x
  let g := i ≫ c
  let X := pullback p (cospanVertex false ≫ g)
  let Y := pullback p (cospanVertex true ≫ g)
  let hp := representableLeftFibration_leftFibrations x
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  let : (sectionSpace p c).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_left hp _
  let : X.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : Y.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : (X ⊗ Y).KanComplex := kanComplex_product X Y
  let r := sectionSpaceRestriction i p c
  have hr : HasSimplicialHomotopyInverse r :=
    (isLimitDiagram_iff_representableSectionRestriction c).1
      (isLimitDiagram_effectiveGroupoidCospanCone V hCech) x
  let q := lift (pointSectionEvaluation p g (cospanVertex false))
    (pointSectionEvaluation p g (cospanVertex true))
  have hEq : r ≫ q = effectiveGroupoidMatchingMap V x := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [q, effectiveGroupoidMatchingMap, Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact pointSectionEvaluation_restrict p c i (cospanVertex false)
    · simp only [q, effectiveGroupoidMatchingMap, Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact pointSectionEvaluation_restrict p c i (cospanVertex true)
  rw [← hEq]
  apply (isTruncatedKanMap_iff_precomp_equivalence _ r hr q).2
  have hZ := (truncation_representableFiber_iff x (cospanApex ≫ g) _).2 (h x _)
  have hq := isTruncatedKanMap_cospanSections p hp g (by omega : -1 ≤ (n : ℤ) - 1) hZ
  rwa [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by omega] at hq

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedKanMap_diagonal_iff {X : SSet.{u}} [X.KanComplex] {k : ℤ} (hk : -1 ≤ k) :
    IsTruncatedKanMap (k - 1) (lift (𝟙 X) (𝟙 X)) ↔ IsHomotopyTruncated k X := by
  let F := (ihom (Δ[1] : SSet.{u})).obj X
  let c : X ⟶ F := curry (snd (Δ[1] : SSet.{u}) X)
  let e := LeanFormalizations.Quasicategories.arrowEndpoint X 0
  have he : c ≫ e = 𝟙 X := by
    rw [curry_arrowEndpoint, leftCylinderEndpoint, CartesianMonoidalCategory.lift_snd]
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hc : HasSimplicialHomotopyInverse c := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan c).1
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map c).1
    apply W.of_postcomp c e
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ rlp_arrowEndpoint_zero X))
    rw [he]
    exact W.id_mem _
  have hd : c ≫ arrowEndpoints X = lift (𝟙 X) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst, he]
    · rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        curry_arrowEndpoint, leftCylinderEndpoint, CartesianMonoidalCategory.lift_snd]
  let : (X ⊗ X).KanComplex := kanComplex_product X X
  let : Fibration (arrowEndpoints X) := fibration_arrowEndpoints X
  rw [← hd, isTruncatedKanMap_iff_precomp_equivalence _ c hc, isTruncatedKanMap_iff_of_fibration,
    kan_isHomotopyTruncated_iff_pathComplexes hk]
  exact ⟨fun h x y ↦ h (x, y), fun h ⟨x, y⟩ ↦ h x y⟩

set_option backward.isDefEq.respectTransparency false in
private def constantSectionEndpointHomotopy {K E C : SSet.{u}} (p : E ⟶ C)
    (x : C _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    SSet.Homotopy
      (pointSectionEvaluation p (SSet.const x : K ⟶ C) (stdSimplex.δ (1 : Fin 2) ≫ e))
      (pointSectionEvaluation p (SSet.const x : K ⟶ C) (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
  let g := (SSet.const x : K ⟶ C)
  let U := sectionSpace p g
  let F := (sectionSpaceHomEquiv p g U (𝟙 U)).val
  let L := (β_ U (Δ[1] : SSet.{u})).hom ≫ e ▷ U ≫ F
  have hL : L ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const x := by
    have hw : F ≫ p = fst K U ≫ g := (sectionSpaceHomEquiv p g U (𝟙 U)).property
    simp only [L, Category.assoc, hw, g, SSet.comp_const]
  let l := pullback.lift L (stdSimplex.isTerminalObj₀.from _) hL
  have hh₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 U) ≫ stdSimplex.δ (1 : Fin 2) ▷ U =
      leftCylinderEndpoint 0 U := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
  have hh₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 U) ≫ stdSimplex.δ (0 : Fin 2) ▷ U =
      leftCylinderEndpoint 1 U := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
  refine simplicialHomotopyOfCylinder l ?_ ?_
  · apply pullback.hom_ext
    · change ι₀ ≫ l ≫ pullback.fst p (SSet.const x : pt ⟶ C) =
        pointSectionEvaluation p g (stdSimplex.δ (1 : Fin 2) ≫ e) ≫ pullback.fst p _
      have hl : l ≫ pullback.fst p (SSet.const x : pt ⟶ C) = L := pullback.lift_fst ..
      rw [hl]
      dsimp only [L]
      rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← hh₀, Category.assoc]
      have h := pointSectionEvaluation_fst_eq_family p g (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 U)
      simpa only [Category.id_comp, comp_whiskerRight, Category.assoc, F] using h.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · change ι₁ ≫ l ≫ pullback.fst p (SSet.const x : pt ⟶ C) =
        pointSectionEvaluation p g (stdSimplex.δ (0 : Fin 2) ≫ e) ≫ pullback.fst p _
      have hl : l ≫ pullback.fst p (SSet.const x : pt ⟶ C) = L := pullback.lift_fst ..
      rw [hl]
      dsimp only [L]
      rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← hh₁, Category.assoc]
      have h := pointSectionEvaluation_fst_eq_family p g (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 U)
      simpa only [Category.id_comp, comp_whiskerRight, Category.assoc, F] using h.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev cospanConeFace (b : Bool) : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone cospan.{u} :=
  (simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 pt ×ₘ cospanVertex b)

set_option backward.isDefEq.respectTransparency false in
private theorem cospanConeFace_source (b : Bool) :
    stdSimplex.δ (1 : Fin 2) ≫ cospanConeFace.{u} b = simplicialJoinInl pt cospan := by
  rw [cospanConeFace, ← Category.assoc]
  have h : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl pt pt :=
    ((Iso.eq_comp_inv (simplicialJoinStdIso.{u} 0 0)).2
      ((simplicialJoinStdIso_inl 0 0).trans
        (congrArg stdSimplex.map (by decide :
          AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2))))).symm
  rw [h, simplicialJoinInl_naturality, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cospanConeFace_target (b : Bool) :
    stdSimplex.δ (0 : Fin 2) ≫ cospanConeFace.{u} b = cospanVertex b ≫ simplicialLeftConeDiagram.app cospan := by
  rw [cospanConeFace, ← Category.assoc]
  have h : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr pt pt :=
    ((Iso.eq_comp_inv (simplicialJoinStdIso.{u} 0 0)).2
      ((simplicialJoinStdIso_inr 0 0).trans
        (congrArg stdSimplex.map (by decide :
          AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2))))).symm
  rw [h, simplicialJoinInr_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isHomotopyTruncated_of_constantMatchingMap {E C : SSet.{u}}
    (p : E ⟶ C) (hp : leftFibrations p) (x : C _⦋0⦌)
    {k : ℤ} (hk : -1 ≤ k)
    (h : IsTruncatedKanMap (k - 1)
      (lift (pointSectionEvaluation p (SSet.const x : simplicialLeftCone cospan ⟶ C)
        (cospanVertex false ≫ simplicialLeftConeDiagram.app cospan))
        (pointSectionEvaluation p (SSet.const x : simplicialLeftCone cospan ⟶ C)
          (cospanVertex true ≫ simplicialLeftConeDiagram.app cospan)))) :
    IsHomotopyTruncated k (pullback p (SSet.const x : pt ⟶ C)) := by
  let c := (SSet.const x : simplicialLeftCone cospan ⟶ C)
  let U := sectionSpace p c
  let X := pullback p (SSet.const x : pt ⟶ C)
  let a : U ⟶ X := pointSectionEvaluation p c (simplicialJoinInl pt cospan)
  let s : Bool → (U ⟶ X) := fun b ↦
    pointSectionEvaluation p c (cospanVertex b ≫ simplicialLeftConeDiagram.app cospan)
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  let : X.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : (X ⊗ X).KanComplex := kanComplex_product X X
  let : U.KanComplex := kanComplex_sectionSpace_left hp _
  have ha := hasSimplicialHomotopyInverse_of_rlp_monomorphisms a
    (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp c _
      (leftAnodyneExtensions_simplicialJoinInl_point cospan))
  have H (b : Bool) : SSet.Homotopy a (s b) := by
    have h₀ : (pointSectionEvaluation p c (stdSimplex.δ (1 : Fin 2) ≫ cospanConeFace b) : U ⟶ X) = a := by
      unfold a
      congr 1
      exact cospanConeFace_source b
    have h₁ : (pointSectionEvaluation p c (stdSimplex.δ (0 : Fin 2) ≫ cospanConeFace b) : U ⟶ X) = s b := by
      dsimp only [s]
      congr 1
      exact cospanConeFace_target b
    exact h₀ ▸ h₁ ▸ constantSectionEndpointHomotopy p x (cospanConeFace b)
  have hH : SSet.Homotopy (a ≫ lift (𝟙 X) (𝟙 X)) (lift (s false) (s true)) :=
    simplicialHomotopyOfCylinder (lift (H false).h (H true).h)
      (by apply CartesianMonoidalCategory.hom_ext <;> simp)
      (by apply CartesianMonoidalCategory.hom_ext <;> simp)
  have hδ := (isTruncatedKanMap_iff_of_homotopy ⟨hH⟩ _).2 h
  exact (isTruncatedKanMap_diagonal_iff hk).1
    ((isTruncatedKanMap_iff_precomp_equivalence _ a ha _).1 hδ)

set_option backward.isDefEq.respectTransparency false in
private theorem constant_isGeometricRealization {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) :
    IsGeometricRealization (SSet.const y : SimplicialObjectIn C)
      (SSet.const y : AugmentedSimplicialObjectIn C) := by
  refine ⟨by rw [AugmentedSimplicialObjectIn.forget_eq, SSet.comp_const], ?_⟩
  have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun z ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj z.unop))).op)
      (fun _ f ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hWCNerve : IsWeaklyContractible (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    isWeaklyContractible_nerve_of_isInitial hInit
  have hWC : IsWeaklyContractible (simplexCategoryNerve.{u}).op :=
    (isWeaklyContractible_iff_of_iso (nerveOpIso (AsSmall.{u} SimplexCategory)).symm).2 hWCNerve
  rw [augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const]
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
    (SSet.const y) (fun e ↦ isIso_homMk_const_edge y e)
    (SSet.const y) (SSet.comp_const _ _)).2 (fun e ↦ isIso_homMk_const_edge y e)

private def coneMatchingMap {E C : SSet.{u}} (p : E ⟶ C) (c : simplicialLeftCone cospan.{u} ⟶ C) :
    sectionSpace p c ⟶
      pullback p ((cospanVertex false ≫ simplicialLeftConeDiagram.app cospan) ≫ c) ⊗
      pullback p ((cospanVertex true ≫ simplicialLeftConeDiagram.app cospan) ≫ c) :=
  lift (pointSectionEvaluation p c (cospanVertex false ≫ simplicialLeftConeDiagram.app cospan))
    (pointSectionEvaluation p c (cospanVertex true ≫ simplicialLeftConeDiagram.app cospan))

set_option backward.isDefEq.respectTransparency false in
private theorem truncation_of_effectiveGroupoidsAreNEfficient {C : SSet.{u}} [C.Quasicategory]
    {n : ℕ} (h : EffectiveGroupoidsAreNEfficient C n) (x y : C _⦋0⦌) :
    IsHomotopyTruncated ((n : ℤ) - 1) (HigherToposTheory.rightMappingSpace x y) := by
  let V : AugmentedSimplicialObjectIn C := SSet.const y
  have hV : V.forget = SSet.const y := by
    rw [AugmentedSimplicialObjectIn.forget_eq, show V = SSet.const y from rfl, SSet.comp_const]
  have h' := h V (hV.symm ▸ constant_isGeometricRealization y) (isCechNerve_const y) x
  have hcone : effectiveGroupoidCospanCone V = SSet.const y := by
    rw [effectiveGroupoidCospanCone, augmentationPullbackSquare, show V = SSet.const y from rfl,
      SSet.comp_const, SSet.comp_const]
  let p := representableLeftFibration x
  change IsTruncatedKanMap ((n : ℤ) - 2) (coneMatchingMap p (effectiveGroupoidCospanCone V)) at h'
  rw [hcone] at h'
  have h'' : IsTruncatedKanMap ((n : ℤ) - 1 - 1)
      (coneMatchingMap p (SSet.const y)) := by simpa only [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by omega] using h'
  have hy := isHomotopyTruncated_of_constantMatchingMap p (representableLeftFibration_leftFibrations x)
    y (by omega : -1 ≤ (n : ℤ) - 1) h''
  have hc := (truncation_representableFiber_iff x (SSet.const y) _).1 hy
  simpa only [SSet.yonedaEquiv_const] using hc

/-- **HTT Proposition 6.4.3.4.** A quasicategory is equivalent to an n-category
if and only if every effective groupoid has an (n−2)-truncated degree-one
matching map on all representable mapping spaces. -/
theorem categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) :
    (∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ↔
      EffectiveGroupoidsAreNEfficient C n := by
  have hT : (∃ (D : SSet.{u}) (f : D ⟶ C),
      IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ↔
      ∀ x y : C _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1)
        (HigherToposTheory.rightMappingSpace x y) :=
    (tfae_categoricalEquivalence_isNCategory (C := C) (by omega : -1 ≤ (n : ℤ))).out 2 3
  exact hT.trans ⟨fun h V _ hCech ↦ isTruncatedKanMap_effectiveGroupoidMatchingMap h V hCech,
    truncation_of_effectiveGroupoidsAreNEfficient⟩

/-- The extended index uses the printed convention that every groupoid is
infinity-efficient. -/
@[expose] def EffectiveGroupoidsAreEfficient (C : SSet.{u}) (n : WithTop ℕ) : Prop :=
  WithTop.recTopCoe True (EffectiveGroupoidsAreNEfficient C) n

/-- The n-category recognition criterion also uses the infinity convention:
an infinity-category is any quasicategory. -/
theorem effectiveGroupoidsAreEfficient_iff {C : SSet.{u}} [C.Quasicategory] (n : WithTop ℕ) :
    EffectiveGroupoidsAreEfficient C n ↔
      WithTop.recTopCoe True (fun j ↦ ∃ (D : SSet.{u}) (f : D ⟶ C),
        IsNCategory (j : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) n := by
  cases n using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe n => exact (categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient n).symm

/-- The strict representable fiber over degree zero of the actual augmented
groupoid. -/
abbrev effectiveGroupoidDegreeZeroFiber {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) (x : C _⦋0⦌) : SSet.{u} :=
  pullback (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (SSet.const (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)) : (Δ[0] : SSet.{u}) ⟶ C)

/-- The two-face map with each original face target identified with the
strict fiber at degree zero. -/
def effectiveGroupoidMatchingMapAtDegreeZero {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) (x : C _⦋0⦌) :
    sectionSpace (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (effectiveGroupoidCospanCone V) ⟶
        effectiveGroupoidDegreeZeroFiber V x ⊗ effectiveGroupoidDegreeZeroFiber V x :=
  effectiveGroupoidMatchingMap V x ≫
    (eqToIso (congrArg (pullback (representableLeftFibration x) ·)
      (effectiveGroupoidCospanCone_baseVertex V false)) ⊗ᵢ
      eqToIso (congrArg (pullback (representableLeftFibration x) ·)
        (effectiveGroupoidCospanCone_baseVertex V true))).hom

private theorem isTruncatedKanMap_iff_postcomp_equivalence {X Y Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Y'.KanComplex]
    (k : ℤ) (f : X ⟶ Y) (e : Y ⟶ Y') (h : HasSimplicialHomotopyInverse e) :
    IsTruncatedKanMap k f ↔ IsTruncatedKanMap k (f ≫ e) :=
  isTruncatedKanMap_iff_of_homotopySquare (a := 𝟙 _) (b := e)
    (hasSimplicialHomotopyInverse_of_isIso _) h
    ⟨by rw [Category.id_comp]; exact homotopyRefl _⟩ k

/-- The actual projections associated to a supplied binary-product cone on
the two copies of the degree-zero object. -/
def effectiveGroupoidProductSectionCoordinates {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) (x : C _⦋0⦌)
    (Q : simplicialLeftCone endpointPair.{u} ⟶ C)
    (hQ : simplicialLeftConeDiagram.app endpointPair ≫ Q =
      SSet.const (V.app (op ⦋0⦌) (augmentedSimplexVertex 0))) :
    sectionSpace (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) Q ⟶
      effectiveGroupoidDegreeZeroFiber V x ⊗ effectiveGroupoidDegreeZeroFiber V x :=
  sectionSpaceRestrictTo (representableLeftFibration x) (simplicialLeftConeDiagram.app _) hQ ≫
    (endpointSectionsIso (representableLeftFibration x) _).hom

set_option backward.isDefEq.respectTransparency false in
/-- When the binary product is represented by the supplied limit cone, the
original matching map lifts to its representable section model. The lift has
both original face maps as its projections, and evaluation at the product
vertex gives the same truncation condition as the original map. -/
theorem exists_effectiveGroupoidMatchingMap_into_product {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) (x : C _⦋0⦌)
    (Q : simplicialLeftCone endpointPair.{u} ⟶ C)
    (hQ : simplicialLeftConeDiagram.app endpointPair ≫ Q =
      SSet.const (V.app (op ⦋0⦌) (augmentedSimplexVertex 0)))
    (hLim : IsLimitDiagram Q) :
    ∃ m : sectionSpace (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
        (effectiveGroupoidCospanCone V) ⟶
          sectionSpace (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) Q,
      m ≫ effectiveGroupoidProductSectionCoordinates V x Q hQ =
        effectiveGroupoidMatchingMapAtDegreeZero V x ∧
      ∀ k : ℤ, IsTruncatedKanMap k (effectiveGroupoidMatchingMap V x) ↔
        IsTruncatedKanMap k (m ≫ pointSectionEvaluation
          (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
          Q (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair)) := by
  let p := representableLeftFibration x
  let hp := representableLeftFibration_leftFibrations x
  let i := simplicialLeftConeDiagram.app endpointPair.{u}
  let r := sectionSpaceRestriction i p Q
  have hR := (isLimitDiagram_iff_representableSectionRestriction Q).1 hLim x
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{u}) endpointPair
  let : Fibration r := fibration_sectionRestriction_of_leftFibration p hp Q i
  have hrt : (monomorphisms SSet.{u}).rlp r := by
    let : (sectionSpace p Q).KanComplex := kanComplex_sectionSpace_left hp _
    let : (sectionSpace p (i ≫ Q)).KanComplex := kanComplex_sectionSpace_left hp _
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration r).2
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hR)
  let e := effectiveGroupoidProductSectionCoordinates V x Q hQ
  have ht : (monomorphisms SSet.{u}).rlp e := by
    dsimp only [e, effectiveGroupoidProductSectionCoordinates]
    rw [sectionSpaceRestrictTo_eq, Category.assoc]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hrt
      ((monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ _) (rlp_of_isIso _ _))
  obtain ⟨b, hb⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ ht)
  let m := effectiveGroupoidMatchingMapAtDegreeZero V x ≫ b
  have hm : m ≫ e = effectiveGroupoidMatchingMapAtDegreeZero V x := by
    dsimp only [m]
    rw [Category.assoc, hb, Category.comp_id]
  refine ⟨m, hm, fun k ↦ ?_⟩
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  let : (sectionSpace p (effectiveGroupoidCospanCone V)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p Q).KanComplex := kanComplex_sectionSpace_left hp _
  let : (effectiveGroupoidDegreeZeroFiber V x).KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : (effectiveGroupoidDegreeZeroFiber V x ⊗ effectiveGroupoidDegreeZeroFiber V x).KanComplex :=
    kanComplex_product _ _
  let : (pullback p (simplicialJoinInl pt endpointPair ≫ Q)).KanComplex :=
    kanComplex_pullback_of_leftFibrations p hp _
  let : (pullback p ((effectiveGroupoidCospanSource false ≫ simplicialLeftConeDiagram.app cospan) ≫
      effectiveGroupoidCospanCone V)).KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : (pullback p ((effectiveGroupoidCospanSource true ≫ simplicialLeftConeDiagram.app cospan) ≫
      effectiveGroupoidCospanCone V)).KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : ((pullback p ((effectiveGroupoidCospanSource false ≫ simplicialLeftConeDiagram.app cospan) ≫
        effectiveGroupoidCospanCone V)) ⊗
      (pullback p ((effectiveGroupoidCospanSource true ≫ simplicialLeftConeDiagram.app cospan) ≫
        effectiveGroupoidCospanCone V))).KanComplex := kanComplex_product _ _
  have hdeg : IsTruncatedKanMap k (effectiveGroupoidMatchingMap V x) ↔
      IsTruncatedKanMap k (effectiveGroupoidMatchingMapAtDegreeZero V x) :=
    isTruncatedKanMap_iff_postcomp_equivalence _ _ _ (hasSimplicialHomotopyInverse_of_isIso _)
  have heq := isTruncatedKanMap_iff_postcomp_equivalence k m e (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht)
  rw [hm] at heq
  exact hdeg.trans (heq.symm.trans (isTruncatedKanMap_iff_postcomp_equivalence _ _ _
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _ hp _ _
        (leftAnodyneExtensions_simplicialJoinInl_point _)))))

end

end HigherToposTheory
