module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter2.OrdinalStraighteningEquivalence
public import HigherToposTheory.Chapter2.DiscretePresheafDiagrams
import all HigherToposTheory.Chapter2.DiscretePresheafDiagrams
import all HigherToposTheory.Chapter2.OrdinalFirstFiberMate
import all HigherToposTheory.Chapter2.OrdinalStraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import HigherToposTheory.Chapter4.SmoothContravariantBaseChange
import HigherToposTheory.Chapter4.SmoothMaps
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.Order.Fin.Basic

/-!
# The ordinal straightening Quillen equivalence

[HTT Lemma 2.2.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=97)
(April 2017, printed pp. 79–80).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
open MorphismProperty (factorizationData monomorphisms)
open Opposite SSet
open LeanFormalizations.Quasicategories
  (leftFibrations rightFibrations rightAnodyneExtensions)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.OrdinalStraighteningQuillen

noncomputable section

/-! ## The original ordinal adjunction and its counit -/

/-- The ordinary ordinal used by the canonical coherent realization label. -/
abbrev Ordinal (n : ℕ) := ULift.{u} (Fin (n + 1))

/-- The original discrete simplicial base of the straightening adjunction. -/
abbrev Base (n : ℕ) := discreteSimplicialCategory (Cat.of (Ordinal.{u} n))

/-- The simplicial presheaves indexed by the original label category. -/
abbrev Diagram (n : ℕ) := SimplicialPresheafDiagram (Base.{u} n)

/-- The original point-set adjunction for the canonical ordinal label. -/
abbrev adjunction (n : ℕ) :=
  coherentStraighteningAdjunction (coherentRealizationOrdinalAugmentation.{u} n)

/-- Label `r` is the object of the original discrete ordinal, with no shift
in the geometric indexing of the source simplex. -/
theorem label_eq {n : ℕ} (r : Fin (n + 1)) :
    coherentUnstraighteningLabel (coherentRealizationOrdinalAugmentation.{u} n)
      (stdSimplex.obj₀Equiv.symm r) = (ULift.up r : Base.{u} n) :=
  coherentUnstraighteningLabel_ordinal r

set_option backward.isDefEq.respectTransparency false in
/-- The first-fiber comparison followed by the literal counit component is the
Q-counit after the strict-unstraightening-fiber identification. -/
theorem counit_component_firstFiber {n : ℕ} (F : Diagram.{u} n) (r : Fin (n + 1)) :
    let φ := coherentRealizationOrdinalAugmentation.{u} n
    let s := stdSimplex.obj₀Equiv.symm r
    let p := ((coherentUnstraighteningFunctor φ).obj F).hom
    coherentFirstFiberComparison p φ s ≫
      SimplicialPresheafDiagram.component ((adjunction n).counit.app F) (coherentUnstraighteningLabel φ s) =
      rightMappingRealization.map (coherentUnstraighteningFunctorFiberIso φ F s).hom ≫
        coherentRightMappingAdjunction.counit.app (F.presheaf.value (coherentUnstraighteningLabel φ s)) := by
  dsimp only
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let s := stdSimplex.obj₀Equiv.symm r
  let U := (coherentUnstraighteningFunctor φ).obj F
  let p := U.hom
  let e : Over.mk p ⟶ U := Over.homMk (𝟙 U.left) (Category.id_comp p)
  have he : e = 𝟙 U := Over.OverMorphism.ext rfl
  have h := coherentFirstFiberComparison_comp p φ s F ((adjunction n).counit.app F)
  have hmate : (adjunction n).homEquiv (Over.mk p) F ((adjunction n).counit.app F) = e := by
    apply ((adjunction n).homEquiv (Over.mk p) F).symm.injective
    rw [Equiv.symm_apply_apply, he, Adjunction.homEquiv_counit,
      (coherentStraighteningFunctor φ).map_id U]
    exact (Category.id_comp ((adjunction n).counit.app F)).symm
  rw [hmate] at h
  have h₀ : coherentFirstFiberMap s e = 𝟙 _ := by
    rw [he]
    exact congrArg Over.Hom.left ((Over.pullback (SSet.const s : Δ[0] ⟶ Δ[n])).map_id U)
  rw [h₀, Category.id_comp, Adjunction.homEquiv_counit] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- For pointwise Kan values, the counit of the actual ordinal straightening
adjunction is an objectwise geometric weak equivalence. -/
theorem counit_component_weakEquivalence {n : ℕ} (F : Diagram.{u} n)
    [∀ b, (F.presheaf.value b).KanComplex] (b : Base.{u} n) :
    simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component ((adjunction n).counit.app F) b) := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let r : Fin (n + 1) := (show Ordinal.{u} n from b).down
  let s := stdSimplex.obj₀Equiv.symm r
  let p := ((coherentUnstraighteningFunctor φ).obj F).hom
  have hb : coherentUnstraighteningLabel φ s = b := label_eq r
  rw [← hb]
  have hp : rightFibrations p := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration φ F)
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply W.of_precomp (coherentFirstFiberComparison p φ s) _
    (coherentFirstFiberComparison_ordinal_geometricWeakEquivalence p hp r)
  rw [counit_component_firstFiber F r]
  exact W.comp_mem _ _ (W.of_isIso _) (coherentRightMappingCounit_geometricWeakEquivalence _)


/-! ## Preservation and detection of weak equivalences -/

private theorem ordinalFinalFace_mono {n : ℕ} (r : Fin (n + 1)) :
    Mono (ordinalFinalFace.{u} r) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro a b h
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro k
  have hab : (stdSimplex.objEquiv a) ≫ ordinalFinalFaceOperator r =
      (stdSimplex.objEquiv b) ≫ ordinalFinalFaceOperator r := by
    apply stdSimplex.objEquiv.symm.injective
    have e₁ : stdSimplex.objEquiv.symm (stdSimplex.objEquiv a) = a := Equiv.symm_apply_apply _ _
    have e₂ : stdSimplex.objEquiv.symm (stdSimplex.objEquiv b) = b := Equiv.symm_apply_apply _ _
    rw [stdSimplex.objEquiv_symm_comp, stdSimplex.objEquiv_symm_comp, e₁, e₂]
    exact h
  have h' := congrArg (fun z : d.unop ⟶ ⦋n⦌ ↦ z.toOrderHom k) hab
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h')

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalFinalFace_leftFibrations {n : ℕ} (r : Fin (n + 1)) :
    leftFibrations (ordinalFinalFace.{u} r) := by
  let : Mono (ordinalFinalFace.{u} r) := ordinalFinalFace_mono r
  apply (isLeftFibration_iff_leftFibrations _).1
  intro m i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let j := Fin.last (m + 1)
  let first := SimplexCategory.const ⦋0⦌ ⦋m⦌ 0
  let k := SSet.horn.ι i j (ne_of_gt hi)
  let a₀ := stdSimplex.preimage (stdSimplex.map first ≫ k ≫ a)
  let b₀ := stdSimplex.preimage b
  have ha : stdSimplex.map a₀ = stdSimplex.map first ≫ k ≫ a := stdSimplex.map_preimage _
  have hb : stdSimplex.map b₀ = b := stdSimplex.map_preimage _
  have hx : a₀ ≫ ordinalFinalFaceOperator r = first ≫ SimplexCategory.δ j ≫ b₀ := by
    apply stdSimplex.map_injective
    rw [CategoryTheory.Functor.map_comp, ha, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      hb, Category.assoc, Category.assoc]
    change stdSimplex.map first ≫ k ≫ a ≫ ordinalFinalFace r =
      stdSimplex.map first ≫ stdSimplex.map (SimplexCategory.δ j) ≫ b
    rw [sq.w]
    have hk := SSet.horn.ι_ι i j (ne_of_gt hi)
    change k ≫ Λ[m + 1, i].ι = stdSimplex.map (SimplexCategory.δ j) at hk
    rw [← Category.assoc k, hk]
  have h₀ : r.val ≤ (b₀.toOrderHom 0).val := by
    have h := congrArg (fun g : ⦋0⦌ ⟶ ⦋n⦌ ↦ (g.toOrderHom 0).val) hx
    change r.val + (a₀.toOrderHom 0).val = (b₀.toOrderHom ((SimplexCategory.δ j).toOrderHom 0)).val at h
    rw [show (SimplexCategory.δ j).toOrderHom (0 : Fin (m + 1)) = 0 by
      change j.succAbove 0 = 0
      rw [Fin.succAbove_of_castSucc_lt _ _ (by change 0 < m + 1; omega)]
      rfl] at h
    omega
  have h₁ (k : Fin (m + 2)) : r.val ≤ (b₀.toOrderHom k).val :=
    h₀.trans (b₀.toOrderHom.monotone (Fin.zero_le k))
  let l₀ : ⦋m + 1⦌ ⟶ ⦋n - r.val⦌ := SimplexCategory.mkHom
    ⟨fun k ↦ ⟨(b₀.toOrderHom k).val - r.val, by
      have hlt : (b₀.toOrderHom k).val < n + 1 := (b₀.toOrderHom k).isLt
      have hr := h₁ k
      omega⟩,
      fun a b h ↦ Nat.sub_le_sub_right (b₀.toOrderHom.monotone h) _⟩
  have hl₀ : l₀ ≫ ordinalFinalFaceOperator r = b₀ := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro k
    apply Fin.ext
    exact Nat.add_sub_of_le (h₁ k)
  have hright : stdSimplex.map l₀ ≫ ordinalFinalFace r = b := by
    rw [ordinalFinalFace, ← CategoryTheory.Functor.map_comp, hl₀, hb]
  refine CommSq.HasLift.mk' ⟨stdSimplex.map l₀, ?_, hright⟩
  apply (cancel_mono (ordinalFinalFace r)).1
  rw [Category.assoc, hright, sq.w]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalFinalFaceTotalMap_geometric {n : ℕ} {P Q : Over (Δ[n] : SSet.{u})}
    (f : P ⟶ Q) (hf : contravariantHEquivalences _ f) (r : Fin (n + 1)) :
    simplicialGeometricWeakEquivalences (ordinalFinalFaceTotalMap f.left f.w r) := by
  let j := ordinalFinalFace.{u} r
  have hj : IsSmooth j := isSmooth_of_isLeftFibration
    ((isLeftFibration_iff_leftFibrations j).2 (ordinalFinalFace_leftFibrations r))
  have h := (isSmooth_iff_preservesContravariantHEquivalences j).1 hj
    (IsPullback.id_horiz j) f hf
  exact simplicialGeometricWeakEquivalences_of_contravariantHEquivalences ((Over.pullback j).map f) h


set_option backward.isDefEq.respectTransparency false in
private theorem ordinalStraighteningInclusion_id_label {n : ℕ} {P Q : Over (Δ[n] : SSet.{u})}
    (f : P ⟶ Q) :
    coherentRelativeConeMap f.left f.w (coherentRealizationOrdinalAugmentation n) =
      ordinalStraighteningInclusion f.left (𝟙 ⦋n⦌) (ordinalOverMap_equation f.left f.w) := by
  apply pushout.hom_ext
  · exact (coherentRelativeConeMap_coneLeg f.left f.w (coherentRealizationOrdinalAugmentation n)).trans
      (ordinalStraighteningInclusion_inl f.left (𝟙 ⦋n⦌)
        (ordinalOverMap_equation f.left f.w)).symm
  · have h : discreteOrdinalMap.{u} (𝟙 ⦋n⦌) = 𝟙 _ := by
      apply discreteOrdinal_hom_ext (J := ULift.{u} (Fin (n + 1)))
      intro x
      rw [discreteOrdinalMap_obj]
      rfl
    refine (coherentRelativeConeMap_base f.left f.w (coherentRealizationOrdinalAugmentation n)).trans ?_
    have he := ordinalStraighteningInclusion_inr f.left (𝟙 ⦋n⦌) (ordinalOverMap_equation f.left f.w)
    rw [h, Category.id_comp] at he
    exact he.symm

private theorem homMap_transport {A B : SmallSimplicialCategory.{u}}
    {F G : A ⟶ B} (h : F = G) {a b a' b' : A} (ha : a = a') (hb : b = b')
    {c d : B} (hc : G.obj a' = c) (hd : G.obj b' = d) :
    homMap F (h ▸ (congrArg G.obj ha).trans hc) (h ▸ (congrArg G.obj hb).trans hd) =
      eqToHom (congrArg₂ (fun (x y : A) ↦ x ⟶[SSet.{u}] y) ha hb) ≫ homMap G hc hd := by
  cases h
  cases ha
  cases hb
  rw [eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem coherentStraighteningOrdinalValueIso_naturality {n : ℕ} {P Q : Over (Δ[n] : SSet.{u})}
    (f : P ⟶ Q) (r : Fin (n + 1)) :
    let φ := coherentRealizationOrdinalAugmentation.{u} n
    let x := coherentUnstraighteningLabel φ (SSet.stdSimplex.obj₀Equiv.symm r)
    SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ).map f) x ≫
      (coherentStraighteningOrdinalValueIso Q.hom r).hom =
    (coherentStraighteningOrdinalValueIso P.hom r).hom ≫ ordinalStraighteningValueMap f.left f.w r := by
  dsimp only
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let x := coherentUnstraighteningLabel φ (SSet.stdSimplex.obj₀Equiv.symm r)
  let F := coherentRelativeConeMap f.left f.w φ
  let G := ordinalStraighteningInclusion f.left (𝟙 ⦋n⦌) (ordinalOverMap_equation f.left f.w)
  let hF := ordinalStraighteningInclusion_id_label f
  let hp := ordinalRelativeConeBase_vertex P.hom r
  let hq := ordinalRelativeConeBase_vertex Q.hom r
  let ap := ordinalRelativeConeApex_eq P.hom
  let aq := ordinalRelativeConeApex_eq Q.hom
  let hs := coneMap_old_obj φ f.left f.w x
  let ht := coherentRelativeConeMap_apex φ f.left f.w
  let ks := ordinalStraighteningInclusion_vertex f.left (𝟙 ⦋n⦌) (ordinalOverMap_equation f.left f.w) r
  let kt := ordinalStraighteningInclusion_apex f.left (𝟙 ⦋n⦌) (ordinalOverMap_equation f.left f.w)
  change straighteningMapComponent φ f.left f.w x ≫ _ = _
  change homMap F hs ht ≫ eqToHom (congrArg₂ (fun (a b : ordinalStraighteningCategory Q.hom) ↦
    a ⟶[SSet.{u}] b) hq aq) = eqToHom (congrArg₂ (fun (a b : ordinalStraighteningCategory P.hom) ↦
    a ⟶[SSet.{u}] b) hp ap) ≫ ordinalStraighteningValueMap f.left f.w r
  rw [homMap_comp_targetTransport F hs ht hq aq]
  exact homMap_transport hF hp ap ks kt

set_option backward.isDefEq.respectTransparency false in
/-- The actual straightening of a contravariant equivalence is an objectwise
geometric weak equivalence. At each label this is Q-realization of pullback
along the smooth final-face inclusion. -/
theorem straightening_map_weakEquivalence {n : ℕ} {P Q : Over (Δ[n] : SSet.{u})}
    (f : P ⟶ Q) (hf : contravariantHEquivalences _ f) (b : Base.{u} n) :
    simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component
        ((coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).map f) b) := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let r : Fin (n + 1) := (show Ordinal.{u} n from b).down
  let s := stdSimplex.obj₀Equiv.symm r
  have hb : coherentUnstraighteningLabel φ s = b := label_eq r
  rw [← hb]
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h := (geometricWeakEquivalence_rightMappingRealization_map_iff _).2
    (ordinalFinalFaceTotalMap_geometric f hf r)
  have h₁ : W (ordinalStraighteningValueMap f.left f.w r) := by
    apply W.of_precomp (ordinalStraighteningEvaluationIso P.hom r).hom _ (W.of_isIso _)
    rw [← ordinalStraighteningEvaluationIso_naturality f.left f.w r]
    exact W.comp_mem _ _ h (W.of_isIso _)
  apply W.of_postcomp _ (coherentStraighteningOrdinalValueIso Q.hom r).hom (W.of_isIso _)
  rw [coherentStraighteningOrdinalValueIso_naturality f r]
  exact W.comp_mem _ _ (W.of_isIso _) h₁

set_option backward.isDefEq.respectTransparency false in
/-- For pointwise Kan diagrams, the actual maps of the adjunction satisfy the
contravariant and projective weak-equivalence criterion. -/
theorem weakEquivalence_iff_mate {n : ℕ} {P : Over (Δ[n] : SSet.{u})}
    (F : Diagram.{u} n) [∀ b, (F.presheaf.value b).KanComplex]
    (f : P ⟶ (coherentUnstraighteningFunctor (coherentRealizationOrdinalAugmentation n)).obj F) :
    contravariantHEquivalences _ f ↔
      ∀ b, simplicialGeometricWeakEquivalences
        (SimplicialPresheafDiagram.component (((adjunction n).homEquiv P F).symm f) b) := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  let L := coherentStraighteningFunctor φ
  let U := (coherentUnstraighteningFunctor φ).obj F
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  constructor
  · intro hf b
    rw [Adjunction.homEquiv_counit, SimplicialPresheafDiagram.component_comp]
    exact W.comp_mem _ _ (straightening_map_weakEquivalence f hf b)
      (counit_component_weakEquivalence F b)
  · intro hf
    let A := factorizationData rightAnodyneExtensions rightFibrations f.left
    let p := A.p ≫ U.hom
    let P' := Over.mk p
    let i : P ⟶ P' := Over.homMk A.i (by
      change A.i ≫ A.p ≫ U.hom = P.hom
      rw [← Category.assoc, A.fac, f.w])
    let g : P' ⟶ U := Over.homMk A.p rfl
    have he : i ≫ g = f := Over.OverMorphism.ext A.fac
    have hi : contravariantHEquivalences _ i :=
      contravariantHEquivalences_of_isRightAnodyne i
        ((isRightAnodyne_iff_rightAnodyneExtensions _).2 A.hi)
    have hU : rightFibrations U.hom := (isRightFibration_iff_rightFibrations _).1
      (coherentUnstraighteningFunctor_isRightFibration φ F)
    have hp : rightFibrations p := rightFibrations.comp_mem _ _ A.hp hU
    let α := ((adjunction n).homEquiv P' F).symm g
    have hα (b : Base.{u} n) : W (SimplicialPresheafDiagram.component α b) := by
      apply W.of_precomp (SimplicialPresheafDiagram.component (L.map i) b) _
        (straightening_map_weakEquivalence i hi b)
      rw [← SimplicialPresheafDiagram.component_comp]
      have hh := (adjunction n).homEquiv_naturality_left_symm i g
      rw [he] at hh
      rw [← hh]
      exact hf b
    have hg' : RightFibrationPointwiseEquivalence g := by
      have h := ordinalAdjoint_pointwiseEquivalence_of_components_weakEquivalence p hp F α hα
      rwa [Equiv.apply_symm_apply] at h
    have hg := contravariantHEquivalences_of_rightFibrationPointwiseEquivalence g hp hU hg'
    exact he ▸ contravariantHEquivalences_of_comp hi hg

set_option backward.isDefEq.respectTransparency false in
private theorem straightening_map_lifts {n : ℕ} {P Q : Over (Δ[n] : SSet.{u})}
    (i : P ⟶ Q) [Mono i.left] {F G : Diagram.{u} n} (p : F ⟶ G)
    (hp : ∀ x, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component p x)) :
    HasLiftingProperty ((coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).map i) p := by
  let φ := coherentRealizationOrdinalAugmentation.{u} n
  apply ((adjunction n).hasLiftingProperty_iff i p).2
  let U := coherentUnstraighteningFunctor φ
  let : HasLiftingProperty i.left (U.map p).left :=
    hasLiftingProperty_left_of_forall_over i.left (U.map p)
      (fun a ↦ unstraightening_lift φ p hp _ a)
  exact HasLiftingProperty.over i (U.map p)



/-! ## The original model structures -/

/-- Reversal identifies the opposite of the geometric simplex labels with the
ordinary ordinal of the printed diagram. Thus the printed index `i`
selects the original simplex vertex `n - i`. -/
def ordinalReverseEquivalence (n : ℕ) : (Ordinal.{u} n)ᵒᵖ ≌ Ordinal.{u} n where
  functor :=
    { obj := fun x ↦ ULift.up x.unop.down.rev
      map {x y} f := homOfLE
        (Fin.rev_anti (show y.unop.down ≤ x.unop.down from (leOfHom f.unop : y.unop ≤ x.unop)))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  inverse :=
    { obj := fun x ↦ op (ULift.up x.down.rev)
      map {x y} f :=
        (homOfLE (show (ULift.up y.down.rev : Ordinal.{u} n) ≤ ULift.up x.down.rev from
          Fin.rev_anti (show x.down ≤ y.down from (leOfHom f : x ≤ y)))).op
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (congrArg Opposite.op (ULift.ext (Fin.rev_rev x.unop.down).symm)))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (ULift.ext (Fin.rev_rev x.down)))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _

/-- The original enriched ordinal diagrams and the ordinary printed
projective diagrams, including their literal indexing convention. -/
def ordinalDiagramEquivalence (n : ℕ) : Diagram.{u} n ≌ (Ordinal.{u} n ⥤ SSet.{u}) :=
  (discreteDiagramEquivalence (Ordinal.{u} n)).trans (ordinalReverseEquivalence n).congrLeft

/-- Evaluating a printed diagram component at `i` reads the native
straightening component at the original label `i.rev`. -/
private theorem ordinalDiagramEquivalence_map_app {n : ℕ} {F G : Diagram.{u} n}
    (a : F ⟶ G) (i : Ordinal.{u} n) :
    ((ordinalDiagramEquivalence n).functor.map a).app i =
      SimplicialPresheafDiagram.component a (ULift.up i.down.rev) := rfl

/-- Values of the native diagram are the original ordinary values at the
corresponding reversed label. -/
theorem ordinalDiagramEquivalence_inverse_value {n : ℕ} (F : Ordinal.{u} n ⥤ SSet.{u})
    (r : Fin (n + 1)) :
    ((ordinalDiagramEquivalence n).inverse.obj F).presheaf.value (ULift.up r) =
      F.obj (ULift.up r.rev) := by
  unfold ordinalDiagramEquivalence
  rfl

/-- The native enriched ordinal diagrams carry the ordinary projective
Kan–Quillen model, transported through the original diagram equivalence. -/
@[instance_reducible]
def projectiveOrdinalModelCategory (n : ℕ) : ModelCategory (Diagram.{u} n) := by
  let E := ordinalDiagramEquivalence.{u} n
  let O := Ordinal.{u} n ⥤ SSet.{u}
  letI : ModelCategory O := projectiveKanQuillenModelCategory _
  letI : CategoryWithCofibrations (Diagram.{u} n) := ⟨(cofibrations O).inverseImage E.functor⟩
  letI : CategoryWithFibrations (Diagram.{u} n) := ⟨(fibrations O).inverseImage E.functor⟩
  letI : CategoryWithWeakEquivalences (Diagram.{u} n) := ⟨(weakEquivalences O).inverseImage E.functor⟩
  exact ModelCategory.transport E rfl rfl rfl

/-- The cofibration class is exactly the inverse image of the ordinary
projective cofibrations along the original ordinal diagram comparison. -/
theorem projectiveCofibrations_eq (n : ℕ) :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveOrdinalModelCategory.{u} n
    cofibrations (Diagram.{u} n) =
      (projectiveCofibrations (Ordinal.{u} n) SSet.{u}).inverseImage
        (ordinalDiagramEquivalence n).functor := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory (Ordinal.{u} n)
  change (cofibrations (Ordinal.{u} n ⥤ SSet.{u})).inverseImage (ordinalDiagramEquivalence n).functor = _
  rw [projectiveKanQuillenModelCategory_cofibrations]

set_option backward.isDefEq.respectTransparency false in
/-- The weak equivalences are those of the original projective model, tested
on the actual simplicial components. -/
theorem projectiveWeakEquivalence_iff {n : ℕ} {F G : Diagram.{u} n} (a : F ⟶ G) :
    letI := projectiveOrdinalModelCategory.{u} n
    weakEquivalences (Diagram.{u} n) a ↔
      ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component a x) := by
  let := projectiveKanQuillenModelCategory (Ordinal.{u} n)
  change weakEquivalences (Ordinal.{u} n ⥤ SSet.{u}) ((ordinalDiagramEquivalence n).functor.map a) ↔ _
  rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  change (∀ i : Ordinal.{u} n, simplicialGeometricWeakEquivalences
    (((ordinalDiagramEquivalence n).functor.map a).app i)) ↔ _
  simp only [ordinalDiagramEquivalence_map_app]
  constructor
  · intro h x
    let r : Fin (n + 1) := (show Ordinal.{u} n from x).down
    have e : (ULift.up r.rev.rev : Base.{u} n) = x := ULift.ext (Fin.rev_rev r)
    exact e ▸ h (ULift.up r.rev)
  · intro h x
    exact h (ULift.up x.down.rev)

set_option backward.isDefEq.respectTransparency false in
/-- The fibrations are the original projective fibrations, tested against the
Kan horns in the actual simplicial components. -/
theorem projectiveFibration_iff {n : ℕ} {F G : Diagram.{u} n} (a : F ⟶ G) :
    letI := projectiveOrdinalModelCategory.{u} n
    fibrations (Diagram.{u} n) a ↔
      ∀ x, SSet.modelCategoryQuillen.J.rlp (SimplicialPresheafDiagram.component a x) := by
  let := projectiveKanQuillenModelCategory (Ordinal.{u} n)
  change fibrations (Ordinal.{u} n ⥤ SSet.{u}) ((ordinalDiagramEquivalence n).functor.map a) ↔ _
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  change (∀ i : Ordinal.{u} n, SSet.modelCategoryQuillen.J.rlp
    (((ordinalDiagramEquivalence n).functor.map a).app i)) ↔ _
  simp only [ordinalDiagramEquivalence_map_app]
  constructor
  · intro h x
    let r : Fin (n + 1) := (show Ordinal.{u} n from x).down
    have e : (ULift.up r.rev.rev : Base.{u} n) = x := ULift.ext (Fin.rev_rev r)
    exact e ▸ h (ULift.up r.rev)
  · intro h x
    exact h (ULift.up x.down.rev)

open scoped SSet.modelCategoryQuillen in
set_option backward.isDefEq.respectTransparency false in
/-- A projectively fibrant diagram has Kan values, and pointwise Kan values
make it fibrant in the same original projective model. -/
theorem projectiveFibrant_iff {n : ℕ} (F : Diagram.{u} n) :
    letI := projectiveOrdinalModelCategory.{u} n
    IsFibrant F ↔ ∀ x, (F.presheaf.value x).KanComplex := by
  let := projectiveOrdinalModelCategory.{u} n
  let t := SimplicialPresheafDiagram.toTerminalDiagram F
  let ht := SimplicialPresheafDiagram.terminalDiagramIsTerminal (Base.{u} n)
  let hp (x : Base.{u} n) :
      IsTerminal ((SimplicialPresheafDiagram.terminalDiagram (Base.{u} n)).presheaf.value x) :=
    CartesianMonoidalCategory.isTerminalTensorUnit
  rw [isFibrant_iff_of_isTerminal t ht, fibration_iff, projectiveFibration_iff]
  constructor
  · intro h x
    have hx : Fibration (SimplicialPresheafDiagram.component t x) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (h x)
    exact (isFibrant_iff_of_isTerminal _ (hp x)).2 hx
  · intro h x
    exact (SSet.modelCategoryQuillen.fibration_iff _).1
      ((isFibrant_iff_of_isTerminal _ (hp x)).1 (h x))

open scoped SSet.modelCategoryQuillen in
private theorem straightening_map_cofibration {n : ℕ} {P Q : Over (Δ[n] : SSet.{u})}
    (i : P ⟶ Q) (hi : contravariantCofibrations _ i) :
    letI := projectiveOrdinalModelCategory.{u} n
    cofibrations (Diagram.{u} n)
      ((coherentStraighteningFunctor (coherentRealizationOrdinalAugmentation n)).map i) := by
  let := projectiveOrdinalModelCategory.{u} n
  let : Mono i.left := (contravariantCofibrations_iff _).1 hi
  rw [← trivialFibrations_llp]
  intro F G a ha
  exact straightening_map_lifts i a (fun x ↦ by
    let : Fibration (SimplicialPresheafDiagram.component a x) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 ((projectiveFibration_iff a).1 ha.1 x)
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
      ((projectiveWeakEquivalence_iff a).1 ha.2 x))

/-- The actual straightening adjunction preserves the two required left
classes for the actual contravariant and projective model structures. -/
theorem isQuillenAdjunction (n : ℕ) [ModelCategory (Over (Δ[n] : SSet.{u}))]
    (hC : cofibrations (Over (Δ[n] : SSet.{u})) = contravariantCofibrations _)
    (hW : weakEquivalences (Over (Δ[n] : SSet.{u})) = contravariantHEquivalences _) :
    letI := projectiveOrdinalModelCategory.{u} n
    IsQuillenAdjunction (adjunction.{u} n) := by
  let := projectiveOrdinalModelCategory.{u} n
  refine ⟨?_, ?_⟩
  · intro P Q i hi
    exact straightening_map_cofibration i (hC ▸ hi)
  · intro P Q i hi
    exact ⟨straightening_map_cofibration i (hC ▸ hi.1),
      (projectiveWeakEquivalence_iff _).2 (straightening_map_weakEquivalence i (hW ▸ hi.2))⟩

/-- The Quillen criterion applies to the original comparison map and its
actual adjoint, with the source and target model weak equivalences. -/
theorem quillenCriterion (n : ℕ) [ModelCategory (Over (Δ[n] : SSet.{u}))]
    (hW : weakEquivalences (Over (Δ[n] : SSet.{u})) = contravariantHEquivalences _) :
    letI := projectiveOrdinalModelCategory.{u} n
    ∀ q : IsQuillenAdjunction (adjunction.{u} n), q.WeakEquivalenceCriterion := by
  let := projectiveOrdinalModelCategory.{u} n
  intro q P F _ hF f
  let : ∀ x, (F.presheaf.value x).KanComplex := (projectiveFibrant_iff F).1 hF
  rw [weakEquivalence_iff, hW, weakEquivalence_iff, projectiveWeakEquivalence_iff]
  exact weakEquivalence_iff_mate F f

/-- **HTT Lemma 2.2.3.1.** For the canonical coherent-realization label of
the original simplex, straightening and unstraightening form a Quillen
equivalence for the contravariant slice and the original ordinal projective
model structure. -/
theorem exists_ordinalStraighteningQuillenEquivalence (n : ℕ) :
    ∃ M : ModelCategory (Over (Δ[n] : SSet.{u})), letI := M
      letI := projectiveOrdinalModelCategory.{u} n
      cofibrations (Over (Δ[n] : SSet.{u})) = contravariantCofibrations _ ∧
      weakEquivalences (Over (Δ[n] : SSet.{u})) = contravariantHEquivalences _ ∧
      fibrations (Over (Δ[n] : SSet.{u})) = contravariantHFibrations _ ∧
      ∃ q : IsQuillenAdjunction (adjunction.{u} n),
        q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory (Δ[n] : SSet.{u})
  let := M
  let := projectiveOrdinalModelCategory.{u} n
  let q := isQuillenAdjunction n hC hW
  have h := q.left_isEquivalence_iff_criterion.2 (quillenCriterion n hW q)
  exact ⟨M, hC, hW, hF, q, h, q.left_isEquivalence_iff_right.1 h⟩


end

end HigherToposTheory.OrdinalStraighteningQuillen
