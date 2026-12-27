module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter7.IndexedArrowPointComma

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter6.ConnectivityLocalization
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.CellLikeSliceShapeEquivalence
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Total comma of étale-locally-constant compact arrows

An arrow belongs to the class when its object in the target slice is constant with
compact anima values on a small effective-epimorphic cover. The class contains
identities and is stable under pullback. The resulting Cartesian fibration has a
tautological source colimit with the original apex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.SliceClassification (sliceOver sliceOne sliceProj)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Private helpers -/

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

/-! ### Section 1: Étale-locally-constant compact objects and arrows -/

/-- An object `x` of a quasicategory `Z` is **étale-locally constant with compact anima values**
if there is a small colimit cone `c : simplicialRightCone K ⟶ Z` whose apex admits an effective
epimorphism `e` to a final object `t` of `Z`, such that on every chart `U = c(k)` (`k : K _⦋0⦌`),
the slice pullback `π^*(x)` is isomorphic in `h(Z_{/U})` to `q^*(C)` for a geometric morphism
`q : Z_{/U} ⟶ spaces.{u}` and a compact space `C : spaces.{u} _⦋0⦌`. -/
def IsEtaleLocallyConstantCompact {Z : SSet.{u + 1}} [Z.Quasicategory]
    (x : Z _⦋0⦌) : Prop :=
  ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
    (c : simplicialRightCone K ⟶ Z) (_ : IsColimitDiagram c)
    (t : Z _⦋0⦌) (_ : IsFinal Z t)
    (e : Z.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (_ : IsEffectiveEpimorphism e),
    ∀ k : K _⦋0⦌,
      let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
      ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver U) Z)
        (_ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage)
        (q : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
        (C : spaces.{u} _⦋0⦌)
        (_ : IsCompactObject.{u + 1, u} C),
        Nonempty ((mapHomotopyCategory π.inverseImage).obj (HomotopyCategory.mk x) ≅
          (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C))

/-- `IsEtaleLocallyConstantCompact` is invariant under isomorphism in the homotopy category. -/
theorem IsEtaleLocallyConstantCompact.of_iso {Z : SSet.{u + 1}} [Z.Quasicategory]
    {x y : Z _⦋0⦌} (hiso : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y))
    (hx : IsEtaleLocallyConstantCompact x) :
    IsEtaleLocallyConstantCompact y := by
  obtain ⟨iso⟩ := hiso
  obtain ⟨K, hK, c, hc, t, ht, e, he, hcharts⟩ := hx
  refine ⟨K, hK, c, hc, t, ht, e, he, fun k ↦ ?_⟩
  obtain ⟨π, hπ, q, C, hC, ⟨isoC⟩⟩ := hcharts k
  exact ⟨π, hπ, q, C, hC, ⟨((mapHomotopyCategory π.inverseImage).mapIso iso).symm ≪≫ isoC⟩⟩

/-- A finite discrete space is compact. -/
theorem isCompactObject_of_finite_discreteKan (A : Type u) [Finite A] :
    IsCompactObject.{u + 1, u} (spaces.ofKan (discreteKan A)) := by
  -- As in the discrete-space witness for the finite retract characterization.
  have : (discreteKan A).obj.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine Set.eq_univ_of_forall fun a ↦ ?_
    exact (discreteKan A).obj.σ_mem_degenerate (0 : Fin (n + 1)) a⟩
  have : (discreteKan A).obj.Finite := finite_of_hasDimensionLT _ 1 fun n _ ↦ by
    have : Finite ((discreteKan A).obj _⦋n⦌) := inferInstanceAs (Finite A)
    exact Subtype.finite
  exact isCompactObject_spaces_of_finite _ (𝟙 _) (by
    exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance)

/-- A constant object with compact value admits the single chart at a final object. -/
theorem IsEtaleLocallyConstantCompact.of_constant {Z : SSet.{u + 1}} [Z.Quasicategory]
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u}) {C : spaces.{u} _⦋0⦌}
    (hC : IsCompactObject.{u + 1, u} C) :
    IsEtaleLocallyConstantCompact (q.inverseImage.app (op ⦋0⦌) C) := by
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op q.sourceTopos.admitsFiniteColimits_op
  let K : SSet.{u + 1} := Δ[0]
  have hK : FunctorToTypes.Small.{u} K := fun d ↦
    small_of_injective (f := fun s : K.obj d ↦ stdSimplex.asOrderHom s)
      fun _ _ h ↦ stdSimplex.ext _ _ fun i ↦ congrArg (fun φ ↦ φ i) h
  let c : simplicialRightCone K ⟶ Z := SSet.const t
  have hc : IsColimitDiagram c :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) t
  have hv : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = t := const_app_zero_vertex _ _
  let e := (Edge.id t).ofEq hv.symm rfl
  have he : IsEffectiveEpimorphism e := by
    dsimp [e]
    generalize c.app (op ⦋0⦌) (simplicialRightConeVertex K) = v at hv ⊢
    subst v
    convert isEffectiveEpimorphism_id t using 1
    exact Edge.ext rfl
  refine ⟨K, hK, c, hc, t, ht, e, he, fun k ↦ ?_⟩
  let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
  obtain ⟨π, hπ, -⟩ := q.sourceTopos.exists_geometricMorphism_slice U
  exact ⟨π, hπ, π.comp q, C, hC, ⟨Iso.refl _⟩⟩

/-- Every final object of an ∞-topos is locally constant with the one-point compact value. -/
theorem IsEtaleLocallyConstantCompact.of_isFinal {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    IsEtaleLocallyConstantCompact t := by
  obtain ⟨q⟩ := hZ.nonempty_geometricMorphism_to_spaces
  let pt : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{u + 1})
  have hpt : IsFinal spaces.{u} pt := isFinal_ofKan_discreteKan PUnit.{u + 1}
  have hq : IsFinal Z (q.inverseImage.app (op ⦋0⦌) pt) :=
    isFinal_of_isLeftExact q.targetTopos.admitsFiniteColimits_op q.leftExact hpt
  obtain ⟨s⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hq).isTerminal_homotopyCategory
  obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  exact (of_constant q (isCompactObject_of_finite_discreteKan PUnit.{u + 1})).of_iso
    ⟨s.uniqueUpToIso t'⟩

/-- Inverse image along any geometric morphism of ∞-topoi preserves
`IsEtaleLocallyConstantCompact` (pulling back the small effective-epi cover and slice charts via
`sliceGeometricMorphism` and `isIso_sliceBaseChangeMate`). -/
theorem IsEtaleLocallyConstantCompact.of_geometricMorphism {Z' Z : SSet.{u + 1}}
    [Z'.Quasicategory] [Z.Quasicategory]
    (φ : GeometricMorphism.{u, u + 1} Z' Z) {x : Z _⦋0⦌}
    (hx : IsEtaleLocallyConstantCompact x) :
    IsEtaleLocallyConstantCompact (φ.inverseImage.app (op ⦋0⦌) x) := by
  obtain ⟨K, hK, c, hc, t, ht, e, he, hcharts⟩ := hx
  let c' : simplicialRightCone K ⟶ Z' := c ≫ φ.inverseImage
  have hc' : IsColimitDiagram c' := φ.adjunction.isColimitDiagram_comp c hc
  let t' : Z' _⦋0⦌ := φ.inverseImage.app (op ⦋0⦌) t
  have ht' : IsFinal Z' t' :=
    isFinal_of_isLeftExact φ.targetTopos.admitsFiniteColimits_op φ.leftExact ht
  let e' : Z'.Edge (c'.app (op ⦋0⦌) (simplicialRightConeVertex K)) t' := e.map φ.inverseImage
  have he' : IsEffectiveEpimorphism e' :=
    he.map_of_leftExact_leftAdjoint φ.leftExact φ.adjunction
  refine ⟨K, hK, c', hc', t', ht', e', he', fun k ↦ ?_⟩
  let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
  let U' := (simplicialRightConeDiagram.app K ≫ c').app (op ⦋0⦌) k
  obtain ⟨π, hπ, q, C, hC, ⟨isoC⟩⟩ := hcharts k
  obtain ⟨π', hπ', -⟩ := φ.sourceTopos.exists_geometricMorphism_slice U'
  let φ_U : GeometricMorphism.{u, u + 1} (sliceOver U') (sliceOver U) :=
    CellLikeSliceShapeEquivalence.sliceGeometricMorphism φ U
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory (SSet.const U)
  have : (sliceOver U').Quasicategory := quasicategory_simplicialOvercategory (SSet.const U')
  obtain ⟨adj_U⟩ := hπ.nonempty_adjunction
  obtain ⟨adj_U'⟩ := hπ'.nonempty_adjunction
  let mate := CellLikeSliceShapeEquivalence.sliceBaseChangeMate φ U adj_U adj_U'
    (HomotopyCategory.mk x)
  have hmateIso : IsIso mate :=
    CellLikeSliceShapeEquivalence.isIso_sliceBaseChangeMate φ U hπ hπ' adj_U adj_U'
      (HomotopyCategory.mk x)
  let q' : GeometricMorphism.{u, u + 1} (sliceOver U') spaces.{u} := φ_U.comp q
  have hq'_obj :
      (mapHomotopyCategory q'.inverseImage).obj (HomotopyCategory.mk C) =
        (mapHomotopyCategory (CellLikeSliceShapeEquivalence.sliceInverseImage φ U)).obj
          ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) := by
    change (mapHomotopyCategory (q.inverseImage ≫ φ_U.inverseImage)).obj (HomotopyCategory.mk C) = _
    rw [CellLikeSliceShapeEquivalence.sliceGeometricMorphism_inverseImage,
      mapHomotopyCategory_comp_eq]
    rfl
  refine ⟨π', hπ', q', C, hC, ⟨(asIso mate).symm ≪≫
    (mapHomotopyCategory (CellLikeSliceShapeEquivalence.sliceInverseImage φ U)).mapIso isoC ≪≫
    eqToIso hq'_obj.symm⟩⟩

/-- Categorical equivalences between ∞-topoi preserve and reflect
`IsEtaleLocallyConstantCompact`. -/
theorem IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
    {Z Z' : SSet.{u + 1}} [Z.Quasicategory] [Z'.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z) (hZ' : IsInfinityTopos.{u, u + 1} Z')
    {u : Z ⟶ Z'} (hu : categoricalEquivalences u) (x : Z _⦋0⦌) :
    IsEtaleLocallyConstantCompact x ↔ IsEtaleLocallyConstantCompact (u.app (op ⦋0⦌) x) := by
  obtain ⟨v, huv, hvu⟩ := PresheafToposCotensors.exists_homotopyInverse hu
  have hv : categoricalEquivalences v :=
    (SSet.categoricalEquivalences_iff_exists_inverse v).2
      ⟨u, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hvu,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 huv⟩
  obtain ⟨φu, hφu, -⟩ := EtaleSliceFibration.isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    hZ hZ' hu
  obtain ⟨φv, hφv, -⟩ := EtaleSliceFibration.isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    hZ' hZ hv
  constructor
  · intro hx
    have h := hx.of_geometricMorphism φu
    rwa [hφu] at h
  · intro hux
    have h := hux.of_geometricMorphism φv
    rw [hφv] at h
    have hiso : Nonempty (HomotopyCategory.mk (v.app (op ⦋0⦌) (u.app (op ⦋0⦌) x)) ≅
        HomotopyCategory.mk x) := by
      exact CompactlyGeneratedEquivalence.homotopyCategory_iso_of_areHomotopic huv x
    exact h.of_iso hiso

attribute [local instance] quasicategory_simplicialOvercategory

/-- The class of arrows whose object in the target slice is étale-locally constant
with compact anima values. -/
def etaleLocallyConstantCompactArrows (Y : SSet.{u + 1}) [Y.Quasicategory] :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ Y) :=
  {f | IsEtaleLocallyConstantCompact (overcategoryVertex (Edge.mk' (SSet.yonedaEquiv f)))}

/-- Membership can be tested on the actual overcategory vertex of a typed edge. -/
theorem mem_etaleLocallyConstantCompactArrows_iff {Y : SSet.{u + 1}} [Y.Quasicategory]
    {A U : Y _⦋0⦌} (e : Edge A U) :
    SSet.yonedaEquiv.symm e.edge ∈ etaleLocallyConstantCompactArrows Y ↔
      IsEtaleLocallyConstantCompact (overcategoryVertex e) := by
  change IsEtaleLocallyConstantCompact
    (overcategoryVertex (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))) ↔ _
  rw [Equiv.apply_symm_apply]
  rcases e with ⟨a, ha, hu⟩
  subst A
  subst U
  rfl

/-- Identities belong to the compact class, since they are final objects of their slices. -/
theorem const_mem_etaleLocallyConstantCompactArrows {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (U : Y _⦋0⦌) :
    SSet.const (X := (Δ[1] : SSet.{u + 1})) U ∈ etaleLocallyConstantCompactArrows Y := by
  have h : SSet.yonedaEquiv.symm (Edge.id U).edge = (SSet.const U : Δ[1] ⟶ Y) := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  rw [← h, mem_etaleLocallyConstantCompactArrows_iff]
  exact IsEtaleLocallyConstantCompact.of_isFinal
    (isInfinityTopos_simplicialOvercategory hY U) (isFinal_overcategoryVertex_id U)

/-- The arrow in `fixedTargetArrowFiber (SSet.const z)` corresponding to a vertex of `sliceOver z`
via `overcategoryToFixedTargetArrowFiber` has underlying arrow `overVertexEdgeStruct z x`. -/
private theorem overcategoryToFixedTargetArrowFiber_app_overcategoryVertex
    {Y : SSet.{u + 1}} {x z : Y _⦋0⦌} (e : Edge x z) :
    (pullback.fst (arrowEndpoint Y 1) (SSet.const z)).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const z)).app (op ⦋0⦌)
        (overcategoryVertex e)) =
      (arrowVertexEquiv Y).symm (SSet.yonedaEquiv.symm e.edge) := by
  apply (arrowVertexEquiv Y).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← arrowVertexEdge_edge_eq]
  change (arrowVertexEdge ((overcategoryArrow (SSet.const z)).app (op ⦋0⦌)
    (overcategoryVertex e))).edge = e.edge
  rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]

/-- Membership of `f` in `etaleLocallyConstantCompactArrows Y` is equivalent to
`IsEtaleLocallyConstantCompact` of the corresponding vertex in `fixedTargetArrowFiber (SSet.const U)`. -/
theorem mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {U : Y _⦋0⦌} (v : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌) :
    arrowVertexEquiv Y ((pullback.fst (arrowEndpoint Y 1) (SSet.const U)).app (op ⦋0⦌) v) ∈
      etaleLocallyConstantCompactArrows Y ↔
    haveI : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      (EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY U).quasicategory_ambient
    IsEtaleLocallyConstantCompact v := by
  let hFib := EtaleSliceFibration.isInfinityTopos_targetEvalFiber hY U
  let : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    hFib.quasicategory_ambient
  let w := (pullback.fst (arrowEndpoint Y 1) (SSet.const U)).app (op ⦋0⦌) v
  have hw : (arrowEndpoint Y 1).app (op ⦋0⦌) w = U := by
    have h := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := arrowEndpoint Y 1)
        (g := (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y))) (op ⦋0⦌)) v
    simpa only [w, NatTrans.comp_app, types_comp_apply, const_app_zero_vertex] using h
  let e := (arrowVertexEdge w).ofEq rfl hw
  have he : SSet.yonedaEquiv.symm e.edge = arrowVertexEquiv Y w := by
    change SSet.yonedaEquiv.symm (arrowVertexEdge w).edge = _
    rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  have hv : (overcategoryToFixedTargetArrowFiber (SSet.const U)).app (op ⦋0⦌)
      (overcategoryVertex e) = v := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, overcategoryToFixedTargetArrowFiber_app_overcategoryVertex,
        he, Equiv.symm_apply_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← he, mem_etaleLocallyConstantCompactArrows_iff, ← hv]
  exact IsEtaleLocallyConstantCompact.iff_of_categoricalEquivalences
    (isInfinityTopos_simplicialOvercategory hY U) hFib
    (EtaleSliceFibration.categoricalEquivalences_targetEvalFiber_comparison hY U) _

open IntervalCorrespondence (intervalEdge intervalFace)

private theorem intervalEdge_endpoint {K : SSet.{u}} (x : K _⦋0⦌) (i : Fin 2) :
    edgeEndpointPoint (intervalEdge x) i = SSet.const x ≫ intervalFace K i := by
  fin_cases i
  · change edgeEndpointPoint (intervalEdge x) 0 = _
    rw [edgeEndpointPoint_zero]
    apply CartesianMonoidalCategory.hom_ext
    · simp [intervalEdge, intervalFace, SSet.comp_const]
    · simp [intervalEdge, intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · change edgeEndpointPoint (intervalEdge x) 1 = _
    rw [edgeEndpointPoint_one]
    apply CartesianMonoidalCategory.hom_ext
    · simp [intervalEdge, intervalFace, SSet.comp_const]
    · simp [intervalEdge, intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- **Pullback stability:** in any ∞-topos `Y`, `etaleLocallyConstantCompactArrows Y` is a
pullback-stable class of arrows (`IsPullbackStableArrowClass`). -/
theorem isPullbackStableArrowClass_etaleLocallyConstantCompactArrows
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsPullbackStableArrowClass (etaleLocallyConstantCompactArrows Y) := by
  intro e heLim ht
  have hp : IsCartesianFibration (arrowEndpoint Y 1) :=
    EtaleSliceFibration.isCartesianFibration_targetEval hY
  have hc : IsCartesianEdge (arrowEndpoint Y 1) e :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram e).2 heLim
  let f := e ≫ arrowEndpoint Y 1
  obtain ⟨g', G, x, hG, hComp⟩ :=
    exists_arrowPullbackFunctor_with_component hp (f := f) e rfl hc
  obtain ⟨φ', hφ', -⟩ :=
    EtaleSliceFibration.exists_etaleGeometricMorphism_arrowPullback hY f ⟨G, hG⟩
  have hsource : (arrowPullbackCorrespondence f).sourceInclusion ≫
      pullback.fst (arrowEndpoint Y 1) f =
      pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 0) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint Y 1) f 0).inv ≫
      pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Y 1) f = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have ht' : (pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1)).app (op ⦋0⦌) x =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) := by
    have h := calc
      stdSimplex.δ (0 : Fin 2) ≫ e =
          SSet.const x ≫ intervalFace _ 1 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f := by
            have h := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hComp.symm
            simpa only [← Category.assoc, ← edgeEndpointPoint_one (intervalEdge x),
              intervalEdge_endpoint] using h
      _ = SSet.const x ≫ pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 1) := by
        have h := congrArg (fun k ↦ SSet.const (X := Δ[0]) x ≫ k ≫ pullback.fst (arrowEndpoint Y 1) f)
          G.atTarget
        exact (by simpa only [Category.assoc] using h :
          SSet.const x ≫ intervalFace _ 1 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f =
            SSet.const x ≫ (arrowPullbackCorrespondence f).targetInclusion ≫
              pullback.fst (arrowEndpoint Y 1) f).trans
          (congrArg (SSet.const (X := Δ[0]) x ≫ ·) (arrowPullback_target_fst f))
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hs' : (pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 0)).app (op ⦋0⦌)
      (g'.app (op ⦋0⦌) x) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) := by
    have h := calc
      stdSimplex.δ (1 : Fin 2) ≫ e =
          SSet.const x ≫ intervalFace _ 0 ≫ G.hom ≫ pullback.fst (arrowEndpoint Y 1) f := by
            have h := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hComp.symm
            simpa only [← Category.assoc, ← edgeEndpointPoint_zero (intervalEdge x),
              intervalEdge_endpoint] using h
      _ = SSet.const (g'.app (op ⦋0⦌) x) ≫
          pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint f 0) := by
        have h := congrArg (fun k ↦ SSet.const (X := Δ[0]) x ≫ k ≫ pullback.fst (arrowEndpoint Y 1) f)
          G.atSource
        simpa only [Category.assoc, hsource, ← SSet.const_comp] using h
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have := φ'.sourceTopos.quasicategory_ambient
  have := φ'.targetTopos.quasicategory_ambient
  have hx := (mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber hY x).1
    (by rw [ht']; exact ht)
  have hg := hx.of_geometricMorphism φ'
  rw [hφ'] at hg
  rw [← hs']
  exact (mem_etaleLocallyConstantCompactArrows_iff_fixedTargetFiber hY _).2 hg

/-! ### Section 2: Specialization of `indexedArrowPointComma` and strict fiber identification -/

/-- The total compact comma simplicial set for `F : Y _⦋0⦌`: pairs `(A ⟶ U, A ⟶ F)` where
`A ⟶ U` is étale-locally constant with compact anima values. -/
abbrev compactArrowPointComma (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) : SSet.{u + 1} :=
  indexedArrowPointComma (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaArrow (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ arrowClassFullSubcategory (etaleLocallyConstantCompactArrows Y) :=
  indexedArrowPointCommaArrow (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaSlice (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ sliceOver F :=
  indexedArrowPointCommaSlice (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaBase (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ Y :=
  indexedArrowPointCommaBase (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaEval (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
  indexedArrowPointCommaEval (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaSource (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ Y :=
  indexedArrowPointCommaSource (etaleLocallyConstantCompactArrows Y) F

abbrev compactArrowPointCommaSourceCone (Y : SSet.{u + 1}) [Y.Quasicategory] (F : Y _⦋0⦌) :
    simplicialRightCone (compactArrowPointComma Y F) ⟶ Y :=
  indexedArrowPointCommaSourceCone (etaleLocallyConstantCompactArrows Y) F

/-- The base projection of `compactArrowPointComma Y F` is a Cartesian fibration. -/
theorem isCartesianFibration_compactArrowPointCommaBase {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsCartesianFibration (compactArrowPointCommaBase Y F) :=
  isCartesianFibration_indexedArrowPointCommaBase_of_arrowTarget
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) F

/-- An edge of `compactArrowPointComma Y F` is Cartesian for `compactArrowPointCommaBase Y F`
if and only if its evaluation in `Fun(Δ¹, Y)` is a pullback square in `Y`. -/
theorem isCartesianEdge_compactArrowPointCommaBase_iff_isPullbackSquare
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u + 1}) ⟶ compactArrowPointComma Y F) :
    IsCartesianEdge (compactArrowPointCommaBase Y F) e ↔
      IsPullbackSquare (uncurry (e ≫ compactArrowPointCommaEval Y F)) :=
  isCartesianEdge_indexedArrowPointCommaBase_iff_isPullbackSquare
    (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1
      (EtaleSliceFibration.isCartesianFibration_targetEval hY)) F e

/-- Evaluation `compactArrowPointCommaEval Y F` sends Cartesian edges to pullback squares. -/
theorem isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) {e : (Δ[1] : SSet.{u + 1}) ⟶ compactArrowPointComma Y F}
    (he : IsCartesianEdge (compactArrowPointCommaBase Y F) e) :
    IsPullbackSquare (uncurry (e ≫ compactArrowPointCommaEval Y F)) :=
  (isCartesianEdge_compactArrowPointCommaBase_iff_isPullbackSquare hY F e).1 he

/-- The slice projection `compactArrowPointCommaSlice Y F : compactArrowPointComma Y F ⟶ sliceOver F`
is cofinal. -/
theorem isCofinal_compactArrowPointCommaSlice {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsCofinal (compactArrowPointCommaSlice Y F) :=
  isCofinal_indexedArrowPointCommaSlice (etaleLocallyConstantCompactArrows Y)
    (const_mem_etaleLocallyConstantCompactArrows hY) F

/-- The canonical tautological source cone on `compactArrowPointComma Y F` (with literal apex `F`)
is a colimit diagram. -/
theorem isColimitDiagram_compactArrowPointCommaSourceCone {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsColimitDiagram (compactArrowPointCommaSourceCone Y F) :=
  isColimitDiagram_indexedArrowPointCommaSourceCone (etaleLocallyConstantCompactArrows Y)
    (const_mem_etaleLocallyConstantCompactArrows hY) F

/-- Existential form of the total-source colimit theorem specialized to
`etaleLocallyConstantCompactArrows Y`. -/
theorem exists_colimitDiagram_compactArrowPointComma_source {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ c : simplicialRightCone (compactArrowPointComma Y F) ⟶ Y,
      simplicialRightConeDiagram.app _ ≫ c =
        compactArrowPointCommaSlice Y F ≫ sliceProj F ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = F ∧ IsColimitDiagram c :=
  exists_colimitDiagram_indexedArrowPointComma_source (etaleLocallyConstantCompactArrows Y)
    (const_mem_etaleLocallyConstantCompactArrows hY) F

/-! #### Strict fiber over `U : Y _⦋0⦌` and representing object `π_U^* F` -/

end

end HigherToposTheory
