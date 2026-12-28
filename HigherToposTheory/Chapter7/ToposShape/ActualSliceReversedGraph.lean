module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceFixedCanonicalSections
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter2.HFinalInvariance
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceFixedCanonicalSections
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeGraphPoint
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCompatibleOppositeCoefficientEvaluation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSlicePointwiseCanonicalSections
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalInitialArrows
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# The reversed graph at the actual classifier identity

The marked and unmarked projections belong to one comparison over the
specified spaces section. Its marked arrow at the image of the identity
is the opposite of the graph evaluated in the original Cartesian chart.
Finality of that image is tested in the unmarked universal overcategory.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_forget_pullback
    {B T : SSet.{v}} (b : T ⟶ B) {R : Over T} {Q : Over B}
    {f g : R ⟶ (Over.pullback b).obj Q} (H : SimplicialHomotopicOver f g) :
    SimplicialHomotopicOver (((Over.mapPullbackAdj b).homEquiv R Q).symm f)
      (((Over.mapPullbackAdj b).homEquiv R Q).symm g) := by
  obtain ⟨h, hh⟩ := H
  refine ⟨simplicialHomotopyOfCylinder (h.h ≫ pullback.fst Q.hom b) ?_ ?_, ?_⟩
  · rw [← Category.assoc, h.h₀]; rfl
  · rw [← Category.assoc, h.h₁]; rfl
  · change (h.h ≫ pullback.fst Q.hom b) ≫ Q.hom = fst R.left Δ[1] ≫ R.hom ≫ b
    change h.h ≫ pullback.snd Q.hom b = _ at hh
    rw [Category.assoc, pullback.condition, ← Category.assoc, hh, Category.assoc]

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_coefficient_pre_vertex
    {B C D : SSet.{v}} {R : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (u : R.left _⦋0⦌) (f₀ : R ⟶ rawCoefficientObject D Z) (g₀ : R ⟶ rawCoefficientObject C Z)
    (e : C ⟶ D) (H₀ : SimplicialHomotopicOver g₀ (f₀ ≫ coefficientProjectionPre e Z)) :
    let p := MarkedSSet.coefficientProjection D Z
    let q := MarkedSSet.coefficientProjection C Z
    let x := f₀.left.app (op ⦋0⦌) u
    let y := g₀.left.app (op ⦋0⦌) u
    ∃ h : (SSet.const (q.app (op ⦋0⦌) y) : (Δ[0] : SSet.{v}) ⟶ B) =
        SSet.const (p.app (op ⦋0⦌) x),
      AreHomotopic (coefficientVertexFunctor hZ y ≫ (pullback.congrHom rfl h).hom)
        (e ≫ coefficientVertexFunctor hZ x) := by
  intro p q x y
  let z := (SSet.const u : (Δ[0] : SSet.{v}) ⟶ R.left)
  let d := (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ B)
  have hd : z ≫ R.hom = d :=
    (coefficientSection_basePoint_eq (Z := Z) (C := D) (P := R) u f₀ (z ≫ R.hom) rfl).symm
  have hg := coefficientSection_basePoint_eq (Z := Z) (C := C) (P := R) u g₀ d hd
  refine ⟨hg, ?_⟩
  have h := (areHomotopic_coefficientSectionPointFunctor_of_homotopicOver hZ z g₀ _ H₀).comp_right
    (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) hd).hom
  have hx := coefficientSectionPointFunctor_eq_vertexFunctor_of_base_eq hZ u f₀ d hd rfl
  have hy := coefficientSectionPointFunctor_eq_vertexFunctor_of_base_eq hZ u g₀ d hd hg
  rw [coefficientSectionPointFunctor_pre, Category.assoc, hx, hy] at h
  have hid : (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) (rfl : d = d)).hom = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [pullback.congrHom_hom]
  rw [hid, Category.comp_id] at h
  exact h

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_liftedCoefficient_at_vertex
    {B T C D : SSet.{v}} {R : Over T} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (b : T ⟶ B) (u : R.left _⦋0⦌)
    (f : R ⟶ (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection D Z)))
    (g : R ⟶ (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection C Z)))
    (e : C ⟶ D)
    (H : SimplicialHomotopicOver g (f ≫ (Over.pullback b).map (coefficientProjectionPre e Z))) :
    let p := MarkedSSet.coefficientProjection D Z
    let q := MarkedSSet.coefficientProjection C Z
    let x := (f.left ≫ pullback.fst p b).app (op ⦋0⦌) u
    let y := (g.left ≫ pullback.fst q b).app (op ⦋0⦌) u
    ∃ h : (SSet.const (q.app (op ⦋0⦌) y) : (Δ[0] : SSet.{v}) ⟶ B) =
        SSet.const (p.app (op ⦋0⦌) x),
      AreHomotopic (coefficientVertexFunctor hZ y ≫ (pullback.congrHom rfl h).hom)
        (e ≫ coefficientVertexFunctor hZ x) := by
  intro p q x y
  let A := Over.mapPullbackAdj b
  let R₀ := (Over.map b).obj R
  let f₀ : R₀ ⟶ rawCoefficientObject D Z := (A.homEquiv R (Over.mk p)).symm f
  let g₀ : R₀ ⟶ rawCoefficientObject C Z := (A.homEquiv R (Over.mk q)).symm g
  have H₀ : SimplicialHomotopicOver g₀ (f₀ ≫ coefficientProjectionPre e Z) := by
    have H' := homotopicOver_forget_pullback b H
    rw [Adjunction.homEquiv_naturality_right_symm] at H'
    exact H'
  exact areHomotopic_coefficient_pre_vertex hZ u f₀ g₀ e H₀

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_specifiedMarkedArrow_at_vertex
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op) {R : Over B}
    (K : spaces.{u} _⦋0⦌) (X : SSet.{u + 1}) :
    let U := Over.pullback b
    let Z := lTopMarkedFibration.{u}
    let J := SSet.uliftFunctor.{u + 2, u + 1}
    let p := MarkedSSet.coefficientProjection (J.obj X.op) Z
    let q := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z
    let j := lTopInverseImageCoefficientInclusion X
    let P := Over.mk (lTopInverseImageCoeffProj X)
    let V := varyingSectionPairOver K
    let l := lTopInitialArrowCoefficientInclusion.{u}
    ∀ (x : R.left _⦋0⦌) (s : R ⟶ U.obj P)
      (E : J.obj (spaceSliceTopos K).op ⟶ J.obj X.op)
      (ρ : P ⟶ Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K))),
      ρ ≫ lTopInverseImageCoefficientInclusion (spaceSliceTopos K) =
        j ≫ coefficientProjectionPre E Z →
    ∀ (f' : R ⟶ U.obj V) (a : R.left ⟶ (lTopArrowFinalOverInitialSub.{u} : SSet.{u + 2})),
      SimplicialHomotopicOver f' (s ≫ U.map ρ ≫ U.map (lTopSliceSectionComparison K)) →
      a ≫ lTopArrowFinalToArrowInitial.{u}.left =
        f'.left ≫ pullback.fst V.hom b ≫ (lTopSliceSectionPairArrow K).left →
      let v := ((s ≫ U.map j).left ≫ pullback.fst p b).app (op ⦋0⦌) x
      let y := (a ≫ lTopArrowFinalToArrowInitial.{u}.left ≫ l.left).app (op ⦋0⦌) x
      ∃ h : (SSet.const (q.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 2}) ⟶ _) =
          SSet.const (p.app (op ⦋0⦌) v),
        AreHomotopic (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} y ≫ (pullback.congrHom rfl h).hom)
          ((spaceSliceOppositeUnit K ≫ E) ≫ coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v) := by
  intro U Z J p q j P V l x s E ρ hρ f' a H ha v y
  let k := lTopSliceSectionPairArrow K ≫ l
  let g := f' ≫ U.map k
  let e := spaceSliceOppositeUnit K ≫ E
  have hcomp : ρ ≫ lTopSliceSectionComparison K ≫ k = j ≫ coefficientProjectionPre e Z := by
    dsimp only [k, l, e, spaceSliceOppositeUnit]
    rw [← Category.assoc (lTopSliceSectionComparison K), lTopSliceSectionComparison_comp_arrow,
      lTopSliceCoeffPointedEval_comp_initialArrowInclusion, ← Category.assoc ρ, hρ,
      coefficientProjectionPre_comp, Category.assoc]
  have H' : SimplicialHomotopicOver g ((s ≫ U.map j) ≫ U.map (coefficientProjectionPre e Z)) := by
    have H' := homotopicOver_postcompose H (U.map k)
    simp only [Category.assoc, ← Functor.map_comp, hcomp] at H' ⊢
    exact H'
  have hy : y = (g.left ≫ pullback.fst q b).app (op ⦋0⦌) x := by
    have hg : (U.map k).left ≫ pullback.fst q b = pullback.fst V.hom b ≫ k.left :=
      pullback.lift_fst _ _ _
    have heq : a ≫ lTopArrowFinalToArrowInitial.{u}.left ≫ l.left = g.left ≫ pullback.fst q b := by
      change _ = (f'.left ≫ (U.map k).left) ≫ pullback.fst q b
      rw [Category.assoc, hg, ← Category.assoc a, ha]
      simp only [k, Over.comp_left, Category.assoc]
    exact congrArg (fun z ↦ z.app (op ⦋0⦌) x) heq
  rw [hy]
  exact areHomotopic_liftedCoefficient_at_vertex rlp_lTopMarkedFibration.{u} b x (s ≫ U.map j) g e H'

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_normalized_reversed_graph
    {D W V A : SSet.{v}} [W.Quasicategory] [V.Quasicategory]
    (r : (Δ[1] : SSet.{v}) ⟶ A) (e : A ⟶ D) (α γ : A ⟶ W)
    (G : D.op ⟶ V) (J : W.op ⟶ V)
    (h : AreHomotopic (SSet.opFunctor.map e ≫ G) (SSet.opFunctor.map α ≫ J))
    (hγ : AreHomotopic γ α) :
    AreHomotopic (opEdgeMap (r ≫ e) ≫ G) (opEdgeMap (r ≫ γ) ≫ J) := by
  have h' := h.trans ((hγ.op.comp_right J).symm)
  have H := h'.comp_left (opEdgeMap r)
  simpa only [opEdgeMap_comp, Category.assoc] using H

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The supplied spaces section determines the unmarked comparison over the
whole represented source. At the literal classifier identity the marked
arrow of the very same lift is the reversed graph in the strict chart. -/
theorem exists_actualSliceReversedGraph_at_identity
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let q := overcategoryToFixedTargetArrowFiber d
    let k : B _⦋0⦌ := ULift.up K
    let k₀ : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let b := actualSliceOppositeBase ψ
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k₀ ≫ b)))
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Z₀ := cartesianClassifierPullback (actualSliceRawClassifierDiagram ψ)
    let W := pullback Z₀.hom.hom k₀
    let Z := lTopMarkedFibration.{u}
    let p := MarkedSSet.coefficientProjection (U.obj X.op) Z
    let j := lTopInverseImageCoefficientInclusion X
    let QL := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    let I := (Δ[1] : SSet.{u + 1})
    let i := pullback.fst (arrowEndpoint C 1) d
    let R := Over.mk (U.map (i ≫ arrowEndpoint C 0))
    let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    let A := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj R) (MarkedSSet.flat.obj (U.obj I))
    ∀ (s : Q ⟶ QL) (d₀ : U.obj P ⟶ W) (e : U.obj (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.lift D),
      let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
      let v := ((s ≫ (Over.pullback b).map j).left ≫ pullback.fst p b).app (op ⦋0⦌) u
      let G := coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v
      let V := pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) v))
      RightFibrationPointwiseEquivalence s → categoricalEquivalences d₀ → categoricalEquivalences G →
      ∀ J : W.op ⟶ V, categoricalEquivalences J →
        AreHomotopic (SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso X).inv ≫ G)
          (SSet.opFunctor.map α ≫ J) →
      ∀ g : A ⟶ Z₀,
      let n := actualSliceMarkedGraphTranspose (U.obj I) R Z₀ g
      let z := n.left.app (op ⦋0⦌) (ULift.up x)
      ∀ hg : (SSet.const ((MarkedSSet.coefficientProjection (U.obj I) Z₀).app (op ⦋0⦌) z) :
        (Δ[0] : SSet.{u + 2}) ⟶ B) = k₀,
      let γ := coefficientVertexFunctor (cartesianClassifierPullback_rlp (actualSliceRawClassifierDiagram ψ)) z ≫
        (pullback.congrHom (rfl : Z₀.hom.hom = Z₀.hom.hom) hg).hom
      AreHomotopic γ α →
      let π := lTopInverseImageCoeffProj spaces.{u}
      ∀ t : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj (Over.mk π),
      let t' := t ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion C)
      let F := (actualSliceOppositeCoefficientFamily (ψ := ψ) (𝟙 B) t').left.hom
      let δ := lift (𝟙 B) (SSet.const (ULift.up (opObjEquiv.symm K))) ≫ F
      let p₁ := MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) Z
      let L := Over.mk (pullback.snd lTopOverInitialProj.{u} δ)
      let p₀ := lTopArrowInitialEvalZero.{u}.left
      let ev := (lTopSpacesEvalAt K).left
      let M := (Over.pullback b).obj (Over.mk (pullback.snd p₀ ev ≫ π))
      ∃ (E : U.obj (spaceSliceTopos K).op ⟶ U.obj X.op)
        (ρ : Over.mk (lTopInverseImageCoeffProj X) ⟶ Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K)))
        (f' : Q ⟶ M) (a : Q.left ⟶ (lTopArrowFinalOverInitialSub.{u} : SSet.{u + 2})) (w : Q ⟶ L),
        let f := s ≫ (Over.pullback b).map ρ ≫ (Over.pullback b).map (lTopSliceSectionComparison K)
        AreHomotopic (spaceSliceOppositeUnit K ≫ E)
          (opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ e) ≫ (uliftOpIso X).inv) ∧
        ρ ≫ lTopInverseImageCoefficientInclusion (spaceSliceTopos K) = j ≫ coefficientProjectionPre E Z ∧
        RightFibrationPointwiseEquivalence f ∧ SimplicialHomotopicOver f' f ∧
        f'.left ≫ pullback.fst (pullback.snd p₀ ev ≫ π) b ≫ pullback.snd p₀ ev =
          Q.hom ≫ t.left ≫ pullback.fst π b ∧
        a ≫ lTopArrowFinalToArrowInitial.{u}.left =
          f'.left ≫ pullback.fst (pullback.snd p₀ ev ≫ π) b ≫ pullback.fst p₀ ev ∧
        RightFibrationPointwiseEquivalence w ∧
        (RightFibrationPointwiseEquivalence (actualSliceClassifierSliceMap ψ K) ↔
          IsFinal L.left (w.left.app (op ⦋0⦌) u)) ∧
        w.left ≫ pullback.fst lTopOverInitialProj.{u} δ =
          a ≫ lTopArrowFinalEvalZero.{u}.left ≫
            (coefficientProjectionPointIso lTopOverInitialMarked.{u}).hom.left ≫
            (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι ∧
        let y := (a ≫ lTopArrowFinalToArrowInitial.{u}.left ≫
          lTopInitialArrowCoefficientInclusion.{u}.left).app (op ⦋0⦌) u
        ∃ h : (SSet.const (p₁.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 2}) ⟶ _) =
            SSet.const (p.app (op ⦋0⦌) v),
          AreHomotopic (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} y ≫ (pullback.congrHom rfl h).hom)
            (opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ γ) ≫ J) := by
  intro C B U d P q k k₀ b Q D X Z₀ W Z p j QL u I i R x A s d₀ e α v G V hs hd₀ hG J hJ h
    g n z hg γ hγ π t t' F δ p₁ L p₀ ev M
  have hZ := cartesianClassifierPullback_rlp (actualSliceRawClassifierDiagram ψ)
  let : InnerFibration Z₀.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z₀.hom.hom k₀)
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
  have hQ : rightFibrations Q.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  obtain ⟨E, ρ, _, hArrow, hρ, _, hPair⟩ :=
    exists_actualSlicePointwiseCanonicalSectionComparison ψ K s d₀ e hs hd₀ hG J hJ h
  obtain ⟨f', a, w, H, hw, hsp, ha, hp⟩ := exists_actualSliceSpecifiedUniversalSections ψ K hQ t _ hPair
  obtain ⟨hy, hEval⟩ := areHomotopic_specifiedMarkedArrow_at_vertex b K X u s E ρ hρ f' a H ha
  have hFinal : RightFibrationPointwiseEquivalence (actualSliceClassifierSliceMap ψ K) ↔
      IsFinal L.left (w.left.app (op ⦋0⦌) u) := by
    let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    let : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
    have hL : rightFibrations L.hom := rightFibrations.pullback_snd _ _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    have hQL : rightFibrations QL.hom := rightFibrations.pullback_snd _ _
      (rightFibrations_lTopInverseImageCoeffProj X (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K))
    let : InnerFibration Q.hom := ⟨rightFibrations_le_innerFibrations _ hQ⟩
    let : InnerFibration L.hom := ⟨rightFibrations_le_innerFibrations _ hL⟩
    let : InnerFibration QL.hom := ⟨rightFibrations_le_innerFibrations _ hQL⟩
    let : Q.left.Quasicategory := quasicategory_of_innerFibration Q.hom
    let : L.left.Quasicategory := quasicategory_of_innerFibration L.hom
    let : QL.left.Quasicategory := quasicategory_of_innerFibration QL.hom
    have hs' := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence s hQ hQL).1 hs
    have hw' := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence w hQ hL).1 hw
    refine (rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_iff_isFinal_markedImage
      ψ K s hs).trans ?_
    exact ((SimplicialMap.isHFinal_iff_isFinal (s.left.app (op ⦋0⦌) u)).symm.trans
      (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hs' u)).trans
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hw' u).symm.trans
          (SimplicialMap.isHFinal_iff_isFinal _))
  refine ⟨E, ρ, f', a, w, hArrow, hρ, hPair, H, hsp, ha, hw, hFinal, hp, hy, hEval.trans ((hArrow.comp_right G).trans ?_)⟩
  have hRev := areHomotopic_normalized_reversed_graph (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv e α γ
    ((HigherToposTheory.ToposShape.uliftOpIso X).inv ≫ G) J h hγ
  rw [Category.assoc]
  exact hRev

end
end HigherToposTheory.ToposShape
