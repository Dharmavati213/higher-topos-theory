module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceAttachedClassifier
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceAttachedComparison
public import HigherToposTheory.Chapter7.ToposShape.CoefficientFiberCoreComparison
import all HigherToposTheory.Chapter7.ToposShape.SliceShapeRepresentability
import HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalInitialArrows
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.UniversalColimitsClassification
import all HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter5.HomotopyReflection
import all HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# The actual classifier fiber on the mapping space

The strict source isomorphism and the marked coefficient core restrict
the original evaluation at K. The arrows of the geometric classifier
land in inverse-image functors. Their comparison on the attached pair
therefore gives an equivalence on the entire mapping space.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem attachedFiber_pre {B P C X : SSet.{v}} (p : P ⟶ B)
    {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : (Δ[0] : SSet.{v}) ⟶ B)
    (M : Over.mk p ⟶ rawCoefficientObject X Z)
    (g : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj (Over.mk p))
      (MarkedSSet.flat.obj C) ⟶ Z) (e : C ⟶ X)
    (h : SimplicialHomotopicOver (M ≫ coefficientProjectionPre e Z)
      (actualSliceMarkedGraphTranspose C (Over.mk p) Z g)) :
    let W := pullback Z.hom.hom s
    let a := ((Over.pullback s).map M).left ≫ (coefficientFiberCoreIso X Z hZ s).hom ≫
      (equivalenceCore ((ihom X).obj W)).ι
    ∃ V : pullback p s ⊗ C ⟶ W,
      V ≫ pullback.fst Z.hom.hom s = (pullback.fst p s ▷ C) ≫ g.left.hom ∧
      AreHomotopic ((β_ (pullback p s) C).hom ≫ uncurry (a ≫ (MonoidalClosed.pre e).app W)) V := by
  intro W a
  let n := actualSliceMarkedGraphTranspose C (Over.mk p) Z g
  let L := (coefficientFiberCoreIso C Z hZ s).hom
  let i := (equivalenceCore ((ihom C).obj W)).ι
  let b := ((Over.pullback s).map n).left ≫ L ≫ i
  have hCart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration Z.hom.hom := hCart.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : ((ihom C).obj W).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (equivalenceCore ((ihom C).obj W) : SSet.{v}).KanComplex := equivalenceCore_kanComplex _
  obtain ⟨H, _⟩ := h.baseChange s
  have hHom := (areHomotopic_of_homotopy_kan (homotopyPostcomp L H)).comp_right i
  have hE : AreHomotopic (a ≫ (MonoidalClosed.pre e).app W) b := by
    unfold a b
    unfold L i at *
    simp only [Functor.map_comp, Over.comp_left, Category.assoc] at hHom
    rw [reassoc_of% coefficientFiberCoreIso_natural_pre e Z hZ s, equivalenceCoreMap_ι] at hHom
    simpa only [Category.assoc] using hHom
  refine ⟨(β_ (pullback p s) C).hom ≫ uncurry b, ?_, (areHomotopic_uncurry hE).comp_left _⟩
  let j := pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
    (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj B)))
  let d := (MarkedSSet.markedCore _).ι ≫ j.hom ≫
    (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι
  have hg : g.left.hom = (β_ P C).hom ≫ uncurry (n.left ≫ d) := by
    have he : ((MarkedSSet.coefficientOverHomEquiv C (Over.mk p) Z).symm n).left.hom = g.left.hom :=
      congrArg (fun z ↦ z.left.hom) ((MarkedSSet.coefficientOverHomEquiv C (Over.mk p) Z).symm_apply_apply g)
    rw [← he, markedCoefficientFamily_formula, MarkedSSet.sharpFamily_apply, MarkedSSet.comp_hom]
    congr 1
  have hn : ((Over.pullback s).map n).left ≫ pullback.fst (MarkedSSet.coefficientProjection C Z) s =
      pullback.fst p s ≫ n.left := pullback.lift_fst _ _ _
  have hb : b ≫ (ihom C).map (pullback.fst Z.hom.hom s) = pullback.fst p s ≫ n.left ≫ d := by
    unfold b L i
    rw [Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst, ← Category.assoc, hn,
      Category.assoc]
    rfl
  rw [Category.assoc, ← uncurry_natural_right, hb, uncurry_natural_left, hg,
    ← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem strictMappingFiberIso (K L : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
    let A := (Δ[0] : SSet.{u + 1})
    let a := arrowEndpoint C 0
    let _d : A ⟶ C := SSet.const K
    let Q := fixedTargetArrowFiber (SSet.const L : A ⟶ C)
    let o : Q ⟶ E := pullback.fst _ _
    let T := cylinderMappingFiber K L
    let m : T ⟶ E := pullback.fst _ _
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let s : (Δ[0] : SSet.{u + 2}) ⟶ U.obj C := SSet.const (ULift.up K)
    ∀ b : T ⟶ Q, b ≫ o = m → b ≫ o ≫ a = SSet.const K →
      ∃ β : U.obj T ≅ pullback (U.map (o ≫ a)) s,
        β.hom ≫ pullback.fst _ _ = U.map b := by
  intro C E A a d Q o T m U s b hb ha
  let p := o ≫ a
  let F := pullback p d
  let i := pullback.fst p d
  have h₀ : i ≫ o ≫ a = SSet.const K := by
    change i ≫ p = _
    unfold i
    rw [pullback.condition, SSet.comp_const]
  have h₁ : i ≫ o ≫ arrowEndpoint C 1 = SSet.const L := by
    unfold o
    rw [pullback.condition, SSet.comp_const, SSet.comp_const]
  let f : T ⟶ F := pullback.lift b (stdSimplex.isTerminalObj₀.from _) (by
    change b ≫ o ≫ a = _ ≫ SSet.const K
    rw [ha, SSet.comp_const])
  have hf : f ≫ i = b := pullback.lift_fst _ _ _
  have hw : (i ≫ o) ≫ arrowEndpoints C = SSet.const (K,L) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [arrowEndpoints, Category.assoc, lift_fst, Category.assoc, SSet.const_comp]
      exact h₀
    · rw [arrowEndpoints, Category.assoc, lift_snd, Category.assoc, SSet.const_comp]
      exact h₁
  let g : F ⟶ T := pullback.lift (i ≫ o) (stdSimplex.isTerminalObj₀.from _) (by
    rw [hw, SSet.comp_const])
  have hg : g ≫ m = i ≫ o := pullback.lift_fst _ _ _
  let e : T ≅ F := ⟨f,g,by
    apply pullback.hom_ext
    · rw [Category.assoc, hg, ← Category.assoc, hf, hb, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _,by
    apply pullback.hom_ext
    · rw [Category.assoc, hf, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hb, hg]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hs : (uliftStdIso.{u + 1,u + 2} ⦋0⦌).inv ≫ U.map d = s := by
    apply SSet.yonedaEquiv.injective
    rfl
  refine ⟨U.mapIso e ≪≫ uliftFiberIso p d ≪≫ pullback.congrHom (rfl : U.map p = U.map p) hs, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id, uliftFiberIso_hom_fst]
  exact (U.map_comp f i).symm.trans (congrArg U.map hf)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_classifierFiberFamily {T D A F : SSet.{v}} [F.Quasicategory]
    {Y W : SSet.{v + 1}} [W.Quasicategory] (N : D ⟶ A) (V : T ⊗ D ⟶ F) :
    let U := SSet.uliftFunctor.{v + 1, v}
    ∀ (r : U.obj T ⟶ (ihom Y).obj W) (e : U.obj A ⟶ Y) (J : U.obj F ⟶ W),
      categoricalEquivalences J →
      AreHomotopic ((β_ (U.obj T) (U.obj D)).hom ≫
        uncurry (r ≫ (MonoidalClosed.pre (U.map N ≫ e)).app W))
        ((Functor.Monoidal.μIso U T D).hom ≫ U.map V ≫ J) →
      ∃ (j : W ⟶ U.obj F) (f : T ⟶ (ihom A).obj F),
        categoricalEquivalences j ∧
        (Functor.Monoidal.μIso U T A).hom ≫ U.map ((β_ T A).hom ≫ uncurry f) =
          (β_ (U.obj T) (U.obj A)).hom ≫ uncurry (r ≫ (MonoidalClosed.pre e).app W) ≫ j ∧
        AreHomotopic (f ≫ (MonoidalClosed.pre N).app F) (curry ((β_ D T).hom ≫ V)) := by
  intro U r e J hJ h
  let : (U.obj F).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨j, hj, hj'⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hJ
  have he : categoricalEquivalences j := (categoricalEquivalences_iff_exists_inverse j).2 ⟨J,hj',hj⟩
  have hi : AreHomotopic (J ≫ j) (𝟙 (U.obj F)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hj
  let R := (β_ (U.obj T) (U.obj A)).hom ≫ uncurry (r ≫ (MonoidalClosed.pre e).app W) ≫ j
  obtain ⟨w, hw⟩ := fullyFaithfulSSetULift.map_surjective ((Functor.Monoidal.μIso U T A).inv ≫ R)
  let f := curry ((β_ A T).hom ≫ w)
  have hw' : (Functor.Monoidal.μIso U T A).hom ≫ U.map w = R := by
    rw [hw, Iso.hom_inv_id_assoc]
  refine ⟨j, f, he, ?_, ?_⟩
  · unfold f
    rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    exact hw'
  have hR : (U.obj T ◁ U.map N) ≫ R =
      ((β_ (U.obj T) (U.obj D)).hom ≫ uncurry (r ≫ (MonoidalClosed.pre (U.map N ≫ e)).app W)) ≫ j := by
    unfold R
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
      uncurry_pre_app, uncurry_pre_app, comp_whiskerRight]
    simp only [Category.assoc]
  let μ := Functor.Monoidal.μIso U T D
  have hM : μ.hom ≫ U.map ((T ◁ N) ≫ w) = (U.obj T ◁ U.map N) ≫ R := by
    have hμ : μ.hom ≫ U.map (T ◁ N) =
        (U.obj T ◁ U.map N) ≫ (Functor.Monoidal.μIso U T A).hom :=
      (Functor.LaxMonoidal.μ_natural_right U T N).symm
    rw [Functor.map_comp, ← Category.assoc, hμ,
      Category.assoc, hw']
  have hV : AreHomotopic (μ.hom ≫ U.map ((T ◁ N) ≫ w)) (μ.hom ≫ U.map V) := by
    rw [hM, hR]
    refine (h.comp_right j).trans ?_
    simpa only [μ, Category.assoc, Category.comp_id] using hi.comp_left (μ.hom ≫ U.map V)
  have hU : AreHomotopic (U.map ((T ◁ N) ≫ w)) (U.map V) := by
    simpa only [Iso.inv_hom_id_assoc] using hV.comp_left μ.inv
  have hh := areHomotopic_curry (hU.of_uliftFunctor_map.comp_left (β_ D T).hom)
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc] at hh
  unfold f
  rw [← curry_uncurry (curry _ ≫ _), uncurry_pre_app, uncurry_curry]
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem inverseImage_actualClassifierEvaluation
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (L : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let t : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up L)
    let b := actualSliceOppositeBase ψ
    let χ := actualSliceRawClassifierDiagram ψ
    let X := actualSliceRawClassifierCoefficient ψ L
    let R := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (t ≫ b)))
    let m := actualSliceClassifierForgetToRawCoefficient ψ L ≫ classifierCoefficientComparisonOver χ X
    ∀ z : R.left _⦋0⦌,
      let F := coefficientVertexFunctor (cartesianClassifierPullback_rlp χ) (m.left.app (op ⦋0⦌) z)
      PresheafAmbient.PreservesSmallColimits.{u} F ∧ IsLeftExact F := by
  intro B t b χ X R m z F
  let a := actualSliceClassifierForgetToRawCoefficient ψ L
  apply (inverseImage_coefficient_iff_mem_LTop_overVertexEdge b X
    (isInfinityTopos_actualSliceRawClassifierCoefficient ψ L) (a.left.app (op ⦋0⦌) z)).2
  let v := SSet.opFunctor.map LTop.{u}.ι
  let w := categoricalClassifierVertex X
  let p := simplicialOvercategoryProjection (t ≫ b)
  let q := simplicialOvercategoryProjection (SSet.const w : Δ[0] ⟶ catInfinity.{u + 1}.op)
  let h : (t ≫ b) ≫ v = SSet.const w := (Category.assoc _ _ _).trans (actualSliceRawClassifierPoint_eq ψ L)
  let r := simplicialOvercategoryPostcomp (t ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory h)
  let y := (pullback.fst p b).app (op ⦋0⦌) z
  have ha : a.left ≫ pullback.fst q χ = pullback.fst p b ≫ r := pullback.lift_fst _ _ _
  let l := (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (t ≫ b) y).val
  have he : overVertexEdge w ((pullback.fst q χ).app (op ⦋0⦌) (a.left.app (op ⦋0⦌) z)) = l ≫ v := by
    have hz : (pullback.fst q χ).app (op ⦋0⦌) (a.left.app (op ⦋0⦌) z) = r.app (op ⦋0⦌) y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌)) z
    rw [hz, overVertexEdge, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    unfold r
    rw [simplicialOvercategoryHomEquiv_postcomp_eqToHom h, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact (Category.assoc _ _ _).symm
  change SSet.yonedaEquiv (opEdgeMap (overVertexEdge w
    ((pullback.fst q χ).app (op ⦋0⦌) (a.left.app (op ⦋0⦌) z))) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u+1}) ∈ _
  rw [he]
  have hL : opEdgeMap (l ≫ v) ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
      opEdgeMap l ≫ SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫ LTop.{u}.ι := by
    dsimp only [opEdgeMap, v]
    rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
    have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality LTop.{u}.ι
    change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map l ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map LTop.{u}.ι ≫
      SSet.opFunctorCompOpFunctorIso.hom.app largeCatInfinity.{u} = _
    rw [hNat]
    simp only [Category.assoc]
    rfl
  rw [hL, SSet.yonedaEquiv_comp]
  exact Subtype.property _

set_option backward.isDefEq.respectTransparency false in
private theorem inverseImage_in_strictCoefficientFiber
    {B X : SSet.{u + 2}} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : (Δ[0] : SSet.{u + 2}) ⟶ B)
    (z : (pullback (MarkedSSet.coefficientProjection X Z) s) _⦋0⦌) :
    let p := MarkedSSet.coefficientProjection X Z
    let y := (pullback.fst p s).app (op ⦋0⦌) z
    let W := pullback Z.hom.hom s
    let G := (functionSpaceVertexEquiv X W).symm
      (((coefficientFiberCoreIso X Z hZ s).hom.app (op ⦋0⦌) z).val)
    PresheafAmbient.PreservesSmallColimits.{u} (coefficientVertexFunctor hZ y) ∧
      IsLeftExact (coefficientVertexFunctor hZ y) ↔
    PresheafAmbient.PreservesSmallColimits.{u} G ∧ IsLeftExact G := by
  intro p y W G
  have hs : s = SSet.const (p.app (op ⦋0⦌) y) := by
    have hz := congrArg (SSet.yonedaEquiv.symm z ≫ ·) (pullback.condition (f := p) (g := s))
    rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp, ← Category.assoc,
      show SSet.yonedaEquiv.symm z ≫ pullback.snd p s = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp] at hz
    exact hz.symm
  have he (b : (Δ[0] : SSet.{u + 2}) ⟶ B) (hb : b = SSet.const (p.app (op ⦋0⦌) y))
      (r : (pullback p b) _⦋0⦌) (hr : (pullback.fst p b).app (op ⦋0⦌) r = y) :
      let D := (functionSpaceVertexEquiv X (pullback Z.hom.hom b)).symm
        (((coefficientFiberCoreIso X Z hZ b).hom.app (op ⦋0⦌) r).val)
      PresheafAmbient.PreservesSmallColimits.{u} (coefficientVertexFunctor hZ y) ∧
        IsLeftExact (coefficientVertexFunctor hZ y) ↔
      PresheafAmbient.PreservesSmallColimits.{u} D ∧ IsLeftExact D := by
    subst b
    let b : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (p.app (op ⦋0⦌) y)
    let r₀ : (pullback p b) _⦋0⦌ := SSet.yonedaEquiv
      (pullback.lift (SSet.const y) (𝟙 Δ[0]) (by unfold b; rw [SSet.const_comp, Category.id_comp]))
    have h : r = r₀ := by
      apply SSet.yonedaEquiv.symm.injective
      unfold r₀
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, hr, SSet.yonedaEquiv_symm_zero]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    subst r
    exact Iff.rfl
  exact he s hs z rfl

set_option backward.isDefEq.respectTransparency false in
private theorem uliftIhomIso_uncurry_family {T A F : SSet.{u + 1}}
    (f : T ⟶ (ihom A).obj F) :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    (β_ (U.obj T) (U.obj A)).hom ≫ uncurry (U.map f ≫ (uliftIhomIso A F).inv) =
      (Functor.Monoidal.μIso U T A).hom ≫ U.map ((β_ T A).hom ≫ uncurry f) := by
  intro U
  have hμ (X Y : SSet.{u + 1}) : (Functor.Monoidal.μIso U X Y).hom =
      (uliftProdIso.{u + 1, u + 2} X Y).inv := by
    apply (cancel_mono (uliftProdIso.{u + 1, u + 2} X Y).hom).1
    rw [Iso.inv_hom_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, uliftProdIso_hom_fst, Category.id_comp]
      exact Functor.Monoidal.μ_fst U X Y
    · rw [Category.assoc, uliftProdIso_hom_snd, Category.id_comp]
      exact Functor.Monoidal.μ_snd U X Y
  have he : U.map f ≫ (uliftIhomIso A F).inv =
      curry ((Functor.Monoidal.μIso U A T).hom ≫ U.map (uncurry f)) := by
    apply SSet.hom_ext
    rintro ⟨n⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    change (uliftIhomIso A F).inv.app (op n) (ULift.up (f.app (op n) x)) = _
    rw [uliftIhomIso_inv_app_simplex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, Functor.map_comp]
    let z := (ULift.up x : (U.obj T).obj (op n))
    have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm z)
      (curry ((Functor.Monoidal.μIso U A T).hom ≫ U.map (uncurry f)))
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    apply congrArg SSet.yonedaEquiv
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ U.map (uncurry f)) ?_
    rw [hμ]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro y
    rfl
  rw [he, uncurry_curry, Functor.map_comp U (β_ T A).hom, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ U.map (uncurry f)) ?_
  rw [hμ, hμ]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro y
  rfl

open HigherToposTheory.LeftExactInfinityCategories

set_option backward.isDefEq.respectTransparency false in
private theorem exists_liftedGeometricEvaluation {A F : SSet.{u + 1}} [A.Quasicategory] [F.Quasicategory]
    {Y W R : SSet.{u + 2}} [Y.Quasicategory] [W.Quasicategory] :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    ∀ (r : R ⟶ (ihom Y).obj W) (e : U.obj A ⟶ Y) (j : W ⟶ U.obj F),
      categoricalEquivalences e → categoricalEquivalences j →
      (∀ t : R _⦋0⦌,
        let g := (functionSpaceVertexEquiv Y W).symm (r.app (op ⦋0⦌) t)
        PresheafAmbient.PreservesSmallColimits.{u} g ∧ IsLeftExact g) →
      ∃ G : R ⟶ U.obj (inverseImageFunctors A F : SSet.{u + 1}),
        G ≫ U.map (inverseImageFunctors A F).ι =
          r ≫ (MonoidalClosed.pre e).app W ≫ (ihom (U.obj A)).map j ≫ (uliftIhomIso A F).hom := by
  intro U r e j he hj hr
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj F).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let v := r ≫ (MonoidalClosed.pre e).app W ≫ (ihom (U.obj A)).map j ≫ (uliftIhomIso A F).hom
  have hV (t : R _⦋0⦌) : (v.app (op ⦋0⦌) t).down ∈ (inverseImageFunctors A F).obj (op ⦋0⦌) := by
    let g := (functionSpaceVertexEquiv Y W).symm (r.app (op ⦋0⦌) t)
    let f := fullyFaithfulSSetULift.{u + 1,u + 2}.preimage (e ≫ g ≫ j)
    have hf : U.map f = e ≫ g ≫ j := fullyFaithfulSSetULift.map_preimage _
    have hv : v.app (op ⦋0⦌) t = ULift.up (functionSpaceVertexEquiv A F f) := by
      rw [← uliftIhomIso_hom_app_vertex, hf, ← Category.assoc e g,
        ← functionSpaceVertexEquiv_post, ← functionSpaceVertexEquiv_pre]
      unfold g
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hv, mem_inverseImageFunctors]
    change IsInverseImageFunctor ((functionSpaceVertexEquiv A F).symm (functionSpaceVertexEquiv A F f))
    rw [Equiv.symm_apply_apply]
    have hg := hr t
    constructor
    · apply (preservesSmallColimits_ulift_iff.{u,u+1} _).1
      rw [hf]
      exact preservesSmallColimits_comp (preservesSmallColimits_of_categoricalEquivalences he)
        (preservesSmallColimits_comp hg.1 (preservesSmallColimits_of_categoricalEquivalences hj))
    · apply (isLeftExact_ulift_iff _).1
      rw [hf]
      exact (isLeftExact_of_categoricalEquivalences he).comp
        (hg.2.comp (isLeftExact_of_categoricalEquivalences hj))
  have hMem (d : SimplexCategoryᵒᵖ) (σ : R.obj d) :
      (v.app d σ).down ∈ (inverseImageFunctors A F).obj d := by
    obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq A F
    rw [hP]
    intro k
    have hv := hV (R.map k.op σ)
    rw [hP, mem_fullSubcategory_obj_zero] at hv
    have hn := congrArg ULift.down (ConcreteCategory.congr_hom (v.naturality k.op) σ)
    exact (congrArg (fun x ↦ P (HomotopyCategory.mk x)) hn).mp hv
  exact ⟨liftULiftSubcomplex _ v hMem, liftULiftSubcomplex_comp_ι _ v hMem⟩

set_option backward.isDefEq.respectTransparency false in
private theorem factor_classifierFiberFamily {T A F : SSet.{u + 1}}
    {Y W R : SSet.{u + 2}} (f : T ⟶ (ihom A).obj F) :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    ∀ (p : U.obj T ⟶ R) (r : R ⟶ (ihom Y).obj W) (e : U.obj A ⟶ Y) (j : W ⟶ U.obj F)
      (G : R ⟶ U.obj (inverseImageFunctors A F : SSet.{u + 1})),
      G ≫ U.map (inverseImageFunctors A F).ι =
        r ≫ (MonoidalClosed.pre e).app W ≫ (ihom (U.obj A)).map j ≫ (uliftIhomIso A F).hom →
      (Functor.Monoidal.μIso U T A).hom ≫ U.map ((β_ T A).hom ≫ uncurry f) =
        (β_ (U.obj T) (U.obj A)).hom ≫ uncurry ((p ≫ r) ≫ (MonoidalClosed.pre e).app W) ≫ j →
      ∃ f' : T ⟶ (inverseImageFunctors A F : SSet.{u + 1}),
        f' ≫ (inverseImageFunctors A F).ι = f ∧ p ≫ G = U.map f' := by
  intro U p r e j G hG hf
  obtain ⟨f', hf'⟩ := fullyFaithfulSSetULift.map_surjective (p ≫ G)
  refine ⟨f', ?_, hf'.symm⟩
  apply fullyFaithfulSSetULift.{u + 1, u + 2}.map_injective
  rw [Functor.map_comp, hf', Category.assoc, hG]
  apply (cancel_mono (uliftIhomIso.{u + 1,u + 2} A F).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply uncurry_injective
  apply (cancel_epi (β_ (U.obj T) (U.obj A)).hom).1
  rw [uliftIhomIso_uncurry_family, hf, ← Category.assoc p, ← Category.assoc,
    uncurry_natural_right]

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the literal fiber at K, the raw represented evaluation of the
classifier, precomposed with the normalized pair, agrees with the
restriction of its Cartesian family on all of Map(K,L). This family
factors through inverse-image functors by a categorical equivalence. -/
theorem exists_actualSliceClassifierFiberComparison
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K L : spaces.{u} _⦋0⦌) (D : SSet.{u + 1}) :
    let C := spaces.{u}
    let E := (ihom (Δ[1] : SSet.{u + 1})).obj C
    let A := (Δ[0] : SSet.{u + 1})
    let a := arrowEndpoint C 0
    let F := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
    let i : F ⟶ E := pullback.fst _ _
    let Q := fixedTargetArrowFiber (SSet.const L : A ⟶ C)
    let o : Q ⟶ E := pullback.fst _ _
    let T := cylinderMappingFiber K L
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let s : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up K)
    let t : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up L)
    let S := Over.mk (U.map (o ≫ a))
    let χ := actualSliceRawClassifierDiagram ψ
    let Z := cartesianClassifierPullback χ
    let W := pullback Z.hom.hom s
    let X := actualSliceRawClassifierCoefficient ψ L
    let ρ := actualSliceOppositeBase ψ
    let R := (Over.pullback ρ).obj (Over.mk (simplicialOvercategoryProjection (t ≫ ρ)))
    let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj D))
    ∀ (c : U.obj E ⟶ Z.left.obj), c ≫ Z.hom.hom = U.map (targetEval C) →
      (∀ r : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E, HigherToposTheory.IsCartesianEdge (U.map (targetEval C)) r →
        HigherToposTheory.IsCartesianEdge Z.hom.hom (r ≫ c)) →
      categoricalEquivalences c →
      ∀ (b : T ⟶ Q) (V : T ⊗ D ⟶ F) (H : Q ⊗ D ⟶ E)
        (N : D ⟶ spaceSliceTopos L) (m : S ⟶ R) (e : U.obj (spaceSliceTopos L) ⟶ catInfinity.lift X)
        (g : G ⟶ Z),
      categoricalEquivalences e →
      b ≫ o = pullback.fst _ _ → b ≫ o ≫ a = SSet.const K →
      V ≫ i = (b ▷ D) ≫ H →
      g.left.hom = (Functor.Monoidal.μIso U Q D).hom ≫ U.map H ≫ c →
      let M := m ≫ actualSliceClassifierForgetToRawCoefficient ψ L ≫ classifierCoefficientComparisonOver χ X
      SimplicialHomotopicOver (M ≫ coefficientProjectionPre (U.map N ≫ e) Z)
        (actualSliceMarkedGraphTranspose (U.obj D) S Z g) →
      (∀ f : T ⟶ (inverseImageFunctors (spaceSliceTopos L) F : SSet.{u + 1}),
        AreHomotopic (f ≫ (inverseImageFunctors (spaceSliceTopos L) F).ι ≫ (MonoidalClosed.pre N).app F)
          (curry ((β_ D T).hom ≫ V)) → categoricalEquivalences f) →
      let hZ := cartesianClassifierPullback_rlp χ
      let Y := catInfinity.lift X
      let r := ((Over.pullback s).map M).left ≫ (coefficientFiberCoreIso Y Z hZ s).hom ≫
        (equivalenceCore ((ihom Y).obj W)).ι
      let M₀ := actualSliceClassifierForgetToRawCoefficient ψ L ≫ classifierCoefficientComparisonOver χ X
      let r₀ := ((Over.pullback s).map M₀).left ≫ (coefficientFiberCoreIso Y Z hZ s).hom ≫
        (equivalenceCore ((ihom Y).obj W)).ι
      ∃ (δ : U.obj T ≅ pullback S.hom s) (J : U.obj F ⟶ W) (j : W ⟶ U.obj F)
        (f : T ⟶ (ihom (spaceSliceTopos L)).obj F),
        δ.hom ≫ pullback.fst _ _ = U.map b ∧
        J ≫ pullback.fst _ _ = U.map i ≫ c ∧ categoricalEquivalences J ∧
        categoricalEquivalences j ∧
        (Functor.Monoidal.μIso U T (spaceSliceTopos L)).hom ≫
            U.map ((β_ T (spaceSliceTopos L)).hom ≫ uncurry f) =
          (β_ (U.obj T) (U.obj (spaceSliceTopos L))).hom ≫
            uncurry ((δ.hom ≫ r) ≫ (MonoidalClosed.pre e).app W) ≫ j ∧
        AreHomotopic (f ≫ (MonoidalClosed.pre N).app F) (curry ((β_ D T).hom ≫ V)) ∧
        ∃ f' : T ⟶ (inverseImageFunctors (spaceSliceTopos L) F : SSet.{u + 1}),
          f' ≫ (inverseImageFunctors (spaceSliceTopos L) F).ι = f ∧ categoricalEquivalences f' ∧
          ∃ G₀ : pullback R.hom s ⟶ U.obj (inverseImageFunctors (spaceSliceTopos L) F : SSet.{u + 1}),
            G₀ ≫ U.map (inverseImageFunctors (spaceSliceTopos L) F).ι =
              r₀ ≫ (MonoidalClosed.pre e).app W ≫ (ihom (U.obj (spaceSliceTopos L))).map j ≫
                (uliftIhomIso (spaceSliceTopos L) F).hom ∧
            δ.hom ≫ ((Over.pullback s).map m).left ≫ G₀ = U.map f' ∧
            categoricalEquivalences (((Over.pullback s).map m).left ≫ G₀) := by
  intro C E A a F i Q o T U B s t S χ Z W X ρ R G c hc hcCart hcEq b V H N m e g hEq hb ha hV hg M h hTest hZ Y r M₀ r₀
  obtain ⟨δ, hδ⟩ := strictMappingFiberIso K L b hb ha
  change δ.hom ≫ pullback.fst S.hom s = U.map b at hδ
  have hi : i ≫ targetEval C = SSet.const K := by
    unfold i
    rw [pullback.condition, SSet.comp_const]
  let J : U.obj F ⟶ W := pullback.lift (U.map i ≫ c) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, hc, ← Functor.map_comp, hi]
    unfold s
    rw [SSet.comp_const]
    rfl)
  have hJ : J ≫ pullback.fst _ _ = U.map i ≫ c := pullback.lift_fst _ _ _
  have hJE := categoricalEquivalences_actualStrictSliceChart hZ K c hc hcCart hcEq J hJ
  obtain ⟨V', hV', hHom⟩ := attachedFiber_pre S.hom hZ s M g (U.map N ≫ e) h
  have he : (δ.hom ▷ U.obj D) ≫ V' = (Functor.Monoidal.μIso U T D).hom ≫ U.map V ≫ J := by
    apply pullback.hom_ext
    · rw [Category.assoc, hV', ← Category.assoc, ← comp_whiskerRight, hδ, hg,
        Category.assoc, Category.assoc, hJ, ← Category.assoc (U.map V), ← Functor.map_comp, hV,
        Functor.map_comp, Category.assoc]
      exact Functor.LaxMonoidal.μ_natural_left_assoc U b D _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : F.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  let : InnerFibration Z.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have hFull : AreHomotopic ((β_ (U.obj T) (U.obj D)).hom ≫
      uncurry ((δ.hom ≫ r) ≫ (MonoidalClosed.pre (U.map N ≫ e)).app W))
      ((Functor.Monoidal.μIso U T D).hom ≫ U.map V ≫ J) := by
    rw [← he, Category.assoc δ.hom, uncurry_natural_left, ← Category.assoc,
      ← BraidedCategory.braiding_naturality_left, Category.assoc]
    exact hHom.comp_left _
  obtain ⟨j, f, hj, hf, hN⟩ := exists_classifierFiberFamily N V (δ.hom ≫ r) e J hJE hFull
  refine ⟨δ, J, j, f, hδ, hJ, hJE, hj, hf, hN, ?_⟩
  let : (spaceSliceTopos L).Quasicategory := (isInfinityTopos_spaceSliceTopos L).quasicategory
  let : Y.Quasicategory := (quasicategory_ulift_iff _).2 X.2
  have hRange (z : (pullback R.hom s) _⦋0⦌) :
      let q := (functionSpaceVertexEquiv Y W).symm (r₀.app (op ⦋0⦌) z)
      PresheafAmbient.PreservesSmallColimits.{u} q ∧ IsLeftExact q := by
    let y := ((Over.pullback s).map M₀).left.app (op ⦋0⦌) z
    apply (inverseImage_in_strictCoefficientFiber hZ s y).1
    let p := MarkedSSet.coefficientProjection Y Z
    have hM : ((Over.pullback s).map M₀).left ≫ pullback.fst p s =
        pullback.fst R.hom s ≫ M₀.left := pullback.lift_fst _ _ _
    have hy : (pullback.fst p s).app (op ⦋0⦌) y =
        M₀.left.app (op ⦋0⦌) ((pullback.fst R.hom s).app (op ⦋0⦌) z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hM (op ⦋0⦌)) z
    rw [hy]
    exact inverseImage_actualClassifierEvaluation ψ L
      ((pullback.fst R.hom s).app (op ⦋0⦌) z)
  obtain ⟨G₀, hG₀⟩ := exists_liftedGeometricEvaluation r₀ e j hEq hj hRange
  have hr : r = ((Over.pullback s).map m).left ≫ r₀ := by
    unfold r r₀ M M₀
    rw [Functor.map_comp, Over.comp_left, Category.assoc]
  rw [hr, ← Category.assoc δ.hom] at hf
  obtain ⟨f', hf', hG⟩ := factor_classifierFiberFamily f (δ.hom ≫ ((Over.pullback s).map m).left)
    r₀ e j G₀ hG₀ hf
  have hF' : categoricalEquivalences f' := by
    apply hTest
    rw [← Category.assoc, hf']
    exact hN
  rw [Category.assoc] at hG
  refine ⟨f', hf', hF', G₀, hG₀, hG, ?_⟩
  apply categoricalEquivalences.of_precomp δ.hom _ (categoricalEquivalences.of_isIso δ.hom)
  rw [hG]
  exact categoricalEquivalences_uliftFunctor_map hF'

end
end HigherToposTheory.ToposShape
