module

public import HigherToposTheory.Chapter7.ToposShape.SpacesSliceClassifier
public import HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter7.ToposShape.UniversalClassifierIdentityCoeff
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients

/-!
# Opposite coefficient diagrams for the actual slices of spaces

The coefficient right fibration for the original slice classifier can be
compared over all spaces with the coefficient right fibration for the marked
opposite-fibre chart. The coefficient in that chart is the opposite of the
original coefficient category.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.ToposShape HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

/-- The map from the space diagram to the marked coefficient base obtained
from the original slice classifier. -/
@[expose] def actualSliceOppositeBase
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :
    sliceClassifierSpaces.{u} ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  opFunctorCompOpFunctorIso.inv.app sliceClassifierSpaces.{u} ≫ opFunctor.map ψ

/-- The marked classifier reverses the fibre categories of the original
slice classifier while keeping the same base. -/
theorem actualSliceOppositeBase_classifier
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) :
    actualSliceOppositeBase ψ ≫ lTopOppositeClassifier.{u} ≫ catInfinity.oppositeIso.hom =
      oppositeOfClassifier (ψ ≫ LTop.{u}.ι ≫ catInfinityOpposite.{u + 1}) := by
  simp only [actualSliceOppositeBase, lTopOppositeClassifier, oppositeOfClassifier,
    Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The source of the marked coefficient evaluation, on the exact slice base,
is the marked classifier obtained by reversing the fibre categories. -/
private def actualSliceOppositeMarkedBaseChange {T : SSet.{u + 2}}
    (b : T ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    (Over.pullback (MarkedSSet.sharp.map b)).obj lTopMarkedFibration.{u} ≅
      cartesianClassifierPullback (b ≫ lTopOppositeClassifier.{u}) := by
  let q := lTopOppositeClassifier.{u}
  let Z := ambientMarkedUniversalProjection.{u + 1}
  let k := catInfinity.oppositeIso.{u + 1}.hom
  have h₁ : MarkedSSet.sharp.map b ≫ MarkedSSet.sharp.map (q ≫ k) =
      MarkedSSet.sharp.map ((b ≫ q) ≫ k) := by
    rw [← Functor.map_comp, Category.assoc]
  let e := pullbackLeftPullbackSndIso Z.hom (MarkedSSet.sharp.map (q ≫ k))
      (MarkedSSet.sharp.map b) ≪≫
    pullback.congrHom (rfl : Z.hom = Z.hom) h₁
  refine Over.isoMk e ?_
  change e.hom ≫ pullback.snd .. = pullback.snd ..
  dsimp only [e, Iso.trans_hom]
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_snd]

private def actualSliceOppositeCoefficientBaseChange {T : SSet.{u + 2}}
    (b : T ⟶ (LTop.{u} : SSet.{u + 2}).op) (K : SSet.{u + 2}) :
    let Z := cartesianClassifierPullback (b ≫ lTopOppositeClassifier.{u})
    (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection K lTopMarkedFibration.{u})) ≅
      Over.mk (MarkedSSet.coefficientProjection K Z) :=
  coefficientProjectionBaseChangeIso K lTopMarkedFibration.{u} b ≪≫
    (MarkedSSet.coefficientOverFunctor _ K).mapIso (actualSliceOppositeMarkedBaseChange b)

private abbrev oppositeCoefficient.{w} (D : SmallQuasicategory.{w}) : SmallQuasicategory.{w} :=
  catInfinity.vertexEquiv (opObjEquiv ( (opFunctor.map catInfinityOpposite.{w}).app
    (op ⦋0⦌) (categoricalClassifierVertex D)))

set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrationZigzag_oppositeClassifierCoefficients.{w}
    {B : SSet.{w + 1}} [B.Quasicategory]
    (χ : B ⟶ catInfinity.{w}.op) (D : SmallQuasicategory.{w}) :
    let q := opFunctor.map catInfinityOpposite.{w}
    RightFibrationZigzag
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D)
        (cartesianClassifierPullback χ)))
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift (oppositeCoefficient D))
        (cartesianClassifierPullback (χ ≫ q)))) := by
  intro q
  let Cat := catInfinity.{w}.op
  let : Cat.Quasicategory := quasicategory_op
  let x : (Δ[0] : SSet.{w + 1}) ⟶ Cat := SSet.const (categoricalClassifierVertex D)
  let y : (Δ[0] : SSet.{w + 1}) ⟶ Cat := SSet.const (categoricalClassifierVertex (oppositeCoefficient D))
  have hxy : x ≫ q = y := by
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    dsimp only [oppositeCoefficient, categoricalClassifierVertex]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let a := simplicialOvercategoryProjection x
  let b := simplicialOvercategoryProjection y
  let iso := eqToIso (congrArg (fun v : Δ[0] ⟶ Cat ↦ simplicialOvercategory v) hxy)
  have isoProj {v₀ v₁ : (Δ[0] : SSet.{w + 1}) ⟶ Cat} (e : v₀ = v₁) :
      (eqToIso (congrArg (fun v ↦ simplicialOvercategory v) e)).hom ≫
        simplicialOvercategoryProjection v₁ = simplicialOvercategoryProjection v₀ := by
    subst v₁
    simp
  let f := simplicialOvercategoryPostcomp x q ≫ iso.hom
  let P := classifierCoefficientOver χ D
  let P' := classifierCoefficientOver (χ ≫ q) (oppositeCoefficient D)
  let Q := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D) (cartesianClassifierPullback χ))
  let Q' := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift (oppositeCoefficient D))
    (cartesianClassifierPullback (χ ≫ q)))
  have hq : categoricalEquivalences q := (categoricalEquivalences_op_iff _).2 catInfinityOpposite_equivalence
  have hfold : a ≫ q = f ≫ b := by
    change simplicialOvercategoryProjection x ≫ q =
      (simplicialOvercategoryPostcomp x q ≫ iso.hom) ≫ simplicialOvercategoryProjection y
    rw [Category.assoc, isoProj hxy, simplicialOvercategoryPostcomp_projection]
  have hbase : χ ≫ q = 𝟙 B ≫ (χ ≫ q) := (Category.id_comp _).symm
  let aMap := pullback.map a χ b (χ ≫ q) f (𝟙 B) q hfold hbase
  have hM₀ : aMap ≫ pullback.fst b (χ ≫ q) = pullback.fst a χ ≫ f :=
    pullback.lift_fst _ _ _
  have hM₁ : aMap ≫ pullback.snd b (χ ≫ q) = pullback.snd a χ ≫ 𝟙 B :=
    pullback.lift_snd _ _ _
  let m : P ⟶ P' := Over.homMk aMap (hM₁.trans (Category.comp_id _))
  have hRa := isRightFibration_simplicialOvercategoryProjection x
  have hRb := isRightFibration_simplicialOvercategoryProjection y
  have hCatF : categoricalEquivalences f := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_simplicialOvercategoryPostcomp x q hq)
    (categoricalEquivalences.of_isIso iso.hom)
  have hCat : categoricalEquivalences aMap :=
    categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback a χ).flip
      (IsPullback.of_hasPullback b (χ ≫ q)).flip
      (quasicategoryIsofibrations_of_isRightFibration hRa)
      (quasicategoryIsofibrations_of_isRightFibration hRb)
      hbase hfold (categoricalEquivalences.of_isIso _) hq
      hCatF hM₁ hM₀
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _
    ((isRightFibration_iff_rightFibrations _).1 hRa)
  have hP' : rightFibrations P'.hom := rightFibrations.pullback_snd _ _
    ((isRightFibration_iff_rightFibrations _).1 hRb)
  have hQ : rightFibrations Q.hom :=
    MarkedSSet.rightFibrations_coefficientProjection _ _ (cartesianClassifierPullback_rlp χ)
  have hQ' : rightFibrations Q'.hom :=
    MarkedSSet.rightFibrations_coefficientProjection _ _ (cartesianClassifierPullback_rlp (χ ≫ q))
  have hM : RightFibrationPointwiseEquivalence m :=
    (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m hP hP').2
      (.of_categoricalEquivalences _ hCat)
  exact ((RightFibrationZigzag.of_pointwise hP hQ _
      (rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap χ D)).symm.trans
    (RightFibrationZigzag.of_pointwise hP hP' m hM)).trans
    (RightFibrationZigzag.of_pointwise hP' hQ' _
      (rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap (χ ≫ q) (oppositeCoefficient D)))

set_option backward.isDefEq.respectTransparency false in
/-- Equivalent target points give equivalent representable right fibrations
over the same quasicategory. -/
theorem rightFibrationZigzag_overcategory_of_homotopic_points
    {C : SSet.{v}} [C.Quasicategory] {x₀ x₁ : C _⦋0⦌}
    (h : AreHomotopic (SSet.const x₀ : (Δ[0] : SSet.{v}) ⟶ C) (SSet.const x₁)) :
    RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{v}) ⟶ C)))
      (Over.mk (simplicialOvercategoryProjection (SSet.const x₁ : (Δ[0] : SSet.{v}) ⟶ C))) := by
  let x : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x₀
  let x' : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x₁
  let p := simplicialOvercategoryProjection x
  let p' := simplicialOvercategoryProjection x'
  obtain ⟨e, he₀, he₁, he⟩ := exists_equivalenceEdge_of_areHomotopic_const h
  let T := Over.mk (simplicialOvercategoryProjection e)
  let P := Over.mk p
  let P' := Over.mk p'
  have isoProj {z₀ z₁ : C _⦋0⦌} (h : z₀ = z₁) :
      (eqToIso (congrArg (fun z ↦ simplicialOvercategory
        (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) h)).hom ≫
        simplicialOvercategoryProjection (SSet.const z₁) =
          simplicialOvercategoryProjection (SSet.const z₀) := by
    subst z₁
    simp
  let e₀ := eqToIso (congrArg (fun z ↦ simplicialOvercategory
    (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) he₀)
  let e₁ := eqToIso (congrArg (fun z ↦ simplicialOvercategory
    (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) he₁)
  let f : T ⟶ P := Over.homMk (overEdgeToSource e ≫ e₀.hom) (by
    change (overEdgeToSource e ≫ e₀.hom) ≫ p = simplicialOvercategoryProjection e
    rw [Category.assoc, isoProj he₀, overEdgeToSource, simplicialOvercategoryRestrict_projection])
  let f' : T ⟶ P' := Over.homMk (overEdgeToTarget e ≫ e₁.hom) (by
    change (overEdgeToTarget e ≫ e₁.hom) ≫ p' = simplicialOvercategoryProjection e
    rw [Category.assoc, isoProj he₁, overEdgeToTarget, simplicialOvercategoryRestrict_projection])
  have hg₀ : categoricalEquivalences f.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overEdgeToSource e) (categoricalEquivalences.of_isIso e₀.hom)
  have hg₁ : categoricalEquivalences f'.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overEdgeToTarget_of_invStruct_local e he)
    (categoricalEquivalences.of_isIso e₁.hom)
  have hT : rightFibrations T.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hP : rightFibrations P.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hP' : rightFibrations P'.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  exact (RightFibrationZigzag.of_pointwise hT hP f
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hT hP).2
      (.of_categoricalEquivalences _ hg₀))).symm.trans (RightFibrationZigzag.of_pointwise hT hP' f'
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hT hP').2
      (.of_categoricalEquivalences _ hg₁)))

set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrationZigzag_coefficient_of_equivalent_vertices.{w}
    {B : SSet.{w + 1}} (χ : B ⟶ catInfinity.{w}.op) (D D' : SmallQuasicategory.{w})
    (h : AreHomotopic (SSet.const (categoricalClassifierVertex D) : (Δ[0] : SSet.{w + 1}) ⟶ _)
      (SSet.const (categoricalClassifierVertex D'))) :
    RightFibrationZigzag
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D) (cartesianClassifierPullback χ)))
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D') (cartesianClassifierPullback χ))) := by
  let Cat := catInfinity.{w}.op
  let : Cat.Quasicategory := quasicategory_op
  let x : (Δ[0] : SSet.{w + 1}) ⟶ Cat := SSet.const (categoricalClassifierVertex D)
  let x' : (Δ[0] : SSet.{w + 1}) ⟶ Cat := SSet.const (categoricalClassifierVertex D')
  let p := simplicialOvercategoryProjection x
  let p' := simplicialOvercategoryProjection x'
  let P := Over.mk p
  let P' := Over.mk p'
  have hP : rightFibrations P.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hP' : rightFibrations P'.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hZ := (rightFibrationZigzag_overcategory_of_homotopic_points h).baseChange χ
  have hQ := MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift D)
    (cartesianClassifierPullback χ) (cartesianClassifierPullback_rlp χ)
  have hQ' := MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift D')
    (cartesianClassifierPullback χ) (cartesianClassifierPullback_rlp χ)
  exact ((RightFibrationZigzag.of_pointwise (rightFibrations.pullback_snd _ _ hP) hQ _
    (rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap χ D)).symm.trans hZ).trans
      (RightFibrationZigzag.of_pointwise (rightFibrations.pullback_snd _ _ hP') hQ' _
        (rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap χ D'))

private theorem oppositeCoefficient_vertex.{w} (D : SmallQuasicategory.{w}) :
    AreHomotopic
      (SSet.const (categoricalClassifierVertex (oppositeCoefficient D)) :
        (Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w}.op)
      (SSet.const (categoricalClassifierVertex (oppositeQuasicategory D))) := by
  let point : (Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w} :=
    SSet.const (catInfinity.vertexEquiv.symm D)
  have hOpp := areHomotopic_const_comp_catInfinityOpposite (T := (Δ[0] : SSet.{w + 1})) D
  have hL : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (point ≫ catInfinityOpposite.{w}) =
      SSet.const (categoricalClassifierVertex (oppositeCoefficient D)) := by
    rw [Functor.map_comp, ← Category.assoc]
    have h : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map point =
        SSet.const (categoricalClassifierVertex D) := by
      dsimp only [point]
      rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    rw [h, SSet.const_comp]
    refine congrArg SSet.const ?_
    dsimp only [oppositeCoefficient, categoricalClassifierVertex]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hR : (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map
      (SSet.const (catInfinity.vertexEquiv.symm (oppositeQuasicategory D)) :
        (Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w}) =
      SSet.const (categoricalClassifierVertex (oppositeQuasicategory D)) := by
    rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  rw [← hL, ← hR]
  exact hOpp.op.comp_left (stdSimplex.opIso ⦋0⦌).inv

private theorem rightFibrationZigzag_literalOppositeCoefficients.{w}
    {B : SSet.{w + 1}} [B.Quasicategory]
    (χ : B ⟶ catInfinity.{w}.op) (D : SmallQuasicategory.{w}) :
    let q := opFunctor.map catInfinityOpposite.{w}
    RightFibrationZigzag
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D)
        (cartesianClassifierPullback χ)))
      (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift (oppositeQuasicategory D))
        (cartesianClassifierPullback (χ ≫ q)))) :=
  (rightFibrationZigzag_oppositeClassifierCoefficients χ D).trans
    (rightFibrationZigzag_coefficient_of_equivalent_vertices _ _ _ (oppositeCoefficient_vertex D))

/-- The full coefficient right fibrations of the original certified space
classifier and its marked opposite-fibre chart are related over any test
diagram of spaces. The constant coefficient category changes from spaces to its
literal opposite. -/
theorem rightFibrationZigzag_actualSliceOppositeSpacesCoefficients
    {T : SSet.{u + 2}} [T.Quasicategory]
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (d : T ⟶ sliceClassifierSpaces.{u}) :
    let B := sliceClassifierSpaces.{u}
    let b := d ≫ actualSliceOppositeBase ψ
    let χ := b ≫ SSet.opFunctor.map LTop.{u}.ι
    let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
    RightFibrationZigzag
      (Over.mk (MarkedSSet.coefficientProjection B (cartesianClassifierPullback χ)))
      ((Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}))) := by
  intro B b χ K
  let D : SmallQuasicategory.{u + 1} := ⟨spaces.{u}, inferInstance⟩
  have hχ : χ ≫ opFunctor.map catInfinityOpposite.{u + 1} = b ≫ lTopOppositeClassifier.{u} := by
    change (b ≫ SSet.opFunctor.map LTop.{u}.ι) ≫ opFunctor.map catInfinityOpposite.{u + 1} =
      b ≫ SSet.opFunctor.map (LTop.{u}.ι ≫ catInfinityOpposite.{u + 1})
    rw [Functor.map_comp, Category.assoc]
  have hZig := rightFibrationZigzag_literalOppositeCoefficients χ D
  change RightFibrationZigzag (Over.mk (MarkedSSet.coefficientProjection B (cartesianClassifierPullback χ)))
    (Over.mk (MarkedSSet.coefficientProjection K
      (cartesianClassifierPullback (χ ≫ opFunctor.map catInfinityOpposite.{u + 1})))) at hZig
  rw [hχ] at hZig
  let e := actualSliceOppositeCoefficientBaseChange b K
  have hMarked := MarkedSSet.rightFibrations_coefficientProjection K _
    (cartesianClassifierPullback_rlp (b ≫ lTopOppositeClassifier.{u}))
  have hPulled := rightFibrations.pullback_snd (MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}) b
    (MarkedSSet.rightFibrations_coefficientProjection K _ rlp_lTopMarkedFibration.{u})
  have hIso : SimplicialMap.IsCategoricalEquivalence e.inv.left :=
    .of_isIso ((Over.forget T).mapIso e).inv
  exact hZig.trans (RightFibrationZigzag.of_pointwise hMarked hPulled e.inv
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hMarked hPulled).2 hIso))

end
end HigherToposTheory.ToposShape
