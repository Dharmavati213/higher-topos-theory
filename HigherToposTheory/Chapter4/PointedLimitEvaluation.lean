module

public import HigherToposTheory.Chapter4.PointedEvaluationTriangles
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# Evaluation of fixed-source arrows in spaces

Transport the universal family of points of `A` along the universal arrow
out of `A`. Transposing the result gives a map to the fibrewise cotensor
of the one-point arrow fibration. On each target fibre the checked
composition triangle identifies the transported family with evaluation.
-/

public section

open CategoryTheory BraidedCategory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

private abbrev liftSSet := SSet.uliftFunctor.{u + 1, u}
private abbrev lifted (A : KanCat.{u}) := liftSSet.obj A.obj
private abbrev fromSpace (A : KanCat.{u}) := fixedSourceArrows (spaces.ofKan A)
private abbrev target (A : KanCat.{u}) := fixedSourceArrowsTarget (spaces.ofKan A)
private abbrev pt := onePointSpace.{u}

private def universalPrism (A : KanCat.{u}) : fromSpace A ⊗ Δ[1] ⟶ spaces.{u} :=
  (β_ _ _).hom ≫ (fixedSourceArrowsHomEquiv (spaces.ofKan A) (𝟙 (fromSpace A))).val

private theorem universalPrism_zero (A : KanCat.{u}) :
    SSet.ι₀ ≫ universalPrism A = SSet.const (spaces.ofKan A) := by
  rw [universalPrism, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
  exact (fixedSourceArrowsHomEquiv (spaces.ofKan A) (𝟙 (fromSpace A))).property

private theorem universalPrism_one (A : KanCat.{u}) : SSet.ι₁ ≫ universalPrism A = target A := by
  rw [universalPrism, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
    fixedSourceArrowsHomEquiv_target, Category.id_comp]

private theorem universalPrism_family {B : SSet.{u + 1}} (A : KanCat.{u})
    (d : B ⟶ fromSpace A) :
    (d ▷ Δ[1]) ≫ universalPrism A =
      (β_ B (Δ[1] : SSet.{u + 1})).hom ≫ (fixedSourceArrowsHomEquiv (spaces.ofKan A) d).val := by
  have h := fixedSourceArrowsHomEquiv_naturality (spaces.ofKan A) d (𝟙 (fromSpace A))
  rw [Category.comp_id] at h
  change _ ≫ (β_ _ _).hom ≫ _ = _
  rw [braiding_naturality_left_assoc, ← h]

private theorem universalPrism_onFiber {B : SSet.{u + 1}} (A X : KanCat.{u})
    (b : B ⟶ cylinderMappingFiber (spaces.ofKan A) (spaces.ofKan X)) :
    ((b ≫ cylinderToFixedSource (spaces.ofKan A) (spaces.ofKan X)) ▷ Δ[1]) ≫ universalPrism A =
      cylinderFamilyPrism b := by
  rw [universalPrism_family, cylinderToFixedSource_probe]
  rfl

private abbrev evalParameter (A : KanCat.{u}) := lifted A ⊗ fromSpace A

private def evaluationPrism (A : KanCat.{u}) : evalParameter A ⊗ Δ[1] ⟶ spaces.{u} :=
  (snd (lifted A) (fromSpace A) ▷ Δ[1]) ≫ universalPrism A

private def evaluationSource (A : KanCat.{u}) : evalParameter A ⟶ fromSpace pt :=
  fst _ _ ≫ liftedSpaceToCylinder A ≫ cylinderToFixedSource (spaces.ofKan pt) (spaces.ofKan A)

private theorem evaluationSource_over (A : KanCat.{u}) :
    evaluationSource A ≫ target pt = SSet.ι₀ ≫ evaluationPrism A := by
  rw [evaluationSource, Category.assoc, Category.assoc, cylinderToFixedSource_target,
    SSet.comp_const, evaluationPrism, SSet.ι₀_comp_assoc, universalPrism_zero]
  exact (SSet.comp_const _ _).symm

private theorem evaluationLift (A : KanCat.{u}) :
    (CommSq (evaluationSource A) SSet.ι₀ (target pt) (evaluationPrism A)) :=
  ⟨evaluationSource_over A⟩

private instance evaluationHasLift (A : KanCat.{u}) : (evaluationLift A).HasLift :=
  (leftAnodyneExtensions_initialCylinderEndpoint _ _
    (leftFibrations_fixedSourceArrowsTarget (spaces.ofKan pt))).sq_hasLift _

/-- Transport the universal family of points along the fixed-source arrows out of `A`. -/
def fixedSourcePointEvaluation (A : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj A.obj ⊗ fixedSourceArrows (spaces.ofKan A) ⟶
      fixedSourceArrows (spaces.ofKan onePointSpace.{u}) :=
  SSet.ι₁ ≫ (evaluationLift A).lift

/-- The evaluated point lies over the target of the original arrow. -/
@[reassoc]
theorem fixedSourcePointEvaluation_over (A : KanCat.{u}) :
    fixedSourcePointEvaluation A ≫ fixedSourceArrowsTarget (spaces.ofKan onePointSpace.{u}) =
      snd _ _ ≫ fixedSourceArrowsTarget (spaces.ofKan A) := by
  rw [fixedSourcePointEvaluation, Category.assoc, (evaluationLift A).fac_right, evaluationPrism,
    SSet.ι₁_comp_assoc, universalPrism_one]

/-- The actual evaluation comparison to a fibrewise cotensor. -/
def fixedSourceCotensorComparison (A : KanCat.{u}) :
    Over.mk (fixedSourceArrowsTarget (spaces.ofKan A)) ⟶
      Over.mk (leftFibrationCotensorProjection (fixedSourceArrowsTarget (spaces.ofKan onePointSpace))
        ((SSet.uliftFunctor.{u + 1, u}).obj A.obj)) :=
  Over.homMk (pullback.lift (curry (fixedSourcePointEvaluation A)) (target A) (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, fixedSourcePointEvaluation_over,
      uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
    rfl)) (pullback.lift_snd _ _ _)

/-- The first pullback leg is the curried transported family. -/
@[reassoc]
theorem fixedSourceCotensorComparison_fst (A : KanCat.{u}) :
    (fixedSourceCotensorComparison A).left ≫ pullback.fst _ _ = curry (fixedSourcePointEvaluation A) :=
  pullback.lift_fst _ _ _

private abbrev liftedHom (A X : KanCat.{u}) := liftSSet.obj ((ihom A.obj).obj X.obj)

private def homArrow (A X : KanCat.{u}) : liftedHom A X ⟶ fromSpace A :=
  pointedRightCylinder A X ≫ cylinderToFixedSource (spaces.ofKan A) (spaces.ofKan X)

private def fibreEvaluationLift (A X : KanCat.{u}) :
    lifted A ⊗ liftedHom A X ⟶ pullback (target pt) (SSet.const (spaces.ofKan X) : Δ[0] ⟶ spaces.{u}) :=
  pullback.lift ((lifted A ◁ homArrow A X) ≫ fixedSourcePointEvaluation A)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, fixedSourcePointEvaluation_over, whiskerLeft_snd_assoc,
        homArrow, Category.assoc, cylinderToFixedSource_target, SSet.comp_const]
      exact (SSet.comp_const _ _).symm)

private abbrev fibreEvaluation (A X : KanCat.{u}) :=
  fibreEvaluationLift A X ≫ (fixedSourceTargetFiberIso (spaces.ofKan pt) (spaces.ofKan X)).hom

private theorem fibreEvaluation_toFixedSource (A X : KanCat.{u}) :
    fibreEvaluation A X ≫ cylinderToFixedSource (spaces.ofKan pt) (spaces.ofKan X) =
      (lifted A ◁ homArrow A X) ≫ fixedSourcePointEvaluation A := by
  simp only [fibreEvaluation, fibreEvaluationLift, cylinderToFixedSource, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.lift_fst]

/-- On each target fibre the comparison is enriched evaluation up to a
simplicial homotopy, with the actual cylinder model for the target fibre. -/
private theorem fixedSourcePointEvaluation_fibre_homotopy (A X : KanCat.{u}) :
    Nonempty (SSet.Homotopy (fibreEvaluation A X) (liftedKanEvaluation A X ≫ liftedSpaceToCylinder X)) := by
  let m := lifted A ◁ homArrow A X
  let l := (m ▷ Δ[1]) ≫ (evaluationLift A).lift
  have hb : l ≫ target pt = cylinderFamilyPrism (snd (lifted A) (liftedHom A X) ≫ pointedRightCylinder A X) := by
    rw [Category.assoc, (evaluationLift A).fac_right, evaluationPrism, ← comp_whiskerRight_assoc,
      whiskerLeft_snd, homArrow, Category.assoc]
    exact universalPrism_onFiber A X (snd (lifted A) (liftedHom A X) ≫ pointedRightCylinder A X)
  have h₀ : SSet.ι₀ ≫ l = (fst (lifted A) (liftedHom A X) ≫ liftedSpaceToCylinder A) ≫
      cylinderToFixedSource (spaces.ofKan pt) (spaces.ofKan A) := by
    rw [SSet.ι₀_comp_assoc, (evaluationLift A).fac_left, evaluationSource, whiskerLeft_fst_assoc,
      Category.assoc]
  have h₁ : SSet.ι₁ ≫ l = fibreEvaluation A X ≫
      cylinderToFixedSource (spaces.ofKan pt) (spaces.ofKan X) := by
    rw [SSet.ι₁_comp_assoc, fibreEvaluation_toFixedSource, fixedSourcePointEvaluation]
  let first := fst (lifted A) (liftedHom A X) ≫ liftedSpaceToCylinder A
  let H : SSet.Homotopy first first := simplicialHomotopyOfCylinder (fst _ _ ≫ first) (by simp) (by simp)
  exact (pointedEvaluationTriangle A X).homotopy_endpoint l hb first (fibreEvaluation A X) h₀ h₁ H

private abbrev atSpace (X : KanCat.{u}) : Δ[0] ⟶ spaces.{u} := SSet.const (spaces.ofKan X)

private def homFibre (A X : KanCat.{u}) : liftedHom A X ⟶ pullback (target A) (atSpace X) :=
  pointedRightCylinder A X ≫ (fixedSourceTargetFiberIso (spaces.ofKan A) (spaces.ofKan X)).inv

private abbrev cotensorTarget (A : KanCat.{u}) := leftFibrationCotensorProjection (target pt) (lifted A)

private abbrev comparisonFibre (A : KanCat.{u}) (v : Δ[0] ⟶ spaces.{u}) :=
  vertexFiberMap (target A) (cotensorTarget A) (fixedSourceCotensorComparison A).left
    (fixedSourceCotensorComparison A).w v

private theorem comparisonFibre_eq (A X : KanCat.{u}) :
    homFibre A X ≫ comparisonFibre A (atSpace X) ≫
      (leftFibrationCotensorFibreIso (target pt) (lifted A) (atSpace X)).hom =
      curry (fibreEvaluationLift A X) := by
  apply uncurry_injective
  rw [uncurry_curry]
  apply pullback.hom_ext
  · have h : comparisonFibre A (atSpace X) ≫ pullback.fst (cotensorTarget A) (atSpace X) =
        pullback.fst (target A) (atSpace X) ≫ (fixedSourceCotensorComparison A).left :=
      pullback.lift_fst _ _ _
    rw [← uncurry_natural_right, Category.assoc, Category.assoc, leftFibrationCotensorFibreIso_hom_fst,
      ← Category.assoc (comparisonFibre A (atSpace X)), h, Category.assoc]
    have h' : (fixedSourceCotensorComparison A).left ≫
        pullback.fst ((ihom (lifted A)).map (target pt)) (curry (snd (lifted A) spaces)) =
        curry (fixedSourcePointEvaluation A) := pullback.lift_fst _ _ _
    rw [h', uncurry_natural_left, uncurry_natural_left, uncurry_curry,
      fibreEvaluationLift, pullback.lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem curry_fibreEvaluation_homotopy (A X : KanCat.{u}) :
    Nonempty (SSet.Homotopy (curry (fibreEvaluation A X))
      (simplicialULiftExpComparison.{u, u + 1} A.obj X.obj ≫ (ihom (lifted A)).map (liftedSpaceToCylinder X))) := by
  obtain ⟨H⟩ := fixedSourcePointEvaluation_fibre_homotopy A X
  have h : curry (liftedKanEvaluation A X ≫ liftedSpaceToCylinder X) =
      simplicialULiftExpComparison.{u, u + 1} A.obj X.obj ≫ (ihom (lifted A)).map (liftedSpaceToCylinder X) := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_right, simplicialULiftExpComparison, uncurry_curry]
    rfl
  rw [← h]
  exact ⟨curryHomotopy H⟩

private theorem fixedSourceCotensorComparison_inverse (A X : KanCat.{u}) :
    HasSimplicialHomotopyInverse (comparisonFibre A (atSpace X)) := by
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : X.obj.KanComplex := X.property
  let : ((ihom A.obj).obj X.obj).KanComplex := inferInstance
  let : (liftedHom A X).KanComplex := inferInstance
  let : (pullback (target A) (atSpace X)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (leftFibrations_fixedSourceArrowsTarget _) (atSpace X)
  let : (pullback (cotensorTarget A) (atSpace X)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (leftFibrations_cotensor (leftFibrations_fixedSourceArrowsTarget _) _)
      (atSpace X)
  let : (cylinderMappingFiber (spaces.ofKan pt) (spaces.ofKan X)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : (cylinderMappingFiber (spaces.ofKan A) (spaces.ofKan X)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : (rightMappingSpace (spaces.ofKan A) (spaces.ofKan X)).KanComplex := rightMappingSpace_kanComplex _ _
  let : (lifted X).KanComplex := inferInstance
  let : (pullback (target pt) (atSpace X)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (leftFibrations_fixedSourceArrowsTarget _) (atSpace X)
  let e := (leftFibrationCotensorFibreIso (target pt) (lifted A) (atSpace X)) ≪≫
    (ihom (lifted A)).mapIso (fixedSourceTargetFiberIso (spaces.ofKan pt) (spaces.ofKan X))
  let exp := simplicialULiftExpComparison.{u, u + 1} A.obj X.obj
  let ev := (ihom (lifted A)).map (liftedSpaceToCylinder X)
  let F := toKanHomotopyCategory.{u + 1}
  have hMap := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (spacesInternalHomToRightMapping_homotopyInverse A X)
  have hIncl := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion (spaces.ofKan A) (spaces.ofKan X))
  have hSrc : IsIso (F.map (homFibre A X)) := by
    rw [homFibre, Functor.map_comp, Functor.map_comp]
    infer_instance
  have hExp : IsIso exp := isIso_simplicialULiftExpComparison A.obj X.obj
  have hEv : IsIso (F.map ev) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_ihom_map (lifted A) (liftedSpaceToCylinder_inverse X))
  have hHomotopy : F.map (curry (fibreEvaluation A X)) = F.map (exp ≫ ev) :=
    (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 (curry_fibreEvaluation_homotopy A X)
  have hCurry : IsIso (F.map (curry (fibreEvaluation A X))) := by
    rw [hHomotopy, Functor.map_comp]
    infer_instance
  have h : homFibre A X ≫ comparisonFibre A (atSpace X) ≫ e.hom = curry (fibreEvaluation A X) := by
    change _ ≫ _ ≫ (_ ≫ (ihom (lifted A)).map (fixedSourceTargetFiberIso _ _).hom) = _
    simp only [← Category.assoc]
    rw [Category.assoc (homFibre A X) (comparisonFibre A (atSpace X))
      (leftFibrationCotensorFibreIso (target pt) (lifted A) (atSpace X)).hom, comparisonFibre_eq,
      ← curry_natural_right]
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  have hComp := congrArg F.map h
  simp only [Functor.map_comp] at hComp
  have : IsIso (F.map (homFibre A X) ≫ F.map (comparisonFibre A (atSpace X)) ≫ F.map e.hom) :=
    hComp ▸ hCurry
  have : IsIso (F.map (comparisonFibre A (atSpace X)) ≫ F.map e.hom) :=
    IsIso.of_isIso_comp_left (F.map (homFibre A X)) _
  change IsIso (F.map (comparisonFibre A (atSpace X)))
  exact IsIso.of_isIso_comp_right _ (F.map e.hom)

/-- Evaluation into the cotensor is a homotopy equivalence on every actual
vertex fibre of the category of spaces. -/
theorem fixedSourceCotensorComparison_pointwise (A : KanCat.{u}) (v : Δ[0] ⟶ spaces.{u}) :
    HasSimplicialHomotopyInverse (vertexFiberMap _ _ (fixedSourceCotensorComparison A).left
      (fixedSourceCotensorComparison A).w v) := by
  let X := spaces.vertexEquiv (SSet.yonedaEquiv v)
  have hv : atSpace X = v := by
    dsimp only [atSpace, X]
    rw [spaces.ofKan_vertexEquiv, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← hv]
  exact fixedSourceCotensorComparison_inverse A X

/-- Evaluate the transported family along a fixed arrow at the apex. The
result lands in the strict target fibre of the one-point arrow fibration. -/
def fixedSourcePointEvaluationAt (A X : KanCat.{u}) (r : Δ[0] ⟶ fixedSourceArrows (spaces.ofKan A))
    (hr : r ≫ fixedSourceArrowsTarget (spaces.ofKan A) = SSet.const (spaces.ofKan X)) :
    (SSet.uliftFunctor.{u + 1, u}).obj A.obj ⟶
      pullback (fixedSourceArrowsTarget (spaces.ofKan onePointSpace)) (SSet.const (spaces.ofKan X) : Δ[0] ⟶ _) :=
  pullback.lift (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ r) ≫ fixedSourcePointEvaluation A)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, fixedSourcePointEvaluation_over, lift_snd_assoc, Category.assoc, hr])

/-- Forgetting the target label gives the transported point itself. -/
@[reassoc]
theorem fixedSourcePointEvaluationAt_fst (A X : KanCat.{u})
    (r : Δ[0] ⟶ fixedSourceArrows (spaces.ofKan A))
    (hr : r ≫ fixedSourceArrowsTarget (spaces.ofKan A) = SSet.const (spaces.ofKan X)) :
    fixedSourcePointEvaluationAt A X r hr ≫ pullback.fst _ _ =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ r) ≫ fixedSourcePointEvaluation A :=
  pullback.lift_fst _ _ _

/-- Evaluating along the identity of `A` identifies its universe lift with
the actual fixed-source fibre over `A`. -/
theorem fixedSourcePointEvaluationAt_identity_inverse (A : KanCat.{u})
    (r : Δ[0] ⟶ fixedSourceArrows (spaces.ofKan A))
    (hr : r ≫ fixedSourceArrowsTarget (spaces.ofKan A) = SSet.const (spaces.ofKan A))
    (hid : (fixedSourceArrowsHomEquiv (spaces.ofKan A) r).val = SSet.const (spaces.ofKan A)) :
    HasSimplicialHomotopyInverse (fixedSourcePointEvaluationAt A A r hr) := by
  let T := lifted A
  let m : T ⟶ evalParameter A := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ r)
  let l := (m ▷ Δ[1]) ≫ (evaluationLift A).lift
  let p := target pt
  let v := atSpace A
  have hover : l ≫ p = SSet.const (spaces.ofKan A) := by
    rw [Category.assoc, (evaluationLift A).fac_right, evaluationPrism, ← comp_whiskerRight_assoc,
      show m ≫ snd T (fromSpace A) = SSet.stdSimplex.isTerminalObj₀.from T ≫ r from lift_snd _ _,
      universalPrism_family, fixedSourceArrowsHomEquiv_naturality, hid, SSet.comp_const, SSet.comp_const]
  let c : T ⊗ Δ[1] ⟶ pullback p v :=
    pullback.lift l (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [hover, SSet.comp_const])
  let d := liftedSpaceToCylinder A ≫ (fixedSourceTargetFiberIso (spaces.ofKan pt) (spaces.ofKan A)).inv
  have h₀ : SSet.ι₀ ≫ c = d := by
    apply pullback.hom_ext
    · rw [Category.assoc, show c ≫ pullback.fst p v = l from pullback.lift_fst _ _ _,
        SSet.ι₀_comp_assoc, (evaluationLift A).fac_left, evaluationSource, lift_fst_assoc,
        Category.id_comp, cylinderToFixedSource, Category.assoc]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : SSet.ι₁ ≫ c = fixedSourcePointEvaluationAt A A r hr := by
    apply pullback.hom_ext
    · rw [Category.assoc, show c ≫ pullback.fst p v = l from pullback.lift_fst _ _ _,
        SSet.ι₁_comp_assoc, fixedSourcePointEvaluationAt, pullback.lift_fst, fixedSourcePointEvaluation]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : A.obj.KanComplex := A.property
  let : T.KanComplex := inferInstance
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : (pullback p v).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (leftFibrations_fixedSourceArrowsTarget _) v
  let : (cylinderMappingFiber (spaces.ofKan pt) (spaces.ofKan A)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  have hLift := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (liftedSpaceToCylinder_inverse A)
  have hClass : IsIso (toKanHomotopyCategory.map d) := by
    rw [Functor.map_comp]
    infer_instance
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [← (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨simplicialHomotopyOfCylinder c h₀ h₁⟩]
  exact hClass

end

end HigherToposTheory
