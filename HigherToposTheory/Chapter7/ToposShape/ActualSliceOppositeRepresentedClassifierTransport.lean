module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter2.HFinalInvariance

/-!
# The actual represented source in the opposite inverse-image chart

Literal classifier arrows in the represented source land in the inverse-image
restriction. The same middle map compares their opposite with the associated
restricted marked coefficients over the full space diagram.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isInfinityTopos_actualSliceRawClassifierCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (actualSliceRawClassifierCoefficient ψ K).1 :=
  let z := SSet.opObjEquiv ((actualSliceOppositeBase ψ).app (op ⦋0⦌)
    (ULift.up K : sliceClassifierSpaces.{u} _⦋0⦌))
  (mem_LTop_vertex_iff z.val).1 z.property

set_option backward.isDefEq.respectTransparency false in
private theorem lTopOpVertex_actualSliceRawClassifierCoefficient
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    lTopOpVertex (actualSliceRawClassifierCoefficient ψ K).1
        (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K) =
      (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K) := by
  let x := (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)
  let z := SSet.opObjEquiv x
  let D := actualSliceRawClassifierCoefficient ψ K
  apply SSet.opObjEquiv.injective
  rw [lTopOpVertex, Equiv.apply_symm_apply]
  apply Subtype.ext
  change catInfinity.vertexEquiv.symm (⟨D.1, _⟩ : SmallQuasicategory.{u + 1}) = z.val
  exact Equiv.symm_apply_apply catInfinity.vertexEquiv z.val

/-- The pullback of the categorical coefficient represented by a geometric classifier point after taking opposites. -/
abbrev lTopOppositeRepresentedCoefficientAt
    (w : ((LTop.{u} : SSet.{u + 2}).op) _⦋0⦌) :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  let q := lTopOppositeClassifier.{u}
  let p := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) w) :
    (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  (Over.pullback q).obj (Over.mk p)

private abbrev lTopOppositeRepresentedCoefficientAtPredicate
    (w : ((LTop.{u} : SSet.{u + 2}).op) _⦋0⦌) :
    (lTopOppositeRepresentedCoefficientAt w).left _⦋0⦌ → Prop :=
  let q := lTopOppositeClassifier.{u}
  let c := q.app (op ⦋0⦌) w
  let p := simplicialOvercategoryProjection (SSet.const c :
    (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  fun x ↦ isInverseImageOpEdge (overVertexEdge c ((pullback.fst p q).app (op ⦋0⦌) x))

set_option backward.isDefEq.respectTransparency false in
/-- The actual classifier point after taking opposites is the point of its opposite categorical coefficient. -/
theorem actualSliceOppositeClassifierPoint_eq
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let b := actualSliceOppositeBase ψ
    let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
    let D := actualSliceRawClassifierCoefficient ψ K
    categoricalClassifierVertex (oppositeCoefficient D) =
      lTopOppositeClassifier.{u}.app (op ⦋0⦌) (b.app (op ⦋0⦌) k) := by
  intro b k D
  let B := sliceClassifierSpaces.{u}
  let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
  let χ := actualSliceRawClassifierDiagram ψ
  let q := lTopOppositeClassifier.{u}
  let σ := classifierOppositeMap.{u + 1}
  have hq : χ ≫ σ = b ≫ q := by
    simp only [χ, σ, actualSliceRawClassifierDiagram, b, q, classifierOppositeMap,
      Functor.map_comp, Category.assoc]
  have h : d ≫ χ ≫ σ = SSet.const (categoricalClassifierVertex (oppositeCoefficient D)) := by
    rw [← Category.assoc, actualSliceRawClassifierPoint_eq]
    exact classifierOppositeMap_coeffPoint D
  rw [hq, show d = SSet.const k from rfl, ← Category.assoc, SSet.const_comp, SSet.const_comp] at h
  have hVertex := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hVertex
  exact hVertex.symm

set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceRestrictedOppositeSpan
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let w := (actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)
    let Q := lTopOppositeRepresentedCoefficientAt w
    let Pred := lTopOppositeRepresentedCoefficientAtPredicate w
    let X := (actualSliceRawClassifierCoefficient ψ K).1
    Nonempty (RestrictedRightFibrationSpan (vertexRestrictionInclusion Q Pred)
      (lTopInverseImageCoefficientInclusion X)) := by
  intro w Q Pred X
  have h := lTopOpVertex_actualSliceRawClassifierCoefficient ψ K
  change lTopOpVertex X _ = w at h
  change Nonempty (RestrictedRightFibrationSpan
    (vertexRestrictionInclusion (lTopOppositeRepresentedCoefficientAt w)
      (lTopOppositeRepresentedCoefficientAtPredicate w)) (lTopInverseImageCoefficientInclusion X))
  rw [← h]
  exact (rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span X
    (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K)).2.1

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialOvercategoryHomEquiv_postcomp_eqToHom
    {K A C D : SSet.{v}} {p : K ⟶ C} {f : C ⟶ D} {q : K ⟶ D}
    (h : p ≫ f = q) (s : A ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv q A (s ≫ simplicialOvercategoryPostcomp p f ≫
      eqToHom (congrArg simplicialOvercategory h))).val =
      (simplicialOvercategoryHomEquiv p A s).val ≫ f := by
  rw [← Category.assoc, simplicialOvercategory_eqToHom_homEquiv h, simplicialOvercategoryHomEquiv_postcomp]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceOpposite_raw_projection_eq
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let p := simplicialOvercategoryProjection (d ≫ b)
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun y : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let e := congrArg (· ≫ q) (SSet.const_comp k b) |>.trans (SSet.const_comp w q)
    m.left ≫ pullback.fst p' χ' ≫ t = pullback.fst p b ≫
      simplicialOvercategoryPostcomp (d ≫ b) q ≫ eqToHom (congrArg simplicialOvercategory e) := by
  intro B b k d p q w χ D χ' w' p' m h t e
  let v := SSet.opFunctor.map LTop.{u}.ι
  let σ := classifierOppositeMap.{u + 1}
  let c := categoricalClassifierVertex D
  let p₀ := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  let g := actualSliceClassifierForgetToRawCoefficient ψ K
  let G := classifierCoefficientOppositeMap χ D
  let e₀ : (d ≫ b) ≫ v = SSet.const c :=
    (Category.assoc _ _ _).trans (actualSliceRawClassifierPoint_eq ψ K)
  let e₁ := classifierOppositeMap_coeffPoint D
  let f₀ := simplicialOvercategoryPostcomp (d ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory e₀)
  let f₁ := simplicialOvercategoryPostcomp (SSet.const c) σ ≫ eqToHom (congrArg simplicialOvercategory e₁)
  have hq : v ≫ σ = q := by
    unfold v σ q classifierOppositeMap lTopOppositeClassifier
    exact (SSet.opFunctor.map_comp _ _).symm
  have h₀ : g.left ≫ pullback.fst p₀ χ = pullback.fst p b ≫ f₀ := pullback.lift_fst _ _ _
  have h₁ : G.left ≫ pullback.fst p' χ' = pullback.fst p₀ χ ≫ f₁ := pullback.lift_fst _ _ _
  have h₂ : m.left ≫ pullback.fst p' χ' ≫ t = ((pullback.fst p b ≫ f₀) ≫ f₁) ≫ t := by
    change (g.left ≫ G.left) ≫ pullback.fst p' χ' ≫ t = _
    simp only [Category.assoc, ← Category.assoc G.left, h₁, ← Category.assoc g.left, h₀]
  rw [h₂]
  apply (simplicialOvercategoryHomEquiv (SSet.const (q.app (op ⦋0⦌) w)) _).injective
  apply Subtype.ext
  have eh : (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op) =
      SSet.const (q.app (op ⦋0⦌) w) := congrArg SSet.const h
  change (simplicialOvercategoryHomEquiv _ _ (_ ≫ eqToHom (congrArg simplicialOvercategory eh))).val = _
  rw [simplicialOvercategory_eqToHom_homEquiv eh, simplicialOvercategoryHomEquiv_postcomp_eqToHom e,
    simplicialOvercategoryHomEquiv_postcomp_eqToHom e₁, simplicialOvercategoryHomEquiv_postcomp_eqToHom e₀,
    Category.assoc, hq]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialOvercategoryPostcomp_source_eqToHom
    {K X Y : SSet.{v}} {x y : K ⟶ X} (h : x = y) (f : X ⟶ Y) :
    eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryPostcomp y f =
      simplicialOvercategoryPostcomp x f ≫
        eqToHom (congrArg simplicialOvercategory (congrArg (· ≫ f) h)) := by
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem exists_literalRestrictedCoefficientPostcompAt
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    HasLTopRestrictedCoefficientPostcompAt ((actualSliceOppositeBase ψ).app (op ⦋0⦌) (ULift.up K)) := by
  rw [← lTopOpVertex_actualSliceRawClassifierCoefficient ψ K]
  exact (rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span _
    (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K)).2.2

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceLiteralRestrictedLeg
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let p := simplicialOvercategoryProjection (d ≫ b)
    let P := (Over.pullback b).obj (Over.mk p)
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let Q := lTopOppositeRepresentedCoefficientAt w
    let Pred := lTopOppositeRepresentedCoefficientAtPredicate w
    let Q' := Over.mk ((vertexSubcomplex Q.left Pred).ι ≫ Q.hom)
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun y : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let π := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    ∃ F : P ⟶ (Over.pullback b).obj Q',
      RightFibrationPointwiseEquivalence F ∧
      (F ≫ (Over.pullback b).map (vertexRestrictionInclusion Q Pred)).left ≫
        pullback.fst Q.hom b ≫ pullback.fst π q = m.left ≫ pullback.fst p' χ' ≫ t := by
  intro B b k d p P q w Q Pred Q' χ D χ' w' p' m h t π
  let S := (LTop.{u} : SSet.{u + 2}).op
  let U := Over.pullback b
  let d₀ : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const w
  have hd : d ≫ b = d₀ := SSet.const_comp k b
  let p₀ := simplicialOvercategoryProjection d₀
  let E : Over.mk p ≅ Over.mk p₀ :=
    Over.isoMk (eqToIso (congrArg simplicialOvercategory hd))
      (simplicialOvercategory_eqToHom_projection hd)
  obtain ⟨f, hf, hfe⟩ := exists_literalRestrictedCoefficientPostcompAt ψ K
  let F : P ⟶ U.obj Q' := (U.mapIso E).hom ≫ U.map f
  let : S.Quasicategory := quasicategory_op (X := (LTop.{u} : SSet.{u + 2}))
  have h₀ : rightFibrations (Over.mk p).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have h₁ : rightFibrations (Over.mk p₀).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨R⟩ := actualSliceRestrictedOppositeSpan ψ K
  have h₂ : rightFibrations Q'.hom := R.restrictedSourceRightFibration
  have hPull {A : Over S} (hA : rightFibrations A.hom) : rightFibrations (U.obj A).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hA
  have hpw : RightFibrationPointwiseEquivalence F :=
    rightFibrationPointwiseEquivalence_comp (hPull h₀) (hPull h₁) (hPull h₂)
      (rightFibrationPointwiseEquivalence_of_iso (U.mapIso E))
      (rightFibrationPointwiseEquivalence_baseChange b h₁ h₂ hf)
  refine ⟨F, hpw, ?_⟩
  let i := vertexRestrictionInclusion Q Pred
  have hpull {A C : Over S} (j : A ⟶ C) :
      (U.map j).left ≫ pullback.fst C.hom b = pullback.fst A.hom b ≫ j.left :=
    pullback.lift_fst _ _ _
  have hF : F ≫ U.map i = U.map (E.hom ≫ f ≫ i) := by
    simp only [F, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have hE : E.hom.left = eqToHom (congrArg simplicialOvercategory hd) := rfl
  have hCast : (E.hom ≫ f ≫ i).left ≫ pullback.fst π q =
      simplicialOvercategoryPostcomp (d ≫ b) q ≫ eqToHom (congrArg simplicialOvercategory
        ((congrArg (· ≫ q) hd).trans (SSet.const_comp w q))) := by
    change (E.hom.left ≫ (f ≫ i).left) ≫ pullback.fst π q = _
    rw [Category.assoc, hfe, hE, ← Category.assoc, simplicialOvercategoryPostcomp_source_eqToHom hd q,
      Category.assoc, eqToHom_trans]
  rw [← Category.assoc, hF, hpull, Category.assoc, hCast]
  exact (actualSliceOpposite_raw_projection_eq ψ K).symm

/-- A comparison of the full represented source with the opposite marked inverse-image
coefficient. The left comparison has the literal opposite classifier arrow coordinate,
and the right comparison is the inclusion of the restricted map. Both use one middle
map over the original space diagram. The map to the restricted marked
coefficient is a pointwise equivalence. -/
@[expose] def HasActualSliceOppositeRepresentedClassifierTransport
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) : Prop :=
    let S := (LTop.{u} : SSet.{u + 2}).op
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let q := lTopOppositeClassifier.{u}
    let w := b.app (op ⦋0⦌) k
    let Q := lTopOppositeRepresentedCoefficientAt w
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Q' := Over.mk (MarkedSSet.coefficientProjection
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u})
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    let h := actualSliceOppositeClassifierPoint_eq ψ K
    let t := eqToHom (congrArg (fun y : (catInfinity.{u + 1}.op) _⦋0⦌ ↦
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) h)
    let π := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    ∃ (f : P ⟶ (Over.pullback b).obj Q) (M : Over S) (g₀ : M ⟶ Q) (g₁ : M ⟶ Q')
      (z : P ⟶ (Over.pullback b).obj M)
      (s : P ⟶ (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))),
      f.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q = m.left ≫ pullback.fst p' χ' ≫ t ∧
      rightFibrations M.hom ∧ RightFibrationPointwiseEquivalence g₀ ∧ RightFibrationPointwiseEquivalence g₁ ∧
      SimplicialHomotopicOver (z ≫ (Over.pullback b).map g₀) f ∧
      z ≫ (Over.pullback b).map g₁ = s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X) ∧
      RightFibrationPointwiseEquivalence s

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- The entire actual represented source transports through the inverse-image
restriction of the opposite coefficient comparison span. -/
theorem exists_actualSliceOppositeRepresentedClassifier_transport
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    HasActualSliceOppositeRepresentedClassifierTransport ψ K := by
  unfold HasActualSliceOppositeRepresentedClassifierTransport
  intro S B b k d P q w Q χ D X Q' χ' w' p' m h t π
  obtain ⟨R⟩ := actualSliceRestrictedOppositeSpan ψ K
  obtain ⟨F, hFpw, hF⟩ := exists_actualSliceLiteralRestrictedLeg ψ K
  obtain ⟨z, s, hL, hR, hs⟩ := R.exists_map_transport b F
  let : S.Quasicategory := quasicategory_op (X := (LTop.{u} : SSet.{u + 2}))
  have hP : rightFibrations P.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hQ' : rightFibrations (lTopInverseImageCoeffProj X) :=
    rightFibrations_lTopInverseImageCoeffProj X (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K)
  exact ⟨_, R.middle, R.left, R.right, z, s, hF, R.middleRightFibration, R.leftEquivalence,
    R.rightEquivalence, hL, hR, hs hP hQ' hFpw⟩

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along a pointwise equivalence to the restricted marked inverse-image
coefficient, the literal classifier map is a pointwise equivalence exactly
when the image of its identity vertex is final. -/
theorem rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_iff_isFinal_markedImage
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let X := (actualSliceRawClassifierCoefficient ψ K).1
    let Q := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let f := actualSliceClassifierSliceMap ψ K
    ∀ s : P ⟶ Q, RightFibrationPointwiseEquivalence s →
      (RightFibrationPointwiseEquivalence f ↔
        IsFinal Q.left ((f ≫ s).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k)))) := by
  intro B b k d P X Q f s hs
  let v := overcategoryVertex (Edge.id k)
  let S₀ := Over.mk (simplicialOvercategoryProjection d)
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
  have h₀ : rightFibrations S₀.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hP : rightFibrations P.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hQ : rightFibrations Q.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (rightFibrations_lTopInverseImageCoeffProj X (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K))
  let : InnerFibration P.hom := ⟨rightFibrations_le_innerFibrations _ hP⟩
  let : InnerFibration Q.hom := ⟨rightFibrations_le_innerFibrations _ hQ⟩
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  let : Q.left.Quasicategory := quasicategory_of_innerFibration Q.hom
  have hE := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence s hP hQ).1 hs
  have hFin : IsFinal P.left (f.left.app (op ⦋0⦌) v) ↔
      IsFinal Q.left ((f ≫ s).left.app (op ⦋0⦌) v) := by
    let w := f.left.app (op ⦋0⦌) v
    change IsFinal P.left w ↔ IsFinal Q.left (s.left.app (op ⦋0⦌) w)
    exact ((SimplicialMap.isHFinal_iff_isFinal w).symm.trans
      (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hE w).symm).trans
      (SimplicialMap.isHFinal_iff_isFinal _)
  refine ⟨fun hf ↦ hFin.1 ?_, fun h ↦
    rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_of_isFinal_identity_image ψ K (hFin.2 h)⟩
  have hfE := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence f h₀ hP).1 hf
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hfE v).2
      ((SimplicialMap.isHFinal_iff_isFinal v).2 (isFinal_overcategoryVertex_id k)))

end
end HigherToposTheory.ToposShape
