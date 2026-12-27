module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence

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

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isInverseImageOpEdge_opposite_lTopProjectedEdge
    (g : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
    isInverseImageOpEdge (g ≫ lTopOppositeClassifier.{u}) := by
  let v := SSet.opFunctor.map LTop.{u}.ι
  let e := g ≫ v
  have hV (n : Fin 2) : SSet.opObjEquiv (edgeVertex e n) ∈ LTop.{u}.obj (op ⦋0⦌) := by
    exact (SSet.opObjEquiv (edgeVertex g n)).property
  have hMem : SSet.yonedaEquiv
      (opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) ∈
        LTop.{u}.obj (op ⦋1⦌) := by
    rw [yonedaEquiv_opEdgeMap_comp_opOpIso]
    exact (SSet.opObjEquiv (SSet.yonedaEquiv g)).property
  have h := (isInverseImageOpEdge_op_catInfinityOpposite_iff e (hV 0) (hV 1)).2 hMem
  have hq : lTopOppositeClassifier.{u} = v ≫ classifierOppositeMap.{u + 1} := by
    unfold lTopOppositeClassifier classifierOppositeMap
    exact SSet.opFunctor.map_comp _ _
  rw [hq, ← Category.assoc]
  exact h

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem overVertexEdge_postcomp_eqToHom_of_point
    {X Y : SSet.{v}} (p : (Δ[0] : SSet.{v}) ⟶ X) (f : X ⟶ Y) (w : Y _⦋0⦌)
    (h : p ≫ f = SSet.const w) (x : (simplicialOvercategory p) _⦋0⦌) :
    overVertexEdge w (((simplicialOvercategoryPostcomp p f ≫
      eqToHom (congrArg simplicialOvercategory h)).app (op ⦋0⦌)) x) =
        ((simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv p x).val) ≫ f := by
  have hEq : ∀ {p₁ p₂ : (Δ[0] : SSet.{v}) ⟶ Y} (H : p₁ = p₂)
      (y : (simplicialOvercategory p₁) _⦋0⦌),
      (simplicialOvercategoryVertexEquiv p₂
        ((eqToHom (congrArg simplicialOvercategory H)).app (op ⦋0⦌) y)).val =
          (simplicialOvercategoryVertexEquiv p₁ y).val := by rintro _ _ rfl _; rfl
  dsimp only [overVertexEdge]
  change (simplicialJoinStdIso 0 0).inv ≫
    (simplicialOvercategoryVertexEquiv (SSet.const w) ((eqToHom
      (congrArg simplicialOvercategory h)).app (op ⦋0⦌)
        ((simplicialOvercategoryPostcomp p f).app (op ⦋0⦌) x))).val = _
  rw [hEq h, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
    Category.assoc]

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isInverseImageOpEdge_actualSliceOppositeRepresentedVertex
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let p := simplicialOvercategoryProjection (d ≫ b)
    let Q := (Over.pullback b).obj (Over.mk p)
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
    ∀ x : Q.left _⦋0⦌,
      isInverseImageOpEdge (overVertexEdge w' ((pullback.fst p' χ').app (op ⦋0⦌)
        (m.left.app (op ⦋0⦌) x))) := by
  intro B b k d p Q χ D χ' w' p' m x
  let v := SSet.opFunctor.map LTop.{u}.ι
  let w := categoricalClassifierVertex D
  let q := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  let g := actualSliceClassifierForgetToRawCoefficient ψ K
  let G := classifierCoefficientOppositeMap χ D
  let y := (pullback.fst p b).app (op ⦋0⦌) x
  let z := g.left.app (op ⦋0⦌) x
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
    (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (d ≫ b) y).val
  let h : (d ≫ b) ≫ v = SSet.const w :=
    (Category.assoc _ _ _).trans (actualSliceRawClassifierPoint_eq ψ K)
  let f := simplicialOvercategoryPostcomp (d ≫ b) v ≫ eqToHom (congrArg simplicialOvercategory h)
  have hGF : g.left ≫ pullback.fst q χ = pullback.fst p b ≫ f := pullback.lift_fst _ _ _
  have hCoord := congrArg (fun s : Q.left ⟶ simplicialOvercategory
    (SSet.const w : Δ[0] ⟶ catInfinity.{u + 1}.op) ↦ s.app (op ⦋0⦌) x) hGF
  change (pullback.fst q χ).app (op ⦋0⦌) z = f.app (op ⦋0⦌) y at hCoord
  have hEdge : overVertexEdge w ((pullback.fst q χ).app (op ⦋0⦌) z) = eL ≫ v := by
    rw [hCoord]
    exact overVertexEdge_postcomp_eqToHom_of_point (d ≫ b) v w h y
  change isInverseImageOpEdge (overVertexEdge w' ((pullback.fst p' χ').app (op ⦋0⦌)
    (G.left.app (op ⦋0⦌) z)))
  rw [classifierCoefficientOppositeMap_vertex χ D z, hEdge, Category.assoc]
  exact isInverseImageOpEdge_opposite_lTopProjectedEdge eL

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

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceRestrictedOppositeImage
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
    let π := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) w) :
      (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    ∃ F : P ⟶ (Over.pullback b).obj Q',
      (F ≫ (Over.pullback b).map (vertexRestrictionInclusion Q Pred)).left ≫
        pullback.fst Q.hom b ≫ pullback.fst π q = m.left ≫ pullback.fst p' χ' ≫ t := by
  intro B b k d p P q w Q Pred Q' χ D χ' w' p' m h t π
  let v := q.app (op ⦋0⦌) w
  have hProjection : t ≫ π = p' :=
    simplicialOvercategory_eqToHom_projection (congrArg SSet.const h)
  have hχ : χ' = b ≫ q := by
    have hq : q = SSet.opFunctor.map LTop.{u}.ι ≫ classifierOppositeMap := by
      change SSet.opFunctor.map (LTop.{u}.ι ≫ catInfinityOpposite.{u + 1}) = _
      exact SSet.opFunctor.map_comp _ _
    change (b ≫ SSet.opFunctor.map LTop.{u}.ι) ≫ classifierOppositeMap = _
    rw [Category.assoc, hq]
  let r := m.left ≫ pullback.fst p' χ'
  have hr : r ≫ p' = P.hom ≫ χ' := by
    have hm : m.left ≫ pullback.snd p' χ' = P.hom := m.w
    change m.left ≫ pullback.fst p' χ' ≫ p' = _
    rw [pullback.condition, ← Category.assoc, hm]
  let g : P.left ⟶ Q.left := pullback.lift (r ≫ t) (P.hom ≫ b) (by
    change (r ≫ t) ≫ π = (P.hom ≫ b) ≫ q
    rw [Category.assoc, hProjection, hr, hχ, Category.assoc])
  have hg₀ : g ≫ pullback.fst π q = r ≫ t := pullback.lift_fst _ _ _
  have hg₁ : g ≫ Q.hom = P.hom ≫ b := pullback.lift_snd _ _ _
  have hRet {y₀ y₁ : (catInfinity.{u + 1}.op) _⦋0⦌} (e : y₀ = y₁)
      (z : (simplicialOvercategory (SSet.const y₀ : Δ[0] ⟶ catInfinity.{u + 1}.op)) _⦋0⦌) :
      overVertexEdge y₁ ((eqToHom (congrArg (fun (y : (catInfinity.{u + 1}.op) _⦋0⦌) ↦
        simplicialOvercategory (SSet.const y : Δ[0] ⟶ catInfinity.{u + 1}.op)) e)).app (op ⦋0⦌) z) =
        overVertexEdge y₀ z := by
    subst y₁
    simp
  have hgMem (x : P.left _⦋0⦌) : Pred (g.app (op ⦋0⦌) x) := by
    change isInverseImageOpEdge (overVertexEdge v ((pullback.fst π q).app (op ⦋0⦌) (g.app (op ⦋0⦌) x)))
    have hVert := congrArg (fun f : P.left ⟶ simplicialOvercategory
      (SSet.const v : Δ[0] ⟶ catInfinity.{u + 1}.op) ↦ f.app (op ⦋0⦌) x) hg₀
    change (pullback.fst π q).app (op ⦋0⦌) (g.app (op ⦋0⦌) x) =
      t.app (op ⦋0⦌) (r.app (op ⦋0⦌) x) at hVert
    rw [hVert]
    change isInverseImageOpEdge (overVertexEdge v (t.app (op ⦋0⦌) (r.app (op ⦋0⦌) x)))
    rw [show t = _ from rfl, hRet h]
    exact isInverseImageOpEdge_actualSliceOppositeRepresentedVertex ψ K x
  have hRange : Subcomplex.range g ≤ vertexSubcomplex Q.left Pred := by
    rintro ⟨n⟩ _ ⟨x, rfl⟩ k'
    rw [← NatTrans.naturality_apply g k'.op x]
    exact hgMem _
  let g' : P.left ⟶ Q'.left := Subcomplex.lift g hRange
  have hg' : g' ≫ Q'.hom = P.hom ≫ b := by
    change g' ≫ (vertexSubcomplex Q.left Pred).ι ≫ Q.hom = _
    rw [Subcomplex.lift_ι_assoc, hg₁]
  let F : P ⟶ (Over.pullback b).obj Q' := Over.homMk
    (pullback.lift g' P.hom hg') (pullback.lift_snd _ _ _)
  refine ⟨F, ?_⟩
  let ι := vertexRestrictionInclusion Q Pred
  have hInc : ((Over.pullback b).map ι).left ≫ pullback.fst Q.hom b = pullback.fst Q'.hom b ≫ ι.left :=
    pullback.lift_fst _ _ _
  change (F.left ≫ ((Over.pullback b).map ι).left) ≫ pullback.fst Q.hom b ≫ pullback.fst π q = _
  rw [Category.assoc, ← Category.assoc (((Over.pullback b).map ι).left), hInc,
    Category.assoc, ← Category.assoc F.left]
  change (pullback.lift g' P.hom hg' ≫ pullback.fst Q'.hom b) ≫
    (vertexSubcomplex Q.left Pred).ι ≫ pullback.fst π q = _
  rw [pullback.lift_fst, Subcomplex.lift_ι_assoc, hg₀]
  rfl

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
    (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K)).2

/-- A comparison of the full represented source with the opposite marked inverse-image
coefficient. The left comparison has the literal opposite classifier arrow coordinate,
and the right comparison is the inclusion of the restricted map. Both use one middle
map over the original space diagram. -/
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
      z ≫ (Over.pullback b).map g₁ = s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X)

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
  obtain ⟨F, hF⟩ := exists_actualSliceRestrictedOppositeImage ψ K
  obtain ⟨z, s, hL, hR⟩ := R.exists_map_transport b F
  exact ⟨_, R.middle, R.left, R.right, z, s, hF, R.middleRightFibration, R.leftEquivalence, R.rightEquivalence, hL, hR⟩

end
end HigherToposTheory.ToposShape
