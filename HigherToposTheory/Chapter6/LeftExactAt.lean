module

public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter5.RightExact
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.SimplexFaceDiagrams
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter4.PushoutPasting
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Functors that are left exact at an object

[HTT Definition 6.1.4.1 and Lemma 6.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=574)
(April 9, 2017, PDF pp. 574–575, printed pp. 556–557).

- **Definition 6.1.4.1**: `IsLeftExactAt F z`. A pullback square is a limit diagram on the left
  cone `Δ⁰ ⋆ N(FaceCospan)` over the walking cospan, the shape of the face squares
  `faceSquareDiagram` of Proposition 6.1.2.6 and of the square `augmentationPullbackSquare` of
  Proposition 6.1.2.11. Its corner `cospanSquareCorner` is the vertex `one` of the cospan. The
  printed standing hypothesis that both ∞-categories admit finite limits is not needed to state
  the definition, so it is omitted.
- `IsLeftExact.isLeftExactAt`: a left exact functor (HTT Remark 5.3.2.2) is left exact at every
  object.
- **Lemma 6.1.4.3**: `IsGroupoidObject.comp_of_isLeftExactAt`. A functor that is left exact at
  `U₀` carries the groupoid object `U` to a groupoid object. The proof checks the face squares of
  criterion `(4'')` of Proposition 6.1.2.6, whose corners are all `U₀`. No limits need to exist.
- `isCechNerve_comp_of_isLeftExactAt`: the same argument and Proposition 6.1.2.11 show that a
  functor that is left exact at `V₀` and `V₋₁` carries the Čech nerve `V` to a Čech nerve.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialObjectRestriction

noncomputable section

/-- The corner `one` of the walking cospan, as a vertex of the square shape
`Δ⁰ ⋆ N(FaceCospan)`. -/
@[expose] def cospanSquareCorner :
    (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})) _⦋0⦌ :=
  (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})).app (op ⦋0⦌)
    (nerveVertex (AsSmall.up.obj WalkingCospan.one))

/-- **HTT Definition 6.1.4.1.** A functor `F : C ⟶ D` is left exact at the object `z` of `C`
if it carries every pullback square of `C` with corner `z` to a pullback square of `D`. -/
@[expose] def IsLeftExactAt {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) : Prop :=
  ∀ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C,
    IsLimitDiagram q → q.app (op ⦋0⦌) cospanSquareCorner = z → IsLimitDiagram (q ≫ F)

/-- Defining unfolding of `IsLeftExactAt`. -/
theorem isLeftExactAt_iff {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) :
    IsLeftExactAt F z ↔
      ∀ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C,
        IsLimitDiagram q → q.app (op ⦋0⦌) cospanSquareCorner = z → IsLimitDiagram (q ≫ F) :=
  Iff.rfl

/-- Postcomposition commutes with taking the face squares of a simplicial object. -/
theorem faceSquareDiagram_comp {C D : SSet.{u}} (U : SimplicialObjectIn C) (F : C ⟶ D)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    faceSquareDiagram (U ≫ F) S T s h = faceSquareDiagram U S T s h ≫ F := by
  simp only [faceSquareDiagram, diagram, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The corner of every face square of a simplicial object `U` is `U₀`. -/
theorem faceSquareDiagram_corner {C : SSet.{u}} (U : SimplicialObjectIn C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌) cospanSquareCorner =
      SSet.yonedaEquiv (U.degree 0) := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  have hInr := squareShapeIso_inr.{u}
  have key : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
      faceSquareDiagram U S T s h =
      nerveMap cospanInclusion.{u} ≫ (nerveOppositeIso FaceSquare.{u}).hom ≫
        SSet.opFunctor.map (nerveMap (squareData S T s (Finset.mem_inter.1 hs).1
          (Finset.mem_inter.1 hs).2)) ≫ diagram U Δ[n] := by
    simp only [faceSquareDiagram, squareIndexMap, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), hInr]
  have hc := ConcreteCategory.congr_hom (congr_app key (op ⦋0⦌))
    (nerveVertex (AsSmall.up.obj WalkingCospan.one))
  refine hc.trans ?_
  have hw : (nerveOppositeIso FaceSquare.{u}).hom.app (op ⦋0⦌)
      ((nerveMap cospanInclusion.{u}).app (op ⦋0⦌) (nerveVertex (AsSmall.up.obj WalkingCospan.one))) =
      SSet.opObjEquiv.symm
        (nerveVertex (op (Join.right (AsSmall.up.obj WalkingCospan.one)) : FaceSquare.{u}ᵒᵖ)) := by
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  have hv : ordinaryIndexIso.inv.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) =
      SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)) := by
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  rw [SimplicialObjectIn.degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  change U.app (op ⦋0⦌) ((projection Δ[n]).app (op ⦋0⦌)
      ((SSet.opFunctor.map (nerveMap (squareData S T s (Finset.mem_inter.1 hs).1
        (Finset.mem_inter.1 hs).2))).app (op ⦋0⦌)
        ((nerveOppositeIso FaceSquare.{u}).hom.app (op ⦋0⦌)
          ((nerveMap cospanInclusion.{u}).app (op ⦋0⦌)
            (nerveVertex (AsSmall.up.obj WalkingCospan.one)))))) =
    U.app (op ⦋0⦌) (ordinaryIndexIso.inv.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)))
  rw [hw, hv]
  refine congrArg (U.app (op ⦋0⦌)) ?_
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  change AsSmall.up.obj ⦋({s} : Finset (Fin (n + 1))).card - 1⦌ = AsSmall.up.obj ⦋0⦌
  rw [Finset.card_singleton]

/-- Postcomposition commutes with taking the degree-`≤ 1` augmentation square. -/
theorem augmentationPullbackSquare_comp {C D : SSet.{u}} (V : AugmentedSimplicialObjectIn C)
    (F : C ⟶ D) :
    augmentationPullbackSquare (V ≫ F) = augmentationPullbackSquare V ≫ F := by
  simp only [augmentationPullbackSquare, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The corner of the augmentation square of `V` is the augmentation object `V₋₁`. -/
theorem augmentationPullbackSquare_corner {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    (augmentationPullbackSquare V).app (op ⦋0⦌) cospanSquareCorner =
      V.app (op ⦋0⦌) augmentedEmptyVertex := by
  have key : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫
      augmentationPullbackSquare V = nerveMap augmentationCospanFunctor.{u} ≫ V := by
    rw [augmentationPullbackSquare, ← Category.assoc, augmentationPullbackSquareIndex_inr]
  have hc := ConcreteCategory.congr_hom (congr_app key (op ⦋0⦌))
    (nerveVertex (AsSmall.up.obj WalkingCospan.one))
  refine hc.trans ?_
  exact congrArg (V.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

private def faceCospanSquarePoint (x : WalkingCospan) : Fin 2 × Fin 2 :=
  match x with
  | some WalkingPair.left => (1, 0)
  | some WalkingPair.right => (0, 1)
  | none => (1, 1)

private theorem faceCospanSquarePoint_le {x y : WalkingCospan} (f : x ⟶ y) :
    faceCospanSquarePoint x ≤ faceCospanSquarePoint y := by
  change WidePullbackShape.Hom x y at f
  cases f with
  | id => exact le_rfl
  | term j => cases j <;> decide

private theorem faceCospanSquarePoint_injective : Function.Injective faceCospanSquarePoint := by
  intro x y h
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    first | rfl | exact absurd h (by decide)

/-- The walking cospan as the cospan `(1, 0) → (1, 1) ← (0, 1)` in the square poset. -/
private def faceCospanToSquare : FaceCospan.{u} ⥤ SquarePoset.{u} where
  obj x := ULift.up (faceCospanSquarePoint (AsSmall.down.obj x))
  map f := homOfLE (faceCospanSquarePoint_le (AsSmall.down.map f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance : Quiver.IsThin FaceCospan.{u} :=
  fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (_ ⟶ _ : Type)))

private instance mono_nerveMap_faceCospanToSquare : Mono (nerveMap faceCospanToSquare.{u}) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  have hObj (i : Fin (d.unop.len + 1)) : x.obj i = y.obj i := by
    have hi := congrArg (fun z : ComposableArrows SquarePoset.{u} d.unop.len ↦ z.obj i) h
    change ULift.up (faceCospanSquarePoint (AsSmall.down.obj (x.obj i))) =
      ULift.up (faceCospanSquarePoint (AsSmall.down.obj (y.obj i))) at hi
    have := faceCospanSquarePoint_injective (ULift.up_injective hi)
    exact ULift.ext this
  exact Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hObj i))
    (fun _ ↦ Subsingleton.elim _ _)) hObj (fun _ ↦ rfl)

/-- The nerve of the walking cospan is a finite simplicial set. -/
theorem finite_nerve_faceCospan : (nerve FaceCospan.{u}).Finite := by
  have : (nerve SquarePoset.{u}).Finite := SSet.finite_of_iso squareIsoNerve
  exact SSet.finite_of_mono (nerveMap faceCospanToSquare.{u})

/-- A left exact functor (HTT Remark 5.3.2.2) is left exact at every object. -/
theorem IsLeftExact.isLeftExactAt {C D : SSet.{u}} {F : C ⟶ D} (hF : IsLeftExact F)
    (z : C _⦋0⦌) : IsLeftExactAt F z :=
  fun _ hq _ ↦ hF.isLimitDiagram_postcomp finite_nerve_faceCospan hq

/-- **HTT Lemma 6.1.4.3.** If `F` is left exact at `U₀`, then `F` carries the groupoid object `U`
to a groupoid object. -/
theorem IsGroupoidObject.comp_of_isLeftExactAt {C D : SSet.{u}} {U : SimplicialObjectIn C}
    (hU : IsGroupoidObject U) {F : C ⟶ D} (hF : IsLeftExactAt F (SSet.yonedaEquiv (U.degree 0))) :
    IsGroupoidObject (U ≫ F) := by
  intro n S T s hST h
  rw [faceSquareDiagram_comp]
  exact hF _ (hU n S T s hST h) (faceSquareDiagram_corner U S T s h)

/-- A functor that is left exact at `V₀` and at `V₋₁` carries the Čech nerve `V` to a Čech
nerve (Lemma 6.1.4.3 and HTT Proposition 6.1.2.11). -/
theorem isCechNerve_comp_of_isLeftExactAt {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerve V) {F : C ⟶ D}
    (h₀ : IsLeftExactAt F (SSet.yonedaEquiv (V.forget.degree 0)))
    (hAug : IsLeftExactAt F (V.app (op ⦋0⦌) augmentedEmptyVertex)) :
    IsCechNerve (V ≫ F) := by
  rw [isCechNerve_iff] at hV ⊢
  have hForget : AugmentedSimplicialObjectIn.forget (V ≫ F) = V.forget ≫ F := by
    rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
      Category.assoc]
  refine ⟨?_, ?_⟩
  · rw [hForget]
    exact hV.1.comp_of_isLeftExactAt h₀
  · rw [augmentationPullbackSquare_comp]
    exact hAug _ hV.2 (augmentationPullbackSquare_corner V)

end

end HigherToposTheory
