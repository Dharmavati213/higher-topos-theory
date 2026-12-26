module

public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.SmallObject.Construction

/-! # Presentability of a small-object step

The actual cell-attachment step in the small object argument preserves an object's
presentability rank when the generators have presentable endpoints and its set of
attaching squares is smaller than the rank. This is the successor-step size bound
used in Low, *The heart of a combinatorial model category*, Theorem 4.4(iii).
-/

@[expose] public section

open CategoryTheory Limits SmallObject

universe w u

namespace HigherToposTheory

/-- The pushout of the two coproducts indexed by the actual attaching squares
adds no new presentability rank when that index has cardinality less than `μ`. -/
theorem isCardinalPresentable_smallObjectFunctorObj
    {C : Type u} [Category.{w} C] [HasCoproducts.{w} C] [HasPushouts C]
    (μ : Cardinal.{w}) [Fact μ.IsRegular]
    {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)
    {X Y : C} (p : X ⟶ Y) [IsCardinalPresentable X μ]
    (hsource : ∀ i, IsCardinalPresentable (A i) μ)
    (htarget : ∀ i, IsCardinalPresentable (B i) μ)
    (hsquares : HasCardinalLT (FunctorObjIndex f p) μ) :
    IsCardinalPresentable (functorObj f p) μ := by
  have coproductPresentable (F : FunctorObjIndex f p → C)
      (hF : ∀ x, IsCardinalPresentable (F x) μ) : IsCardinalPresentable (∐ F) μ := by
    let (x : Discrete (FunctorObjIndex f p)) :
        IsCardinalPresentable ((Discrete.functor F).obj x) μ := hF x.as
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit (Discrete.functor F)) μ
      ((hasCardinalLT_arrow_discrete_iff μ).2 hsquares)
  let : IsCardinalPresentable (∐ functorObjSrcFamily f p) μ :=
    coproductPresentable _ (fun x ↦ hsource x.i)
  let : IsCardinalPresentable (∐ functorObjTgtFamily f p) μ :=
    coproductPresentable _ (fun x ↦ htarget x.i)
  let : Finite WalkingPair := Finite.of_surjective
    (fun b : Bool ↦ if b then WalkingPair.left else WalkingPair.right) (by
      rintro (_ | _)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)
  let : Finite WalkingSpan := show Finite (Option WalkingPair) from inferInstance
  have hμ : Cardinal.aleph0 ≤ μ := (Fact.out : μ.IsRegular).aleph0_le
  have hspan : HasCardinalLT (Arrow WalkingSpan) μ :=
    (hasCardinalLT_arrow_iff_of_isThin WalkingSpan μ hμ).2 (hasCardinalLT_of_finite _ _ hμ)
  let (j : WalkingSpan) :
      IsCardinalPresentable ((span (functorObjTop f p) (functorObjLeft f p)).obj j) μ := by
    rcases j with _ | (_ | _)
    · change IsCardinalPresentable (∐ functorObjSrcFamily f p) μ
      infer_instance
    · change IsCardinalPresentable X μ
      infer_instance
    · change IsCardinalPresentable (∐ functorObjTgtFamily f p) μ
      infer_instance
  exact isCardinalPresentable_of_isColimit _ (pushoutIsPushout _ _) μ hspan

end HigherToposTheory
