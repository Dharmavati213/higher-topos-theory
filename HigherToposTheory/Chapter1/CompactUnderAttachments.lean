module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Compact cell attachments under a root

In the compactness step of [HTT A.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=820),
a single attaching pushout has a compact target in the undercategory of the root.
Transpose the actual attaching maps along the free-under-object adjunction.
This gives a pushout of compact objects in the undercategory.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

private theorem isPushout_costar_attachment {X A B : C} {P Q : Under X}
    {f : A ⟶ B} {a : A ⟶ P.right} {b : B ⟶ Q.right} {p : P ⟶ Q}
    (sq : IsPushout f a b p.right) :
    IsPushout ((Under.costar X).map f) (((Under.costarAdjForget X).homEquiv A P).symm a)
      (((Under.costarAdjForget X).homEquiv B Q).symm b) p := by
  let adj := Under.costarAdjForget X
  let attach := (adj.homEquiv A P).symm a
  let cell := (adj.homEquiv B Q).symm b
  let g := (Under.costar X).map f
  have comm : g ≫ cell = attach ≫ p := by
    apply (adj.homEquiv A Q).injective
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
    simpa only [adj, cell, attach, Equiv.apply_symm_apply, Under.forget_obj,
      Under.forget_map] using sq.w
  have leg_compat (s : PushoutCocone g attach) :
      f ≫ (adj.homEquiv B s.pt) s.inl = a ≫ s.inr.right := by
    have h := congrArg (adj.homEquiv A s.pt) s.condition
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right] at h
    simpa only [adj, attach, Equiv.apply_symm_apply, Under.forget_map] using h
  let desc (s : PushoutCocone g attach) : Q ⟶ s.pt :=
    Under.homMk (sq.desc ((adj.homEquiv B s.pt) s.inl) s.inr.right (leg_compat s)) (by
      rw [← Under.w p, Category.assoc, sq.inr_desc, Under.w])
  refine IsPushout.of_isColimit' ⟨comm⟩ (PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_)
  · intro s
    apply (adj.homEquiv B s.pt).injective
    rw [adj.homEquiv_naturality_right]
    simpa only [adj, cell, Equiv.apply_symm_apply, desc, Under.forget_map, Under.homMk_right]
      using sq.inl_desc ((adj.homEquiv B s.pt) s.inl) s.inr.right (leg_compat s)
  · intro s
    apply Under.UnderMorphism.ext
    exact sq.inr_desc ((adj.homEquiv B s.pt) s.inl) s.inr.right (leg_compat s)
  · intro s m hm₁ hm₂
    apply Under.UnderMorphism.ext
    apply sq.hom_ext
    · have h := congrArg (adj.homEquiv B s.pt) hm₁
      rw [adj.homEquiv_naturality_right] at h
      simpa only [adj, cell, Equiv.apply_symm_apply, desc, Under.forget_map, Under.homMk_right,
        sq.inl_desc] using h
    · simpa only [desc, Under.homMk_right, sq.inr_desc, Under.comp_right] using
        congrArg (fun k : P ⟶ s.pt ↦ k.right) hm₂

/-- Attaching a cell with κ-presentable endpoints to a κ-presentable object under
a root preserves κ-presentability in that undercategory. The root is arbitrary. -/
theorem isCardinalPresentable_of_under_attachment {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [LocallySmall.{w} C] {X A B : C} {P Q : Under X}
    [IsCardinalPresentable A κ] [IsCardinalPresentable B κ] [IsCardinalPresentable P κ]
    {f : A ⟶ B} {a : A ⟶ P.right} {b : B ⟶ Q.right} {p : P ⟶ Q}
    (sq : IsPushout f a b p.right) : IsCardinalPresentable Q κ := by
  let : (Under.forget X).IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ by
      let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
      let : IsConnected J := IsFiltered.isConnected J
      infer_instance⟩
  let : LocallySmall.{w} (Under X) := locallySmall_of_faithful (Under.forget X)
  let : IsCardinalPresentable ((Under.costar X).obj A) κ :=
    (Under.costarAdjForget X).isCardinalPresentable_leftAdjoint_obj κ A
  let : IsCardinalPresentable ((Under.costar X).obj B) κ :=
    (Under.costarAdjForget X).isCardinalPresentable_leftAdjoint_obj κ B
  let attach := ((Under.costarAdjForget X).homEquiv A P).symm a
  have (j : WalkingSpan) :
      IsCardinalPresentable ((span ((Under.costar X).map f) attach).obj j) κ := by
    cases j with
    | none => exact ‹IsCardinalPresentable ((Under.costar X).obj A) κ›
    | some j =>
      cases j
      · exact ‹IsCardinalPresentable ((Under.costar X).obj B) κ›
      · exact ‹IsCardinalPresentable P κ›
  exact isCardinalPresentable_of_isColimit _ (isPushout_costar_attachment sq).isColimit κ
    (hasCardinalLT_of_finite (Arrow WalkingSpan) κ (Fact.out : κ.IsRegular).aleph0_le)

end HigherToposTheory
