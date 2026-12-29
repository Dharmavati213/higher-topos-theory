module

import HigherToposTheory.Chapter1.IdempotentChainDescent
import Mathlib.CategoryTheory.Presentable.Type

/-! A constant endomorphism of the union of finite subsets of `ℕ` descends
to a nonidentity idempotent on a sequence starting at the singleton `{1}`. -/

open CategoryTheory Limits

namespace HigherToposTheory

private abbrev FiniteSubsets := HasCardinalLT.Set ℕ Cardinal.aleph0
private abbrev diagram := HasCardinalLT.Set.functor ℕ Cardinal.aleph0
private abbrev unionCocone := HasCardinalLT.Set.cocone ℕ Cardinal.aleph0

private def singletonOne : FiniteSubsets :=
  ⟨{1}, by
    let : Finite (↥({1} : Set ℕ)) := (Set.finite_singleton _).to_subtype
    exact hasCardinalLT_of_finite _ _ le_rfl⟩

private def zeroMap : unionCocone.pt ⟶ unionCocone.pt := ↾fun _ ↦ (0 : ℕ)

example :
    ∃ (u : ℕ ⥤ FiniteSubsets), u.obj 0 = singletonOne ∧
      ∃ t : colimit (u ⋙ diagram) ⟶ colimit (u ⋙ diagram),
        t ≫ t = t ∧ t ≠ 𝟙 _ ∧
          t ≫ colimit.desc _ (unionCocone.whisker u) =
            colimit.desc _ (unionCocone.whisker u) ≫ zeroMap := by
  let : Fact Cardinal.aleph0.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨u, hzero, t, hIdem, hComp⟩ :=
    exists_sequential_idempotent_descent Cardinal.aleph0
      (HasCardinalLT.Set.isColimitCocone ℕ Cardinal.aleph0 le_rfl)
      (fun s ↦ s.2.isCardinalPresentable) (e := zeroMap) rfl singletonOne
  refine ⟨u, hzero, t, hIdem, ?_, hComp⟩
  intro ht
  have h := congrArg (colimit.ι (u ⋙ diagram) 0 ≫ ·) hComp
  rw [ht, Category.id_comp, colimit.ι_desc, ← Category.assoc, colimit.ι_desc] at h
  obtain ⟨x, hx⟩ : ∃ x : (u ⋙ diagram).obj 0, x.val = 1 := by
    change ∃ x : ↥(u.obj 0).1, x.val = 1
    rw [hzero]
    exact ⟨⟨1, rfl⟩, rfl⟩
  have hx' := congrArg (fun f : (u ⋙ diagram).obj 0 ⟶ unionCocone.pt ↦ f x) h
  change x.val = 0 at hx'
  have : (1 : ℕ) = 0 := hx.symm.trans hx'
  exact Nat.one_ne_zero this

end HigherToposTheory
