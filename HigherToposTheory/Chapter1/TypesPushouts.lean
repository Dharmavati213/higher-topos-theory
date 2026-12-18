module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

/-- In a pushout square of types, the right map `r` is injective at every element outside the
image of the top map `t`: the predicates `z = x` on `X₂` and `False` on `X₃` glue to a
predicate on `X₄`. This is a Mathlib candidate, next to `Types.eq_or_eq_of_isPushout'`. -/
theorem eq_of_isPushout_of_notMem_range {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPushout t l r b) {x y : X₂} (hx : x ∉ Set.range t)
    (hxy : r x = r y) : x = y := by
  have w : t ≫ TypeCat.ofHom (fun z ↦ ULift.up.{u} (z = x)) =
      l ≫ TypeCat.ofHom (fun _ ↦ ULift.up.{u} False) := by
    ext s; exact ⟨fun hs ↦ hx ⟨s, hs⟩, False.elim⟩
  have hr := ConcreteCategory.congr_hom (h.inl_desc _ _ w)
  have := (hr x).symm.trans ((congrArg (h.desc _ _ w) hxy).trans (hr y))
  exact ((congrArg ULift.down this).mp rfl).symm

end HigherToposTheory
