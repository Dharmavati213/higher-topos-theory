module

import HigherToposTheory.Chapter2.NerveCartesianFibrations
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! HTT Remark 2.4.2.2, with examples and counterexamples.
Run `lake env lean -DwarningAsError=true Examples/NerveCartesianFibrations.lean` after
building the Book. -/

open CategoryTheory HigherToposTheory SSet

universe u v

namespace NerveCartesianFibrationsTests

/-! ### A Grothendieck fibration

The projection from the Grothendieck construction of a pseudofunctor `𝒮ᵒᵖ ⥤ Cat` is a
Grothendieck fibration in Mathlib, so its nerve is a Cartesian fibration. Mathlib's `nerveMap`
needs the total category and the base in the same universes. -/

example {𝒮 : Type u} [Category.{v} 𝒮] (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, u}) :
    IsCartesianFibration (nerveMap (Pseudofunctor.CoGrothendieck.forget F)) :=
  isCartesianFibration_nerveMap _

/-! ### A functor that is not a fibration

The functor `Fin 1 ⥤ Fin 2` picking out `1`. The base arrow `0 ⟶ 1` ends at the image of the
only object but has no lift at all, since nothing lies over `0`. -/

/-- The functor from the point to the walking arrow at its target. -/
abbrev pickOne : Fin 1 ⥤ Fin 2 :=
  (monotone_const : Monotone fun _ : Fin 1 => (1 : Fin 2)).functor

example : ¬ IsCartesianFibration (nerveMap pickOne) := by
  rw [isCartesianFibration_nerveMap_iff_isFibered]
  intro _
  obtain ⟨b, φ, _⟩ := IsPreFibered.exists_isCartesian pickOne (a := 0) rfl
    (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  exact absurd (IsHomLift.domain_eq pickOne (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) φ)
    (show (1 : Fin 2) ≠ 0 by decide)

-- Directly: no edge of `N(Fin 1)` lies over the edge `0 ⟶ 1` of `N(Fin 2)`.
open scoped Simplicial in
example : ¬ ∃ f' : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 1),
    f' ≫ nerveMap pickOne =
      SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)) := by
  rintro ⟨f', h⟩
  have h₀ := congrArg (fun e : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) =>
    (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋1⦌) e).obj 0) h
  exact absurd h₀ (show (1 : Fin 2) ≠ 0 by decide)

/-! ### Prefibered is not enough

Four objects over `Fin 3`: `w` and `x₀` over `0`, `x₁` over `1` and `x₂` over `2`, ordered by
`w ≤ x₀ ≤ x₂` and `w ≤ x₁ ≤ x₂`. Every arrow of the base has a lift that is Cartesian in
Mathlib's weak sense, so the projection is `IsPreFibered`. The lift `x₁ ⟶ x₂` of `1 ⟶ 2` is
not strongly Cartesian: `x₀ ⟶ x₂` lies over `0 ⟶ 1 ⟶ 2` and does not factor through `x₁`.
So the projection is not `IsFibered` and its nerve is not a Cartesian fibration. -/

inductive Obj
  | w | x₀ | x₁ | x₂
  deriving DecidableEq

namespace Obj

instance : Fintype Obj :=
  ⟨{w, x₀, x₁, x₂}, fun a => by cases a <;> decide⟩

/-- The order relation as a Boolean table. -/
def leb : Obj → Obj → Bool
  | w, _ => true
  | x₀, x₀ | x₀, x₂ => true
  | x₁, x₁ | x₁, x₂ => true
  | x₂, x₂ => true
  | _, _ => false

instance : Preorder Obj where
  le a b := leb a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide

instance : DecidableRel (α := Obj) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (leb a b = true))

/-- The projection to `Fin 3`. -/
def rank : Obj → Fin 3
  | w => 0 | x₀ => 0 | x₁ => 1 | x₂ => 2

theorem rank_monotone : Monotone rank := by
  intro a b
  cases a <;> cases b <;> decide

/-- The chosen domain of a weakly Cartesian lift of `R ⟶ rank a` with target `a`. -/
def pick : Obj → Fin 3 → Obj
  | x₁, 0 => w
  | x₂, 0 => x₀
  | x₂, 1 => x₁
  | a, _ => a

theorem pick_spec : ∀ (a : Obj) (R : Fin 3), R ≤ rank a →
    pick a R ≤ a ∧ rank (pick a R) = R ∧ ∀ a', a' ≤ a → rank a' = R → a' ≤ pick a R := by
  decide

end Obj

open Obj

/-- The projection as a functor. -/
abbrev proj : Obj ⥤ Fin 3 := rank_monotone.functor

/-- In the preorder `Obj`, a lift is Cartesian in Mathlib's weak sense when its domain is the
largest object over `R` below its target. -/
theorem isCartesian_of_greatest {R S : Fin 3} (f : R ⟶ S) {b a : Obj} (φ : b ⟶ a)
    (hb : rank b = R) (ha : rank a = S) (hmax : ∀ a', a' ≤ a → rank a' = R → a' ≤ b) :
    proj.IsCartesian f φ :=
  have : proj.IsHomLift f φ := IsHomLift.of_fac _ _ _ hb ha (Subsingleton.elim _ _)
  { universal_property := fun {a'} φ' _ =>
      have h := IsHomLift.domain_eq proj f φ'
      ⟨homOfLE (hmax a' (leOfHom φ') h),
        ⟨IsHomLift.of_fac _ _ _ h hb (Subsingleton.elim _ _), Subsingleton.elim _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩ }

instance : proj.IsPreFibered where
  exists_isCartesian' {a} {R} f :=
    have spec := pick_spec a R (leOfHom f)
    ⟨pick a R, homOfLE spec.1, isCartesian_of_greatest f _ spec.2.1 rfl spec.2.2⟩

/-- The lift `x₁ ⟶ x₂` of `1 ⟶ 2`. -/
abbrev upper : x₁ ⟶ x₂ := homOfLE (by decide)

instance : proj.IsCartesian (proj.map upper) upper :=
  isCartesian_of_greatest _ _ rfl rfl (by decide)

theorem not_isStronglyCartesian_upper : ¬ proj.IsStronglyCartesian (proj.map upper) upper := by
  intro _
  let g : proj.obj x₀ ⟶ proj.obj x₁ := homOfLE (by decide)
  let φ' : x₀ ⟶ x₂ := homOfLE (by decide)
  have : proj.IsHomLift (g ≫ proj.map upper) φ' :=
    IsHomLift.of_fac _ _ _ rfl rfl (Subsingleton.elim _ _)
  obtain ⟨χ, _⟩ := Functor.IsStronglyCartesian.universal_property' (p := proj)
    (f := proj.map upper) (φ := upper) g φ'
  exact absurd (leOfHom χ) (by decide)

-- The edge `x₁ ⟶ x₂` is Cartesian in Mathlib's weak sense but is not a Cartesian edge.
example : proj.IsCartesian (proj.map upper) upper ∧
    ¬ IsCartesianEdge (nerveMap proj) (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ upper)) :=
  ⟨inferInstance, fun h =>
    not_isStronglyCartesian_upper ((isCartesianEdge_nerveMap_iff_isStronglyCartesian _ _).1 h)⟩

-- The projection is prefibered, but its nerve is not a Cartesian fibration.
example : proj.IsPreFibered ∧ ¬ IsCartesianFibration (nerveMap proj) := by
  refine ⟨inferInstance, fun h => not_isStronglyCartesian_upper ?_⟩
  have := (isCartesianFibration_nerveMap_iff_isFibered proj).1 h
  infer_instance

end NerveCartesianFibrationsTests
