module

public import HigherToposTheory.Chapter2.NerveCartesianFibrations
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Fibers and Cartesian arrows in nerves of posets

For a monotone map, a strongly Cartesian arrow into an element is determined
by a greatest element. The nerve of the fiber subposet is the strict fiber
of the nerve map at the corresponding vertex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- An order relation is strongly Cartesian over its image exactly when its
source is greatest among the elements below the target whose image is at most the
image of the source. -/
theorem isStronglyCartesian_orderHom_iff {A B : Type u} [PartialOrder A] [PartialOrder B]
    (f : A →o B) {a b : A} (hab : a ≤ b) :
    f.monotone.functor.IsStronglyCartesian (f.monotone.functor.map (homOfLE hab))
      (homOfLE hab) ↔ ∀ x, x ≤ b → f x ≤ f a → x ≤ a := by
  let F := f.monotone.functor
  constructor
  · intro hf x hxb hxa
    let g : F.obj x ⟶ F.obj a := homOfLE hxa
    let φ : x ⟶ b := homOfLE hxb
    have hl : F.IsHomLift (g ≫ F.map (homOfLE hab)) φ := by
      have e : g ≫ F.map (homOfLE hab) = F.map φ := Subsingleton.elim _ _
      rw [e]
      exact IsHomLift.map F φ
    obtain ⟨χ, _, _⟩ := hf.universal_property' g φ
    exact leOfHom χ
  · intro h
    refine { toIsHomLift := IsHomLift.map F _, universal_property' := ?_ }
    intro x g φ _
    let χ : x ⟶ a := homOfLE (h x (leOfHom φ) (leOfHom g))
    refine ⟨χ, ⟨?_, Subsingleton.elim _ _⟩, fun χ' _ ↦ Subsingleton.elim _ _⟩
    have e : g = F.map χ := Subsingleton.elim _ _
    rw [e]
    exact IsHomLift.map F χ

/-- Greatest lifts over prescribed base objects give a fibered functor of posets. -/
theorem isFibered_orderHom_of_exists_greatest {A B : Type u} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (h : ∀ (b : A) (k : B), k ≤ f b →
      ∃ a : A, ∃ _ : a ≤ b, f a = k ∧ ∀ x, x ≤ b → f x ≤ f a → x ≤ a) :
    f.monotone.functor.IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro b k g
  obtain ⟨a, hab, ha, hgreatest⟩ := h b k (leOfHom g)
  subst k
  refine ⟨a, homOfLE hab, ?_⟩
  have e : g = f.monotone.functor.map (homOfLE hab) := Subsingleton.elim _ _
  rw [e]
  exact (isStronglyCartesian_orderHom_iff f hab).2 hgreatest

/-- The subposet of objects of a poset over one specified base object. -/
abbrev OrderHomFiber {A B : Type u} [PartialOrder A] [PartialOrder B] (f : A →o B) (s : B) :=
  {x : A // f x = s}

/-- Inclusion of a strict fiber of a monotone map. -/
def orderHomFiberInclusion {A B : Type u} [PartialOrder A] [PartialOrder B] (f : A →o B) (s : B) :
    OrderHomFiber f s →o A := ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- The vertex map of the nerve of a poset represented by a base object. -/
abbrev posetNerveVertex {B : Type u} [PartialOrder B] (s : B) : (Δ[0] : SSet.{u}) ⟶ nerve B :=
  SSet.const (ComposableArrows.mk₀ s)

/-- The vertex recovered from the simplex of a vertex map represents that map. -/
theorem posetNerveVertex_yonedaEquiv_obj {B : Type u} [PartialOrder B]
    (s : (Δ[0] : SSet.{u}) ⟶ nerve B) :
    posetNerveVertex ((SSet.yonedaEquiv s).obj 0) = s := by
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_const (X := nerve B) (ComposableArrows.mk₀ _)).trans ?_
  exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The nerve of the strict fiber subposet is the simplicial pullback over
the corresponding vertex. -/
theorem posetNerveFiber_isPullback {A B : Type u} [PartialOrder A] [PartialOrder B] (f : A →o B) (s : B) :
    IsPullback (nerveMap (orderHomFiberInclusion f s).monotone.functor) (stdSimplex.isTerminalObj₀.from _)
      (nerveMap f.monotone.functor) (posetNerveVertex s) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun i ↦ (x.obj i).property) (fun _ _ ↦ Subsingleton.elim _ _)
  · intro x y h
    exact ComposableArrows.ext (fun i ↦ Subtype.ext
      (congrArg (fun z : (nerve A).obj d ↦ z.obj i) h.1)) (fun _ _ ↦ Subsingleton.elim _ _)
  · intro x t h
    let y : (nerve (OrderHomFiber f s)).obj d :=
      (show Monotone (fun i ↦ (⟨x.obj i,
          congrArg (fun z : (nerve B).obj d ↦ z.obj i) h⟩ : OrderHomFiber f s)) from
        fun _ _ h' ↦ leOfHom (x.map (homOfLE h'))).functor
    refine ⟨y, ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _), ?_⟩
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext'
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _

end HigherToposTheory
