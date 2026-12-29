module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Ordinary presentable categories

[HTT, Definitions A.1.1.1–A.1.1.2 and Remark A.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=806)
(April 9, 2017, printed p. 788).

The source tests compactness on partially ordered sets. A final functor from a
directed poset extends the test to the filtered categories used by Mathlib.
For presentability, the source's small family of colimit generators is a strong
generator, and the generator objects are compact at a common regular cardinal.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- The compactness test of HTT Definition A.1.1.1 on small directed posets.
Lifting the hom sets to the maximum of the index and hom universes allows
the colimit of hom sets to be formed even when the indices are larger. -/
def IsPosetCompact (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop :=
  ∀ (J : Type w) [PartialOrder J] [IsCardinalFiltered J κ]
    (D : J ⥤ C) [HasColimit D],
    Function.Bijective (colimit.post D (uliftCoyoneda.{w}.obj (op X)))

/-- A compact object's canonical hom-colimit comparison for a directed poset is bijective. -/
theorem IsPosetCompact.bijective_colimit_post {X : C} {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (h : IsPosetCompact X κ) {J : Type w} [PartialOrder J] [IsCardinalFiltered J κ]
    (D : J ⥤ C) [HasColimit D] :
    Function.Bijective (colimit.post D (uliftCoyoneda.{w}.obj (op X))) :=
  h J D

/-- The poset test agrees with Mathlib's test on all small cardinal-filtered categories. -/
theorem isPosetCompact_iff_isCardinalPresentable (X : C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : IsPosetCompact X κ ↔ IsCardinalPresentable X κ := by
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{w}]
  let H := uliftCoyoneda.{w}.obj (op X)
  constructor
  · intro h
    constructor
    intro J _ _
    obtain ⟨P, _, _, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
    let : PreservesColimitsOfShape P H := by
      constructor
      intro D
      constructor
      intro c hc
      let : HasColimit D := ⟨⟨c, hc⟩⟩
      have : IsIso (colimit.post D H) := (isIso_iff_bijective _).2 (h P D)
      let := preservesColimit_of_isIso_post H D
      exact ⟨isColimitOfPreserves H hc⟩
    exact Functor.Final.preservesColimitsOfShape_of_final e H
  · intro h J _ _ D _
    let := Functor.preservesColimitsOfShape_of_isCardinalAccessible H κ J
    exact (isIso_iff_bijective _).1 inferInstance

/-- The four ordinary presentability conditions of HTT Definition A.1.1.2.
The universe `w` sets the size of diagrams, generator sets and small hom sets. -/
structure IsOrdinaryPresentable (C : Type u) [Category.{v} C] : Prop where
  /-- All small diagrams admit colimits. -/
  smallColimits : HasColimitsOfSize.{w, w} C
  /-- One fixed small set of generators supplies a small colimit presentation of every object. -/
  colimitGenerators : ∃ (P : ObjectProperty C) (_ : ObjectProperty.Small.{w} P),
    ∀ X : C, ∃ (J : Type w) (_ : SmallCategory J), P.colimitsOfShape J X
  /-- Every object is compact at some small regular cardinal. -/
  compactObjects : ∀ X : C, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsPosetCompact X κ
  /-- Every hom set is small. -/
  smallHoms : LocallySmall.{w} C

/-- Ordinary presentability in HTT agrees with local presentability in Mathlib. -/
theorem isOrdinaryPresentable_iff_isLocallyPresentable (C : Type u) [Category.{v} C] :
    IsOrdinaryPresentable.{w} C ↔ IsLocallyPresentable.{w} C := by
  constructor
  · intro h
    let := h.smallColimits
    let := h.smallHoms
    obtain ⟨P, _, hP⟩ := h.colimitGenerators
    have hcompact (x : Subtype P) :
        ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsCardinalPresentable x.val κ := by
      obtain ⟨κ, _, hκ⟩ := h.compactObjects x.val
      exact ⟨κ, inferInstance, (isPosetCompact_iff_isCardinalPresentable x.val κ).1 hκ⟩
    choose κ hregular hcompact using hcompact
    obtain ⟨τ, hτ, hbound⟩ :=
      HasCardinalLT.exists_regular_cardinal_forall (fun x ↦ (κ x).ord.ToType)
    let : Fact τ.IsRegular := ⟨hτ⟩
    refine ⟨⟨τ, inferInstance, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C τ).2
      ⟨P, inferInstance, ObjectProperty.IsStrongGenerator.mk_of_exists_colimitsOfShape hP, ?_⟩⟩⟩
    intro X hX
    let x : Subtype P := ⟨X, hX⟩
    let := hregular x
    have hle : κ x ≤ τ := le_of_lt (by
      simpa only [hasCardinalLT_iff_cardinal_mk_lt, mk_toType, card_ord] using hbound x)
    exact isCardinalPresentable_monotone C hle X (hcompact x)
  · intro h
    let := h
    refine ⟨inferInstance, ?_, ?_, inferInstance⟩
    · obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
      obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
      refine ⟨P, inferInstance, fun X ↦ ?_⟩
      obtain ⟨J, _, _, hX⟩ := hP.exists_colimitsOfShape X
      exact ⟨J, inferInstance, hX⟩
    · intro X
      have : IsPresentable.{w} X := inferInstance
      obtain ⟨κ, _, hκ⟩ := Functor.IsAccessible.exists_cardinal (coyoneda.obj (op X))
      exact ⟨κ, inferInstance, (isPosetCompact_iff_isCardinalPresentable X κ).2 hκ⟩

end HigherToposTheory
