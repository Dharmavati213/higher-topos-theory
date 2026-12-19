module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Isomorphisms are a perfect class of morphisms

[HTT Definition A.2.6.12 and Example A.2.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=843)
(April 9, 2017, printed p. 825).

Colimits of arrows are computed on their two endpoints. For the small generating
set of isomorphisms, take the identity arrows on a small filtered generator of
the category. Present the source of an isomorphism using that generator, and
transport the resulting colimit presentation of its identity arrow along the
isomorphism of arrows. A final directed poset supplies the source's index shape.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- A perfect class of morphisms in the sense of HTT Definition A.2.6.12.
The universe `w` measures smallness of both the index posets and the generating
set, independently of the object and morphism universes of the category. -/
structure IsPerfectMorphismClass (W : MorphismProperty C) : Prop where
  /-- Every isomorphism belongs to the class. -/
  containsIsomorphisms : MorphismProperty.isomorphisms C ≤ W
  /-- The class satisfies two-out-of-three. -/
  twoOutOfThree : W.HasTwoOutOfThreeProperty
  /-- Colimits of directed systems of members again belong to the class. -/
  filteredColimits :
    ∀ {J : Type w} [PartialOrder J] [IsFiltered J]
      {D : J ⥤ Arrow C} {c : Cocone D}, IsColimit c →
      (∀ j, W (D.obj j).hom) → W c.pt.hom
  /-- A single small subset of the class generates every member under filtered
  colimits in the arrow category. -/
  smallGenerator :
    ∃ (Q : ObjectProperty (Arrow C)) (_ : ObjectProperty.Small.{w} Q),
      (∀ A, Q A → W A.hom) ∧ ∀ A, W A.hom →
        ∃ (J : Type w) (_ : PartialOrder J) (_ : IsFiltered J),
          Q.colimitsOfShape J A

private theorem isIso_of_isColimit_arrow {J : Type w} [SmallCategory J]
    [HasColimitsOfShape J C] {D : J ⥤ Arrow C} {c : Cocone D}
    (hc : IsColimit c) (h : ∀ j, IsIso (D.obj j).hom) : IsIso c.pt.hom := by
  let α : D ⋙ Arrow.leftFunc ⟶ D ⋙ Arrow.rightFunc :=
    { app j := (D.obj j).hom
      naturality _ _ f := Arrow.w (D.map f) }
  let (j : J) : IsIso (α.app j) := h j
  let : IsIso α := NatIso.isIso_of_isIso_app α
  let cL := Arrow.leftFunc.mapCocone c
  let cR := Arrow.rightFunc.mapCocone c
  have hcL : IsColimit cL := isColimitOfPreserves Arrow.leftFunc hc
  have hcR : IsColimit cR := isColimitOfPreserves Arrow.rightFunc hc
  let hcR' := (IsColimit.precomposeHomEquiv (asIso α) cR).symm hcR
  let e := hcL.coconePointUniqueUpToIso hcR'
  have he : e.hom = c.pt.hom := by
    apply hcL.hom_ext
    intro j
    exact (hcL.comp_coconePointUniqueUpToIso_hom hcR' j).trans (Arrow.w (c.ι.app j)).symm
  rw [← he]
  infer_instance

private def identityArrow : C ⥤ Arrow C where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)

private def identityArrowPresentation {J : Type w} [SmallCategory J] {X : C}
    (p : ColimitPresentation J X) : ColimitPresentation J (identityArrow.obj X) where
  diag := p.diag ⋙ identityArrow
  ι := Functor.whiskerRight p.ι identityArrow
  isColimit := Comma.fstSndJointlyReflectColimit p.isColimit p.isColimit

/-- In a locally presentable category the class of all isomorphisms is perfect
(HTT Example A.2.6.13). -/
theorem isPerfectMorphismClass_isomorphisms (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] :
    IsPerfectMorphismClass.{w} (MorphismProperty.isomorphisms C) where
  containsIsomorphisms := le_rfl
  twoOutOfThree := inferInstance
  filteredColimits hc h := isIso_of_isColimit_arrow hc h
  smallGenerator := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
    obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
    refine ⟨P.strictMap identityArrow, inferInstance, ?_, ?_⟩
    · rintro _ ⟨X, hX⟩
      exact inferInstanceAs (IsIso (𝟙 X))
    · intro A hA
      obtain ⟨I, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape A.left
      let : IsFiltered I := isFiltered_of_isCardinalFiltered I κ
      obtain ⟨J, _, _, _, F, _⟩ := IsFiltered.exists_directed I
      let e : identityArrow.obj A.left ≅ A :=
        Arrow.isoMk (Iso.refl _) (@asIso _ _ _ _ A.hom hA) (by
          change 𝟙 A.left ≫ A.hom = 𝟙 A.left ≫ A.hom
          rfl)
      let q := (identityArrowPresentation p.toColimitPresentation).ofIso e
      exact ⟨J, inferInstance, inferInstance, ⟨q.reindex F, fun j ↦ ⟨_, p.prop_diag_obj (F.obj j)⟩⟩⟩

end HigherToposTheory
