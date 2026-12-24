module

import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories

open CategoryTheory SSet

universe u

namespace HigherToposTheory

-- The module exposes the body of the predicate. It is the predicate
-- `PresentableSectionLocalization.IsStronglyReflectiveSubcategory` of Book PR #1731.
example {C : SSet.{u + 1}} (P : ObjectProperty C.HomotopyCategory) :
    IsStronglyReflectiveSubcategory.{u, u + 1} P ↔
      IsReflectiveSubcategory P ∧ P.IsClosedUnderIsomorphisms ∧
        IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) :=
  Iff.rfl

-- The hypothesis `h17` of Book PR #1731 (HTT Lemma 5.5.4.17), at `v = u + 1`.
example : ∀ {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C},
    IsPresentableQuasicategory.{u, u + 1} C → IsPresentableQuasicategory.{u, u + 1} D →
    IsQuasicategoryLeftAdjoint f g → ∀ P : ObjectProperty C.HomotopyCategory,
    IsStronglyReflectiveSubcategory.{u, u + 1} P →
    IsStronglyReflectiveSubcategory.{u, u + 1} (P.inverseImage (mapHomotopyCategory g)) :=
  fun hC hD hfg _ hP ↦ hP.inverseImage_rightAdjoint hC hD hfg

-- The hypothesis `hInter` of Book PR #1731 (HTT Lemma 5.5.4.18), at `v = u + 1`, for an
-- arbitrary ambient quasicategory; #1731 uses the section space of a presentable fibration.
-- No quasicategory instance on `C` is needed.
example (C : SSet.{u + 1}) : ∀ {I : Type (u + 1)} [Small.{u} I]
    (P : I → ObjectProperty C.HomotopyCategory),
    IsPresentableQuasicategory.{u, u + 1} C →
    (∀ i, IsStronglyReflectiveSubcategory.{u, u + 1} (P i)) →
    IsStronglyReflectiveSubcategory.{u, u + 1} (fun x ↦ ∀ i, P i x) :=
  fun P hC hP ↦ IsStronglyReflectiveSubcategory.iInf hC P hP

end HigherToposTheory
