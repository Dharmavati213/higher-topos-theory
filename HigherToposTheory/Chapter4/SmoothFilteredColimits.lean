module

public import HigherToposTheory.Chapter4.Cofinality

import HigherToposTheory.Chapter4.RightAnodyneFilteredColimits
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonGluing

/-!
# Filtered colimits of smooth maps

[HTT Proposition 4.1.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=252)
(April 2017, p. 234). In the slice over a fixed simplicial set, filtered colimits
preserve smoothness. Pullback in the stage variable preserves colimits, so the
comparison made by a fixed right anodyne map is a filtered colimit of comparisons.
-/

public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

private theorem isRightAnodyne_pullbackComparison_iff {S : SSet.{u}} {A B : Over S}
    (i : A ⟶ B) (T : Over S) :
    IsRightAnodyne ((Over.pullback T.hom).map i).left ↔
      IsRightAnodyne ((simplicialPullbackComparisonNatTrans i.left i.w).app T) := by
  let e : Arrow.mk ((Over.pullback T.hom).map i).left ≅
      Arrow.mk ((simplicialPullbackComparisonNatTrans i.left i.w).app T) :=
    Arrow.isoMk (pullbackSymmetry A.hom T.hom) (pullbackSymmetry B.hom T.hom) (by
      apply pullback.hom_ext
      · simp [Over.pullback_map_left]
      · simp [Over.pullback_map_left])
  rw [isRightAnodyne_iff_rightAnodyneExtensions, isRightAnodyne_iff_rightAnodyneExtensions]
  exact rightFibrations.llp.arrow_mk_iso_iff e

/-- HTT Proposition 4.1.2.14. The structure map of any filtered colimit cocone
over a fixed simplicial base is smooth if every stage has a smooth structure map. -/
theorem isSmooth_of_isColimit_of_filtered {S : SSet.{u}} {J : Type u} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ Over S} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, IsSmooth (D.obj j).hom) : IsSmooth c.pt.hom := by
  intro A B i hi
  let P := Over.pullback A.hom ⋙ Over.forget A.left
  let Q := Over.pullback B.hom ⋙ Over.forget B.left
  let τ : P ⟶ Q := simplicialPullbackComparisonNatTrans i.left i.w
  let F : J ⥤ Arrow SSet.{u} := {
    obj j := Arrow.mk (τ.app (D.obj j))
    map f := Arrow.homMk (P.map (D.map f)) (Q.map (D.map f)) (τ.naturality _)
    map_id j := by ext <;> simp
    map_comp f g := by ext <;> simp }
  let e : Cocone F := {
    pt := Arrow.mk (τ.app c.pt)
    ι := { app j := Arrow.homMk (P.map (c.ι.app j)) (Q.map (c.ι.app j)) (τ.naturality _)
           naturality j k f := by
             ext <;> simp [F, ← Functor.map_comp] } }
  let : (Over.pullback A.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A.hom
  let : (Over.pullback B.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint B.hom
  have he : IsColimit e := Comma.fstSndJointlyReflectColimit
    (L := 𝟭 SSet.{u}) (R := 𝟭 SSet.{u}) (isColimitOfPreserves P hc) (isColimitOfPreserves Q hc)
  apply (isRightAnodyne_pullbackComparison_iff i c.pt).2
  exact isRightAnodyne_of_isColimit_of_filtered he fun j ↦
    (isRightAnodyne_pullbackComparison_iff i (D.obj j)).1 (h j i hi)

end HigherToposTheory
