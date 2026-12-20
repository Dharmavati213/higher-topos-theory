module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Cobase change along a filtered tail

The successor step in the proof of
[HTT A.1.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=825)
uses the pushouts along a fixed map out of one stage. The tail under that stage
has a colimit cocone on the specified pushout, and a compact map into that
pushout factors through a stage of the tail.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w vJ uJ v u

namespace HigherToposTheory.FilteredCobaseChange

noncomputable section

variable {J : Type uJ} [Category.{vJ} J] {C : Type u} [Category.{v} C]
  {D : J ⥤ C} {i : J} {Y : C} (p : D.obj i ⟶ Y) [HasPushoutsAlong p]

/-- The diagram of pushouts `Xⱼ ⨿_{Xᵢ} Y` along the arrows `i ⟶ j`. -/
abbrev diagram : Under i ⥤ C :=
  Under.post (X := i) D ⋙ (Under.pushout p ⋙ Under.forget Y)

variable {c : Cocone D} {Z : C} {l : c.pt ⟶ Z} {r : Y ⟶ Z}
  (sq : IsPushout (c.ι.app i) p l r)

/-- The cocone on the tail pushouts with the specified pushout apex. -/
@[expose] def cocone : Cocone (diagram p) :=
  ((Under.pushout p ⋙ Under.forget Y).mapCocone (c.underPost i)).extend sq.isoPushout.inv

/-- The cocone map restricts on the diagram stage to the original cocone map followed by `l`. -/
@[reassoc (attr := simp)]
theorem inl_cocone (j : Under i) :
    pushout.inl (D.map j.hom) p ≫ (cocone p sq).ι.app j = c.ι.app j.right ≫ l := by
  have h : pushout.inl (D.map j.hom) p ≫
      ((Under.pushout p ⋙ Under.forget Y).mapCocone (c.underPost i)).ι.app j =
      c.ι.app j.right ≫ pushout.inl (c.ι.app i) p :=
    pushout.inl_desc _ _ _
  change pushout.inl (D.map j.hom) p ≫ (_ ≫ sq.isoPushout.inv) = _
  erw [← Category.assoc, h]
  rw [Category.assoc, sq.inl_isoPushout_inv]

/-- The cocone map restricts on `Y` to the specified right pushout leg. -/
@[reassoc (attr := simp)]
theorem inr_cocone (j : Under i) :
    pushout.inr (D.map j.hom) p ≫ (cocone p sq).ι.app j = r := by
  have h : pushout.inr (D.map j.hom) p ≫
      ((Under.pushout p ⋙ Under.forget Y).mapCocone (c.underPost i)).ι.app j =
      pushout.inr (c.ι.app i) p :=
    pushout.inr_desc _ _ _
  change pushout.inr (D.map j.hom) p ≫ (_ ≫ sq.isoPushout.inv) = _
  erw [← Category.assoc, h]
  rw [sq.inr_isoPushout_inv]

/-- The specified pushout is a colimit of the stage pushouts on the filtered tail. -/
def isColimit [IsFiltered J] (hc : IsColimit c) : IsColimit (cocone p sq) := by
  let : IsConnected (Under i) := IsFiltered.isConnected (Under i)
  exact (isColimitOfPreserves (Under.pushout p ⋙ Under.forget Y) (hc.underPost i)).ofIsoColimit
    (Cocone.ext sq.isoPushout.symm (fun _ ↦ rfl))

/-- A map from a κ-presentable object factors through an actual tail pushout and its cocone map. -/
theorem exists_factorization (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [EssentiallySmall.{w} J] [IsCardinalFiltered J κ] (hc : IsColimit c)
    {P : C} [IsCardinalPresentable P κ] (f : P ⟶ Z) :
    ∃ (j : Under i) (g : P ⟶ pushout (D.map j.hom) p), g ≫ (cocone p sq).ι.app j = f := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : EssentiallySmall.{w} (Under i) :=
    show EssentiallySmall.{w} (StructuredArrow i (𝟭 J)) from inferInstance
  exact IsCardinalPresentable.exists_hom_of_isColimit κ (isColimit p sq hc) f

end

end HigherToposTheory.FilteredCobaseChange
