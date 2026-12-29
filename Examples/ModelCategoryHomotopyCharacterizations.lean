module

import HigherToposTheory.Chapter1.ModelCategoryHomotopyCharacterizations
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Cylinder and path homotopies in the trivial model structure

Use the trivial model structure of HTT Example A.2.1.2 on types to check
Proposition A.2.2.1 on actual cylinder and path objects.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheory.Examples

local instance : CategoryWithCofibrations (Type 0) := ⟨⊤⟩
local instance : CategoryWithFibrations (Type 0) := ⟨⊤⟩
local instance : CategoryWithWeakEquivalences (Type 0) := ⟨MorphismProperty.isomorphisms _⟩

local instance : ModelCategory (Type 0) where
  cm2 := by
    change (MorphismProperty.isomorphisms (Type 0)).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (MorphismProperty.isomorphisms (Type 0)).IsStableUnderRetracts
    infer_instance
  cm3b := ⟨by intros; trivial⟩
  cm3c := ⟨by intros; trivial⟩
  cm4a i _ _ hi _ := by
    have : IsIso i := hi.mem
    infer_instance
  cm4b _ p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun {X Y} f ↦ ⟨{
    Z := X
    i := 𝟙 X
    p := f
    hi := ⟨by trivial, by change IsIso (𝟙 X); infer_instance⟩
    hp := by trivial }⟩⟩
  cm5b := ⟨fun {X Y} f ↦ ⟨{
    Z := Y
    i := f
    p := 𝟙 Y
    hi := by trivial
    hp := ⟨by trivial, by change IsIso (𝟙 Y); infer_instance⟩ }⟩⟩

local instance {X Y : Type} (f : X ⟶ Y) : Cofibration f := ⟨trivial⟩
local instance {X Y : Type} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩

private def unitCylinder : Cylinder (PUnit : Type) where
  I := PUnit
  i₀ := 𝟙 _
  i₁ := 𝟙 _
  π := 𝟙 _

private def boolPath : PathObject (Bool : Type) where
  P := Bool
  ι := 𝟙 _
  p₀ := 𝟙 _
  p₁ := 𝟙 _

/-- A cylinder homotopy for a constant map yields a path homotopy with that actual map. -/
example :
    Nonempty (boolPath.RightHomotopy
      (TypeCat.ofHom (fun _ : PUnit ↦ true)) (TypeCat.ofHom (fun _ : PUnit ↦ true))) := by
  let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  have h : ∃ P : Cylinder (PUnit : Type), P.IsGood ∧ Nonempty (P.LeftHomotopy f f) :=
    ⟨unitCylinder, ⟨inferInstance⟩, ⟨{ h := f, h₀ := Category.id_comp _, h₁ := Category.id_comp _ }⟩⟩
  have hAll : ∀ P : PathObject (Bool : Type), P.IsGood → Nonempty (P.RightHomotopy f f) :=
    ((modelCategory_homotopy_tfae f f).out 2 3).mp h
  exact hAll boolPath ⟨inferInstance⟩

/-- A good cylinder cannot homotope the two distinct Boolean points in this model. -/
example : ¬ ∃ P : Cylinder (PUnit : Type), P.IsGood ∧ Nonempty (P.LeftHomotopy
    (TypeCat.ofHom (fun _ ↦ false)) (TypeCat.ofHom (fun _ ↦ true))) := by
  let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
  let g : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  change ¬ ∃ P : Cylinder (PUnit : Type), P.IsGood ∧ Nonempty (P.LeftHomotopy f g)
  intro h
  have hAll : ∀ P : PathObject (Bool : Type), P.IsGood → Nonempty (P.RightHomotopy f g) :=
    ((modelCategory_homotopy_tfae f g).out 2 3).mp h
  obtain ⟨path⟩ := hAll boolPath ⟨inferInstance⟩
  have hfg : f = g := path.h₀.symm.trans path.h₁
  exact Bool.noConfusion (ConcreteCategory.congr_hom hfg PUnit.unit)

end HigherToposTheory.Examples
