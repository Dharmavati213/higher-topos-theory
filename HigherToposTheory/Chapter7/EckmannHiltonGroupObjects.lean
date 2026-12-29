/-
The monoidal and cartesian monoidal structure on `CommGrp C` (`commGrpMonoidalCategoryStruct`,
`commGrpMonoidalCategory`, `commGrpCartesianMonoidalCategory`) adapts Mathlib's
`Grp.instMonoidalCategoryStruct`, `Grp.instMonoidalCategory` and `Grp.instCartesianMonoidalCategory`
from `Mathlib/CategoryTheory/Monoidal/Grp.lean` (lines 466–533) at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2025 Markus Himmel. All rights reserved.
`commGrpGrpObj` follows Mathlib's group object structure on a commutative group object of `Grp C`
(`Mathlib/CategoryTheory/Monoidal/Cartesian/Grp.lean`, lines 253–281, at the same commit).
Copyright (c) 2025 Andrew Yang. All rights reserved.
Both portions are used under Apache 2.0, see LICENSES/Mathlib-Apache-2.0.txt.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.GroupTheory.EckmannHilton

/-!
# Eckmann–Hilton for group objects

The proof of [HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746)
(April 2017, printed pp. 728–729) uses two facts about an ordinary category `C` with finite
products. Group objects in `Grp C` are the same as commutative group objects of `C`, and so are
group objects in `CommGrp C`. This file proves both facts for a cartesian monoidal category `C`.

The proof applies the Eckmann–Hilton argument to every `Y ⟶ X`. Let `X` be a monoid object and
let `m : X ⊗ X ⟶ X` be a second multiplication with a two-sided unit `e`. If `m` is a monoid
morphism, then each `Y ⟶ X` carries two unital operations satisfying the interchange law. The
two operations therefore coincide and are commutative. Taking `Y = X ⊗ X` and `Y = 𝟙_ C`
recovers `m = μ` and `e = η`.

## Main declarations

* `eckmannHilton_eq_mul`, `eckmannHilton_eq_one` and `eckmannHilton_isCommMonObj`: the
  argument for a second unital multiplication that is a monoid morphism.
* `eckmannHilton_grp_mul`, `eckmannHilton_grp_one`, `eckmannHilton_grp_inv` and
  `eckmannHilton_grp_isCommMonObj`: the outer structure of a monoid or group object in `Grp C`
  is the underlying one, and the underlying group object is commutative. The
  `eckmannHilton_commGrp_*` lemmas give the analogue for `CommGrp C`.
* `grpGrpEquivCommGrp : Grp (Grp C) ≌ CommGrp C`.
* `commGrpCartesianMonoidalCategory`: `CommGrp C` is cartesian monoidal, with products computed
  in `Grp C`. Mathlib does not provide this structure at the Book's pinned revision.
* `grpCommGrpEquivCommGrp : Grp (CommGrp C) ≌ CommGrp C`.

The functor of each equivalence forgets the outer structure. The TODO list of
`Mathlib/CategoryTheory/Monoidal/Mon.lean` asks for the monoid analogue `Mon (Mon C) ≌ CommMon C`.
The three core lemmas already apply to monoid objects.

## Hypotheses

The category `C` has a chosen cartesian monoidal structure and a braiding, which Mathlib needs to
make `Grp C` monoidal. A category with finite products has such a structure
(`CartesianMonoidalCategory.ofHasFiniteProducts`). A cartesian monoidal category has a braiding
(`BraidedCategory.ofCartesianMonoidalCategory`), and only one (Mathlib's instance
`Subsingleton (BraidedCategory C)`), so the braiding is no extra hypothesis.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Core

/-! Generic; upstream candidate (hub #3476). The Eckmann–Hilton argument for a monoid object
with a second unital multiplication that is a monoid morphism. -/

variable {X : C} [MonObj X] {m : X ⊗ X ⟶ X} {e : 𝟙_ C ⟶ X}

omit [BraidedCategory C] [MonObj X] in
/-- If `e` is a two-sided unit for `m`, then `toUnit Y ≫ e` is a two-sided unit for the operation
`(f, g) ↦ lift f g ≫ m` on `Y ⟶ X`. -/
private theorem isUnital_hom (one_m : e ▷ X ≫ m = (λ_ X).hom)
    (m_one : X ◁ e ≫ m = (ρ_ X).hom) (Y : C) :
    EckmannHilton.IsUnital (fun f g : Y ⟶ X ↦ lift f g ≫ m) (toUnit Y ≫ e) where
  left_id f := by
    have := lift (toUnit Y) f ≫= one_m
    rwa [lift_whiskerRight_assoc, lift_leftUnitor_hom] at this
  right_id f := by
    have := lift f (toUnit Y) ≫= m_one
    rwa [lift_whiskerLeft_assoc, lift_rightUnitor_hom] at this

/-- Pairing is multiplicative for the product monoid structure on `X ⊗ X`. -/
private theorem lift_mul_lift {Y : C} (a b c d : Y ⟶ X) :
    lift (a * b) (c * d) = lift a c * lift b d := by
  ext <;> simp [MonObj.mul_comp]

variable [IsMonHom m]

/-- A multiplication that is a monoid morphism satisfies the interchange law on `Y ⟶ X`. -/
private theorem distrib_hom (Y : C) (a b c d : Y ⟶ X) :
    lift (a * b) (c * d) ≫ m = (lift a c ≫ m) * (lift b d ≫ m) := by
  rw [lift_mul_lift, MonObj.mul_comp]

/-- **Eckmann–Hilton.** A unital multiplication on a monoid object `X` that is a monoid morphism
`X ⊗ X ⟶ X` is the multiplication of `X`. -/
theorem eckmannHilton_eq_mul (one_m : e ▷ X ≫ m = (λ_ X).hom)
    (m_one : X ◁ e ≫ m = (ρ_ X).hom) : m = μ := by
  have h := EckmannHilton.mul (isUnital_hom one_m m_one (X ⊗ X))
    EckmannHilton.MulOneClass.isUnital (distrib_hom (X ⊗ X))
  simpa [mul_eq_mul] using congrFun₂ h (fst X X) (snd X X)

/-- **Eckmann–Hilton.** The unit of a unital multiplication on a monoid object `X` that is a monoid
morphism `X ⊗ X ⟶ X` is the unit of `X`. -/
theorem eckmannHilton_eq_one (one_m : e ▷ X ≫ m = (λ_ X).hom)
    (m_one : X ◁ e ≫ m = (ρ_ X).hom) : e = η := by
  have h := EckmannHilton.one (isUnital_hom one_m m_one (𝟙_ C))
    EckmannHilton.MulOneClass.isUnital (distrib_hom (𝟙_ C))
  simpa [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), one_eq_one] using h

/-- **Eckmann–Hilton.** A monoid object carrying a second unital multiplication that is a monoid
morphism `X ⊗ X ⟶ X` is commutative. -/
theorem eckmannHilton_isCommMonObj (one_m : e ▷ X ≫ m = (λ_ X).hom)
    (m_one : X ◁ e ≫ m = (ρ_ X).hom) : IsCommMonObj X :=
  (isCommMonObj_iff_isMulCommutative X).2 fun Y ↦
    ⟨EckmannHilton.mul_comm (isUnital_hom one_m m_one Y) EckmannHilton.MulOneClass.isUnital
      (distrib_hom Y)⟩

omit [BraidedCategory C] [MonObj X] [IsMonHom m] in
/-- In a group object, a left inverse of `𝟙 X` for the multiplication is the inverse `ι`. -/
private theorem eq_inv_of_lift_mul {X : C} [GrpObj X] {i : X ⟶ X}
    (h : lift i (𝟙 X) ≫ μ = toUnit X ≫ η) : i = ι := by
  rw [GrpObj.inv_eq_inv]
  exact eq_inv_of_mul_eq_one_left h

end Core

section GrpCase

/-! Generic; upstream candidate (hub #3476). Monoid and group objects in `Grp C`. -/

variable (G : Grp C) [MonObj G]

private theorem grp_one_m : η[G].hom.hom ▷ G.X ≫ μ[G].hom.hom = (λ_ G.X).hom :=
  congr(($(MonObj.one_mul G)).hom.hom)

private theorem grp_m_one : G.X ◁ η[G].hom.hom ≫ μ[G].hom.hom = (ρ_ G.X).hom :=
  congr(($(MonObj.mul_one G)).hom.hom)

/-- The multiplication of a monoid object in `Grp C` is the multiplication of the underlying
group object. -/
theorem eckmannHilton_grp_mul : μ[G].hom.hom = μ[G.X] :=
  eckmannHilton_eq_mul (grp_one_m G) (grp_m_one G)

/-- The unit of a monoid object in `Grp C` is the unit of the underlying group object. -/
theorem eckmannHilton_grp_one : η[G].hom.hom = η[G.X] :=
  eckmannHilton_eq_one (m := μ[G].hom.hom) (grp_one_m G) (grp_m_one G)

/-- The underlying group object of a monoid object in `Grp C` is commutative. -/
theorem eckmannHilton_grp_isCommMonObj : IsCommMonObj G.X :=
  eckmannHilton_isCommMonObj (grp_one_m G) (grp_m_one G)

omit [MonObj G] in
/-- The inverse of a group object in `Grp C` is the inverse of the underlying group object. -/
theorem eckmannHilton_grp_inv [GrpObj G] : ι[G].hom.hom = ι[G.X] := by
  have h := congr(($(GrpObj.left_inv G)).hom.hom)
  change lift ι[G].hom.hom (𝟙 G.X) ≫ μ[G].hom.hom = toUnit G.X ≫ η[G].hom.hom at h
  rw [eckmannHilton_grp_mul, eckmannHilton_grp_one] at h
  exact eq_inv_of_lift_mul h

end GrpCase

section GrpGrp

/-! Generic; upstream candidate (hub #3476). `Grp (Grp C) ≌ CommGrp C`. -/

/-- The underlying commutative group object of a group object in `Grp C`. It forgets the outer
structure; the underlying group object is commutative by `eckmannHilton_grp_isCommMonObj`. -/
@[simps! obj_X map_hom]
def grpGrpToCommGrp : Grp (Grp C) ⥤ CommGrp C where
  obj G := { X := G.X.X, comm := eckmannHilton_grp_isCommMonObj G.X }
  map f := InducedCategory.homMk f.hom.hom

/-- A commutative group object as a group object in `Grp C`, using Mathlib's group object
structure on a commutative group object. -/
@[simps! obj_X map_hom_hom]
def commGrpToGrpGrp : CommGrp C ⥤ Grp (Grp C) where
  obj H := ⟨H.toGrp⟩
  map f := Grp.homMk f.hom

/-- **Eckmann–Hilton.** Group objects in `Grp C` are equivalent to commutative group objects in
`C`. The functor forgets the outer group structure, which agrees with the underlying one. -/
def grpGrpEquivCommGrp : Grp (Grp C) ≌ CommGrp C where
  functor := grpGrpToCommGrp
  inverse := commGrpToGrpGrp
  unitIso := NatIso.ofComponents
    (fun G ↦ Grp.mkIso (Iso.refl G.X)
      (by
        ext
        change η[G.X].hom.hom ≫ 𝟙 _ = η[G.X.X]
        rw [Category.comp_id, eckmannHilton_grp_one])
      (by
        ext
        change μ[G.X].hom.hom ≫ 𝟙 _ = (𝟙 G.X.X ⊗ₘ 𝟙 G.X.X) ≫ μ[G.X.X]
        rw [Category.comp_id, id_tensorHom_id, Category.id_comp, eckmannHilton_grp_mul]))
    (fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun H ↦ Iso.refl _)
    (fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp G := by ext; exact Category.comp_id _

/-- The functor of `grpGrpEquivCommGrp`, followed by the forgetful functor to `Grp C`, forgets the
outer group structure. -/
theorem grpGrpEquivCommGrp_functor_comp_forget₂Grp :
    (grpGrpEquivCommGrp (C := C)).functor ⋙ CommGrp.forget₂Grp C = Grp.forget (Grp C) :=
  rfl

end GrpGrp

section CommGrpCartesian

/-! Generic; upstream candidate (hub #3476). The cartesian monoidal structure on `CommGrp C` and
monoid and group objects in `CommGrp C`. The three instances are orphan instances on a Mathlib
type. Drop them in favour of Mathlib's once Mathlib provides a monoidal structure on `CommGrp C`. -/

open CommGrp

/-- Tensor data on `CommGrp C`, computed in `Grp C`. This is an orphan instance; drop it when
Mathlib provides its own. -/
instance commGrpMonoidalCategoryStruct : MonoidalCategoryStruct (CommGrp C) where
  tensorObj G H := ⟨G.X ⊗ H.X⟩
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  whiskerRight f G := InducedCategory.homMk (f.hom ▷ G.toGrp)
  whiskerLeft G _ _ f := InducedCategory.homMk (G.toGrp ◁ f.hom)
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := (fullyFaithfulForget₂Grp C).preimageIso (α_ X.toGrp Y.toGrp Z.toGrp)
  leftUnitor G := (fullyFaithfulForget₂Grp C).preimageIso (λ_ G.toGrp)
  rightUnitor G := (fullyFaithfulForget₂Grp C).preimageIso (ρ_ G.toGrp)

/-- The monoidal structure on `CommGrp C` whose data is computed in `Grp C`. This is an orphan
instance; drop it when Mathlib provides its own. -/
instance commGrpMonoidalCategory : MonoidalCategory (CommGrp C) where
  tensorHom_def f g := InducedCategory.hom_ext (tensorHom_def f.hom g.hom)
  id_tensorHom_id X₁ X₂ := InducedCategory.hom_ext (id_tensorHom_id X₁.toGrp X₂.toGrp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    InducedCategory.hom_ext (tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := InducedCategory.hom_ext (whiskerLeft_id X.toGrp Y.toGrp)
  id_whiskerRight X Y := InducedCategory.hom_ext (id_whiskerRight X.toGrp Y.toGrp)
  associator_naturality f₁ f₂ f₃ :=
    InducedCategory.hom_ext (associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := InducedCategory.hom_ext (leftUnitor_naturality f.hom)
  rightUnitor_naturality f := InducedCategory.hom_ext (rightUnitor_naturality f.hom)
  pentagon W X Y Z := InducedCategory.hom_ext (pentagon W.toGrp X.toGrp Y.toGrp Z.toGrp)
  triangle X Y := InducedCategory.hom_ext (triangle X.toGrp Y.toGrp)

/-- `CommGrp C` is cartesian monoidal. Products and the terminal object are computed in
`Grp C`. This is an orphan instance; drop it when Mathlib provides its own. -/
instance commGrpCartesianMonoidalCategory : CartesianMonoidalCategory (CommGrp C) where
  isTerminalTensorUnit :=
    .ofUniqueHom (fun G ↦ InducedCategory.homMk (toUnit G.toGrp))
      fun G f ↦ by ext; exact toUnit_unique ..
  fst G H := InducedCategory.homMk (fst G.toGrp H.toGrp)
  snd G H := InducedCategory.homMk (snd G.toGrp H.toGrp)
  tensorProductIsBinaryProduct G H :=
    Limits.BinaryFan.IsLimit.mk _ (fun f g ↦ InducedCategory.homMk (lift f.hom g.hom))
      (by aesop_cat) (by aesop_cat) (by aesop_cat)
  fst_def G H := by ext; apply fst_def
  snd_def G H := by ext; apply snd_def

@[simp]
lemma commGrp_tensorObj_X (G H : CommGrp C) : (G ⊗ H).X = G.X ⊗ H.X := rfl

@[simp]
lemma commGrp_tensorUnit_X : (𝟙_ (CommGrp C)).X = 𝟙_ C := rfl

@[simp]
lemma commGrp_fst_hom (G H : CommGrp C) : (fst G H).hom = fst G.toGrp H.toGrp := rfl

@[simp]
lemma commGrp_snd_hom (G H : CommGrp C) : (snd G H).hom = snd G.toGrp H.toGrp := rfl

@[simp]
lemma commGrp_lift_hom {G H₁ H₂ : CommGrp C} (f : G ⟶ H₁) (g : G ⟶ H₂) :
    (lift f g).hom = lift f.hom g.hom := rfl

/-- A commutative group object is a group object in `CommGrp C`, with the structure maps of the
underlying group object. This is not an instance: for `G : Grp (CommGrp C)` it would compete with
the structure of `G` on `G.X`. -/
@[instance_reducible]
def commGrpGrpObj (H : CommGrp C) : GrpObj H where
  one := InducedCategory.homMk η[H.toGrp]
  mul := InducedCategory.homMk μ[H.toGrp]
  inv := InducedCategory.homMk ι[H.toGrp]
  one_mul := InducedCategory.hom_ext (MonObj.one_mul H.toGrp)
  mul_one := InducedCategory.hom_ext (MonObj.mul_one H.toGrp)
  mul_assoc := InducedCategory.hom_ext (MonObj.mul_assoc H.toGrp)
  left_inv := InducedCategory.hom_ext (GrpObj.left_inv H.toGrp)
  right_inv := InducedCategory.hom_ext (GrpObj.right_inv H.toGrp)

section

attribute [local instance] commGrpGrpObj

/-- Every morphism of commutative group objects respects the structure of `commGrpGrpObj`. -/
theorem commGrpGrpObj_isMonHom {H H' : CommGrp C} (f : H ⟶ H') : IsMonHom f where
  one_hom := InducedCategory.hom_ext (IsMonHom.one_hom f.hom)
  mul_hom := InducedCategory.hom_ext (IsMonHom.mul_hom f.hom)

end

section CommGrpCase

variable (G : CommGrp C) [MonObj G]

private theorem commGrp_one_m :
    η[G].hom.hom.hom ▷ G.X ≫ μ[G].hom.hom.hom = (λ_ G.X).hom :=
  congr(($(MonObj.one_mul G)).hom.hom.hom)

private theorem commGrp_m_one :
    G.X ◁ η[G].hom.hom.hom ≫ μ[G].hom.hom.hom = (ρ_ G.X).hom :=
  congr(($(MonObj.mul_one G)).hom.hom.hom)

/-- The multiplication of a monoid object in `CommGrp C` is the multiplication of the underlying
commutative group object. -/
theorem eckmannHilton_commGrp_mul : μ[G].hom.hom.hom = μ[G.X] :=
  eckmannHilton_eq_mul (commGrp_one_m G) (commGrp_m_one G)

/-- The unit of a monoid object in `CommGrp C` is the unit of the underlying commutative group
object. -/
theorem eckmannHilton_commGrp_one : η[G].hom.hom.hom = η[G.X] :=
  eckmannHilton_eq_one (m := μ[G].hom.hom.hom) (commGrp_one_m G) (commGrp_m_one G)

omit [MonObj G] in
/-- The inverse of a group object in `CommGrp C` is the inverse of the underlying commutative
group object. -/
theorem eckmannHilton_commGrp_inv [GrpObj G] : ι[G].hom.hom.hom = ι[G.X] := by
  have h := congr(($(GrpObj.left_inv G)).hom.hom.hom)
  change lift ι[G].hom.hom.hom (𝟙 G.X) ≫ μ[G].hom.hom.hom = toUnit G.X ≫ η[G].hom.hom.hom at h
  rw [eckmannHilton_commGrp_mul, eckmannHilton_commGrp_one] at h
  exact eq_inv_of_lift_mul h

end CommGrpCase

end CommGrpCartesian

section GrpCommGrp

/-! Generic; upstream candidate (hub #3476). `Grp (CommGrp C) ≌ CommGrp C`. -/

/-- A commutative group object as a group object in `CommGrp C`, with the structure
`commGrpGrpObj`. -/
@[simps! obj_X map_hom_hom]
def commGrpToGrpCommGrp : CommGrp C ⥤ Grp (CommGrp C) where
  obj H := { X := H, grp := commGrpGrpObj H }
  map f := Grp.homMk' { hom := f, isMonHom_hom := commGrpGrpObj_isMonHom f }

/-- **Eckmann–Hilton.** Group objects in `CommGrp C` are equivalent to commutative group objects
in `C`. The functor forgets the outer group structure, which agrees with the underlying one. -/
def grpCommGrpEquivCommGrp : Grp (CommGrp C) ≌ CommGrp C where
  functor := Grp.forget (CommGrp C)
  inverse := commGrpToGrpCommGrp
  unitIso := NatIso.ofComponents
    (fun G ↦ Grp.mkIso (Iso.refl G.X)
      (by
        ext
        change η[G.X].hom.hom.hom ≫ 𝟙 _ = η[G.X.X]
        rw [Category.comp_id, eckmannHilton_commGrp_one])
      (by
        ext
        change μ[G.X].hom.hom.hom ≫ 𝟙 _ = (𝟙 G.X.X ⊗ₘ 𝟙 G.X.X) ≫ μ[G.X.X]
        rw [Category.comp_id, id_tensorHom_id, Category.id_comp, eckmannHilton_commGrp_mul]))
    (fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun H ↦ Iso.refl _)
    (fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp G := by ext; exact Category.comp_id _

end GrpCommGrp

end HigherToposTheory
