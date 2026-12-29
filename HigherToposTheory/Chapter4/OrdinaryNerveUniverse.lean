module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Category.Cat.AsSmall
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Raising universes in ordinary nerves

The ordinary nerve of `AsSmall C` is the pointwise universe lift of the
ordinary nerve of `C`. The comparison uses `AsSmall.up` and `AsSmall.down`
on each chain. It is natural for the lifted ordinary functor used by
`Cat.asSmallFunctor`. The structured-arrow category also commutes with
this lift, preserving the projection to the domain category. This is the
ordinary-category comparison needed to use the comma criterion in
[HTT Variant 4.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273)
in a common raised universe.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace HigherToposTheory

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The lift of an ordinary functor used by Mathlib's `Cat.asSmallFunctor`. -/
abbrev asSmallLift (F : C ⥤ D) : AsSmall.{w} C ⥤ AsSmall.{w} D :=
  (Cat.asSmallFunctor.{w}.map F.toCatHom).toFunctor

/-- Lift a chain in the ordinary nerve by lifting each object and arrow. -/
def nerveAsSmallIso (C : Type u) [Category.{v} C] :
    SSet.uliftFunctor.{w, max u v}.obj (nerve C) ≅ nerve (AsSmall.{w} C) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun x ↦ ((AsSmall.up (C := C)).mapComposableArrows n.unop.len).obj x.down
      invFun := fun x ↦ ULift.up (((AsSmall.down (C := C)).mapComposableArrows n.unop.len).obj x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- In each degree, the forward comparison is postcomposition by `AsSmall.up`. -/
theorem nerveAsSmallIso_hom_app (n : SimplexCategoryᵒᵖ)
    (s : (SSet.uliftFunctor.{w, max u v}.obj (nerve C)).obj n) :
    (nerveAsSmallIso.{u, v, w} C).hom.app n s =
      ((AsSmall.up (C := C)).mapComposableArrows n.unop.len).obj s.down :=
  rfl

/-- In each degree, the inverse comparison lowers the entire chain. -/
theorem nerveAsSmallIso_inv_app (n : SimplexCategoryᵒᵖ) (s : (nerve (AsSmall.{w} C)).obj n) :
    (nerveAsSmallIso.{u, v, w} C).inv.app n s =
      ULift.up (((AsSmall.down (C := C)).mapComposableArrows n.unop.len).obj s) :=
  rfl

/-- The simplicial nerve comparison is natural for the actual lifted functor. -/
@[reassoc]
theorem nerveAsSmallIso_naturality (F : C ⥤ D) :
    SSet.uliftFunctor.{w, max u v}.map (nerveMap F) ≫ (nerveAsSmallIso.{u, v, w} D).hom =
      (nerveAsSmallIso.{u, v, w} C).hom ≫ nerveMap (asSmallLift.{u, v, w} F) :=
  rfl

end Nerve

section Comma

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Lifting a comma object lifts its domain object and its structure arrow. -/
noncomputable def structuredArrowAsSmallEquiv (F : C ⥤ D) (a : D) :
    AsSmall.{w} (StructuredArrow a F) ≌
      StructuredArrow ((AsSmall.up (C := D)).obj a) (asSmallLift.{u, u, w} F) := by
  let : (AsSmall.up (C := C)).IsEquivalence := (AsSmall.equiv (C := C)).isEquivalence_functor
  let : (AsSmall.up (C := D)).IsEquivalence := (AsSmall.equiv (C := D)).isEquivalence_functor
  let β : F ⋙ AsSmall.up ≅ (AsSmall.up (C := C)) ⋙ asSmallLift.{u, u, w} F :=
    eqToIso rfl
  let h : StructuredArrow a F ⥤
      StructuredArrow ((AsSmall.up (C := D)).obj a) (asSmallLift.{u, u, w} F) :=
    StructuredArrow.map₂ (F := AsSmall.up) (G := AsSmall.up) (𝟙 _) β.hom
  letI : h.IsEquivalence := by
    dsimp only [h]
    apply StructuredArrow.isEquivalenceMap₂
  exact (AsSmall.equiv (C := StructuredArrow a F)).symm.trans
    h.asEquivalence

/-- The compared comma object has the actual lifted structure arrow. -/
theorem structuredArrowAsSmallEquiv_obj_hom (F : C ⥤ D) (a : D)
    (X : AsSmall.{w} (StructuredArrow a F)) :
    ((structuredArrowAsSmallEquiv.{u, w} F a).functor.obj X).hom =
      (AsSmall.up (C := D)).map (AsSmall.down.obj X).hom := by
  change 𝟙 _ ≫ (AsSmall.up (C := D)).map (AsSmall.down.obj X).hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- A morphism in the compared comma category has the actual lifted domain arrow. -/
theorem structuredArrowAsSmallEquiv_map_right (F : C ⥤ D) (a : D)
    {X Y : AsSmall.{w} (StructuredArrow a F)} (f : X ⟶ Y) :
    ((structuredArrowAsSmallEquiv.{u, w} F a).functor.map f).right =
      (AsSmall.up (C := C)).map f.down.right :=
  rfl

/-- The comma comparison preserves the projection as an equality of functors. -/
theorem structuredArrowAsSmallEquiv_proj (F : C ⥤ D) (a : D) :
    (structuredArrowAsSmallEquiv.{u, w} F a).functor ⋙
      StructuredArrow.proj ((AsSmall.up (C := D)).obj a) (asSmallLift.{u, u, w} F) =
    asSmallLift.{u, u, w} (StructuredArrow.proj a F) :=
  rfl

end Comma

end HigherToposTheory
