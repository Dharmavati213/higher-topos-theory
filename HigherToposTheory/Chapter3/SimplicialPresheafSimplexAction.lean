module

public import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence

/-!
# The action of Hom simplices on a simplicial presheaf

An `n`-simplex of the old Hom acts on the `n`-simplices of a straightening
value in [HTT Notation 3.2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=188)
(April 9, 2017, printed pp. 170–171). This operation pairs the two families
with the same parameter and applies the existing enriched action. The laws
give the same operation on edges used to generate the markings in
Definition 3.2.1.2.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPresheaf

variable {B : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf B)
  {x y z : B} {K L : SSet.{u}}

/-- A family in the old Hom from `x` to `y` acts on a family in `F(y)` with the same parameter. -/
noncomputable def actionOnFamilies (a : K ⟶ (x ⟶[SSet.{u}] y)) (v : K ⟶ F.value y) :
    K ⟶ F.value x :=
  lift a v ≫ F.action x y

/-- In the standard-simplex parameter, the operation is the actual degreewise action. -/
theorem yonedaEquiv_actionOnFamilies {n : ℕ}
    (a : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (v : (Δ[n] : SSet.{u}) ⟶ F.value y) :
    SSet.yonedaEquiv (F.actionOnFamilies a v) =
      (F.action x y).app _ ⟨SSet.yonedaEquiv a, SSet.yonedaEquiv v⟩ := rfl

/-- Restriction of parameters commutes with the action. -/
@[reassoc]
theorem actionOnFamilies_restrict (k : L ⟶ K)
    (a : K ⟶ (x ⟶[SSet.{u}] y)) (v : K ⟶ F.value y) :
    k ≫ F.actionOnFamilies a v = F.actionOnFamilies (k ≫ a) (k ≫ v) := by
  simp only [actionOnFamilies, comp_lift_assoc]

/-- The constant family at the old enriched identity acts by the identity. -/
@[simp]
theorem actionOnFamilies_id (v : K ⟶ F.value x) :
    F.actionOnFamilies (toUnit K ≫ eId SSet.{u} x) v = v := by
  have h : lift (toUnit K) v = v ≫ (λ_ (F.value x)).inv := by
    rw [← cancel_mono (λ_ (F.value x)).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, lift_leftUnitor_hom]
  rw [actionOnFamilies, ← lift_whiskerRight_assoc, h, Category.assoc, F.action_id,
    Category.comp_id]

/-- The action of the composite family agrees with the two successive actions. -/
theorem actionOnFamilies_comp (a : K ⟶ (x ⟶[SSet.{u}] y)) (b : K ⟶ (y ⟶[SSet.{u}] z))
    (v : K ⟶ F.value z) :
    F.actionOnFamilies (lift a b ≫ eComp SSet.{u} x y z) v =
      F.actionOnFamilies a (F.actionOnFamilies b v) := by
  simp only [actionOnFamilies]
  rw [← lift_whiskerRight_assoc, ← lift_lift_associator_inv_assoc, F.action_comp,
    lift_whiskerLeft_assoc]

/-- A simplicial presheaf transformation preserves the action on families. -/
@[reassoc]
theorem Transformation.actionOnFamilies_naturality {F G : SimplicialPresheaf B}
    (η : F.Transformation G) (a : K ⟶ (x ⟶[SSet.{u}] y)) (v : K ⟶ F.value y) :
    F.actionOnFamilies a v ≫ η.mapValue x = G.actionOnFamilies a (v ≫ η.mapValue y) := by
  rw [actionOnFamilies, Category.assoc, η.action_naturality, lift_whiskerLeft_assoc,
    actionOnFamilies]

end HigherToposTheory.SimplicialPresheaf
