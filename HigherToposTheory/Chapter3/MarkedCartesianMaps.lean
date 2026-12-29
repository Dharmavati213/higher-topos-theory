module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
# Maps between naturally marked Cartesian fibrations

The natural marking identifies marked slice maps with ordinary slice maps preserving
Cartesian edges. This identifies the preservation required to regard the prescribed
inverse in HTT Proposition 3.1.3.5 as a marked map.
-/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A map of naturally marked objects over `S` is a map in the ordinary slice taking
Cartesian edges to Cartesian edges. Both directions use the same map of simplicial sets. -/
def naturalOverHomEquiv (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    (MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) ≃
      {f : Over.mk p ⟶ Over.mk q //
        ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f.left)} where
  toFun f := ⟨Over.homMk f.left.hom (congrArg Hom.hom (Over.w f)), fun _ he ↦ f.left.map_mem he⟩
  invFun f := Over.homMk { hom := f.val.left, map_mem := fun {_} he ↦ f.property _ he }
    (hom_ext (Over.w f.val))
  left_inv f := by
    apply Over.OverMorphism.ext
    apply hom_ext
    rfl
  right_inv f := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    rfl

@[simp]
theorem naturalOverHomEquiv_apply_left (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) :
    (naturalOverHomEquiv hp hq f).val.left = f.left.hom := rfl

@[simp]
theorem naturalOverHomEquiv_symm_apply_left (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : Over.mk p ⟶ Over.mk q)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f.left)) :
    ((naturalOverHomEquiv hp hq).symm ⟨f, hf⟩).left.hom = f.left := rfl

/-- An isomorphism over the base sends Cartesian edges to Cartesian edges. -/
theorem isCartesianEdge_iso_hom (i : Over.mk p ≅ Over.mk q)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCartesianEdge p e) :
    IsCartesianEdge q (e ≫ i.hom.left) := by
  have hOver : i.inv.left ≫ p = q := Over.w i.inv
  have pb : IsPullback i.inv.left q p (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨hOver.trans (Category.comp_id q).symm⟩
  have hInv : i.hom.left ≫ i.inv.left = 𝟙 X :=
    congrArg (fun f : Over.mk p ⟶ Over.mk p ↦ f.left) i.hom_inv_id
  apply isCartesianEdge_of_isPullback pb
  rw [Category.assoc, hInv, Category.comp_id]
  exact he

/-- An isomorphism of the underlying slice objects lifts to the natural markings. -/
def naturalOverIso (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (i : Over.mk p ≅ Over.mk q) :
    MarkedSSetOver.mk (natural p hp) p ≅ MarkedSSetOver.mk (natural q hq) q where
  hom := (naturalOverHomEquiv hp hq).symm ⟨i.hom, isCartesianEdge_iso_hom i⟩
  inv := (naturalOverHomEquiv hq hp).symm ⟨i.inv, isCartesianEdge_iso_hom i.symm⟩
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply hom_ext
    exact congrArg (fun f : Over.mk p ⟶ Over.mk p ↦ f.left) i.hom_inv_id
  inv_hom_id := by
    apply Over.OverMorphism.ext
    apply hom_ext
    exact congrArg (fun f : Over.mk q ⟶ Over.mk q ↦ f.left) i.inv_hom_id

@[simp]
theorem naturalOverIso_hom_left (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (i : Over.mk p ≅ Over.mk q) :
    (naturalOverIso hp hq i).hom.left.hom = i.hom.left := rfl

@[simp]
theorem naturalOverIso_inv_left (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (i : Over.mk p ≅ Over.mk q) :
    (naturalOverIso hp hq i).inv.left.hom = i.inv.left := rfl

end HigherToposTheory.MarkedSSet
