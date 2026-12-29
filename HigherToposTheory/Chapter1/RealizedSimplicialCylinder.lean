module

public import HigherToposTheory.Chapter1.RealizedPrism
import all HigherToposTheory.Chapter1.RealizedPrism

/-!
# The realized right simplicial cylinder

The prism chart, after braiding, identifies the ordinary simplicial
homotopy cylinder with its continuous counterpart and matches both endpoints.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open scoped unitInterval

universe u

namespace HigherToposTheory.RealizedPrism
noncomputable section

private theorem face_comp_braiding (T : SSet.{u}) (right : Bool) :
    face T right ≫ (β_ T (Δ[1] : SSet.{u})).inv =
      if right then SSet.ι₁ else SSet.ι₀ := by
  cases right
  · change _ = SSet.ι₀
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_inv_fst, face_snd, SSet.ι₀_fst]
    · rw [Category.assoc, braiding_inv_snd, face, lift_fst, SSet.ι₀_snd]
      change SSet.const _ ≫ stdSimplex.δ (n := 0) 1 = _
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  · change _ = SSet.ι₁
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_inv_fst, face_snd, SSet.ι₁_fst]
    · rw [Category.assoc, braiding_inv_snd, face, lift_fst, SSet.ι₁_snd]
      change SSet.const _ ≫ stdSimplex.δ (n := 0) 0 = _
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- The prism chart with the interval on the right in the simplicial cylinder. -/
def cylinderHomeo (T : SSet.{u}) : |T ⊗ (Δ[1] : SSet.{u})| ≃ₜ I × |T| :=
  (TopCat.homeoOfIso (toTop.mapIso (β_ T (Δ[1] : SSet.{u})))).trans (homeo T)

/-- The chart takes each of the ordinary simplicial homotopy inclusions to its time endpoint. -/
theorem cylinderHomeo_endpoint {T : SSet.{u}} (right : Bool) (x : |T|) :
    cylinderHomeo T (toTop.map (if right then SSet.ι₁ else SSet.ι₀) x) =
      (endpoint right, x) := by
  change homeo T (toTop.map (β_ T (Δ[1] : SSet.{u})).hom
    (toTop.map (if right then SSet.ι₁ else SSet.ι₀) x)) = _
  rw [← face_comp_braiding, ← toTop.map_comp_apply, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, homeo_face]

end
end HigherToposTheory.RealizedPrism
