module

public import HigherToposTheory.Chapter4.IntervalIdempotentObstruction

public section

open unitInterval CategoryTheory SSet Opposite Simplicial
open HigherToposTheory.IntervalIdempotentObstruction

namespace HigherToposTheory.Examples

noncomputable section

private def eighth : I := ⟨1 / 8, by constructor <;> norm_num⟩
private def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private def threeQuarters : I := ⟨3 / 4, by constructor <;> norm_num⟩

-- The half-interval copy retains the nonidentity behavior on its lower half.
example : shrink stretch eighth = quarter := by
  apply Subtype.ext
  rw [shrink_apply_of_le _ _ (by change (1 : ℝ) / 8 ≤ 1 / 2; norm_num)]
  rw [stretch_apply_of_le _ (by change 2 * ((1 : ℝ) / 8) ≤ 1 / 4; norm_num)]
  change 2 * (2 * ((1 : ℝ) / 8)) / 2 = 1 / 4
  norm_num

-- The same homeomorphism moves an upper-half point that all images of λ fix.
private theorem stretch_ne_shrink_at_threeQuarters :
    (stretch threeQuarters : I) ≠ shrink stretch threeQuarters := by
  rw [shrink_apply_of_ge _ _ (by change (1 : ℝ) / 2 ≤ 3 / 4; norm_num)]
  intro he
  have hs := congrArg Subtype.val he
  change ((stretch threeQuarters : I) : ℝ) = 3 / 4 at hs
  rw [stretch_apply_of_gt _ (by change (1 : ℝ) / 4 < 3 / 4; norm_num)] at hs
  norm_num [threeQuarters] at hs

-- On the represented group, the natural transformation's component is the
-- specific nonidentity map from the source construction.
example :
    (stretchNaturalTransformation.app (SingleObj.star _)) ≠
      (𝟙 (SingleObj.star GroupOfIntervalHomeomorphisms)) := by
  intro he
  have hs := congrArg (fun f : GroupOfIntervalHomeomorphisms ↦ ((f eighth : I) : ℝ)) he
  simp only [stretchNaturalTransformation_app, SingleObj.id_as_one, one_apply] at hs
  change ((stretch eighth : I) : ℝ) = (1 : ℝ) / 8 at hs
  rw [stretch_apply_of_le _ (by change (1 : ℝ) / 8 ≤ 1 / 4; norm_num)] at hs
  norm_num [eighth] at hs

-- The induced simplicial map changes the 1-simplex of the group nerve
-- corresponding to the nonidentity stretch.
example :
    shrinkMap.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show SingleObj.star GroupOfIntervalHomeomorphisms ⟶
          SingleObj.star GroupOfIntervalHomeomorphisms from stretch)) ≠
      ComposableArrows.mk₁ (show SingleObj.star GroupOfIntervalHomeomorphisms ⟶
        SingleObj.star GroupOfIntervalHomeomorphisms from stretch) := by
  rw [nerveMap_app_mk₁]
  intro he
  have eq : shrink stretch = stretch :=
    congrArg (fun c : ComposableArrows IntervalGroupoid 1 ↦
      (c.map' 0 1 : GroupOfIntervalHomeomorphisms)) he
  exact stretch_ne_shrink_at_threeQuarters
    (congrArg (fun k : GroupOfIntervalHomeomorphisms ↦ k threeQuarters) eq.symm)

end

end HigherToposTheory.Examples
