module

import HigherToposTheory.Chapter2.RealizedRightMappingWeight

open CategoryTheory SSet Convexity HigherToposTheory
open HigherToposTheory.RealizedRightMappingWeight
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev weight := rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso

/-- The actual weight in degree zero is a point. Its two cofaces give the
endpoints of the interval, with the first coface landing at vertex one. -/
example (z z' : |weight.obj ⦋0⦌|) :
    z = z' ∧
      homeo 1 (toTop.map (weight.map (SimplexCategory.δ 0)) z) = StdSimplex.single 1 ∧
      homeo 1 (toTop.map (weight.map (SimplexCategory.δ 1)) z) = StdSimplex.single 0 := by
  have hz : homeo 0 z = StdSimplex.single 0 := Subsingleton.elim _ _
  refine ⟨(homeo 0).injective (Subsingleton.elim _ _), ?_, ?_⟩
  · rw [homeo_coface, hz, StdSimplex.map_single]
    rfl
  · rw [homeo_coface, hz, StdSimplex.map_single]
    rfl

/-- The two actual codegeneracies out of dimension two fail joint injectivity. -/
example :
    ¬ Function.Injective (fun z : |weight.obj ⦋2⦌| =>
      (toTop.map (weight.map (SimplexCategory.σ 0)) z,
        toTop.map (weight.map (SimplexCategory.σ 1)) z)) := by
  obtain ⟨x, y, hxy, h⟩ := exists_ne_same_images_to_one 0
  exact fun he => hxy (he (Prod.ext (h (SimplexCategory.σ 0)) (h (SimplexCategory.σ 1))))

end
