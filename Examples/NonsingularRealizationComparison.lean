module

import HigherToposTheory.Chapter1.CGGeometricRealization
import HigherToposTheory.Chapter5.NonsingularRealizationComparison

/-! Check the comparison on the inclusion of the boundary of the triangle and on its zeroth edge. -/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

namespace HigherToposTheoryExamples.NonsingularRealizationComparison

open HigherToposTheory.NonsingularRealization

noncomputable section

universe u

private abbrev underlyingCG : SSet.{u} ⥤ TopCat.{u} :=
  cgGeometricRealization ⋙ cgForgetToTop

local instance (X : SSet.{u}) [X.Nonsingular] : PreservesColimit X.functorN' underlyingCG :=
  preservesColimit_of_natIso _ cgGeometricRealizationForgetIso.symm

private def e : (SemiSimplexCategory.toSimplexCategory ⋙ stdSimplex ⋙ underlyingCG) ≅
    (SemiSimplexCategory.toSimplexCategory ⋙ stdSimplex ⋙ toTop.{u}) :=
  Functor.isoWhiskerLeft SemiSimplexCategory.toSimplexCategory
    (Functor.isoWhiskerLeft stdSimplex cgGeometricRealizationForgetIso)

example :
    underlyingCG.{u}.map (boundary.{u} 2).ι ≫ (comparisonIso e (Δ[2] : SSet.{u})).hom =
      (comparisonIso e (∂Δ[2] : SSet.{u})).hom ≫ toTop.map (boundary 2).ι :=
  comparisonIso_hom_naturality e _ (boundary 2).ι

example :
    underlyingCG.{u}.map (boundary.ι.{u} (0 : Fin 3)) ≫
        (comparisonIso e (∂Δ[2] : SSet.{u})).hom =
      cgGeometricRealizationForgetIso.hom.app (Δ[1] : SSet.{u}) ≫
        toTop.map (boundary.ι (0 : Fin 3)) :=
  comparisonIso_hom_simplex e _ (boundary.ι (0 : Fin 3))

end

end HigherToposTheoryExamples.NonsingularRealizationComparison
