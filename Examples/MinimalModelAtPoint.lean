import HigherToposTheory.Chapter2.MinimalModels

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MinimalModelsImportTests
noncomputable section

-- Part (4) on `Δ⁰`: the minimal model of an ∞-category is included by a map passing the shared
-- categorical-equivalence test.
example {X : SSet.{u}} (p : X ⟶ Δ[0]) [InnerFibration p] :
    categoricalEquivalences (pullback.map ((minimalModel p).ι ≫ p) (𝟙 Δ[0]) p (𝟙 Δ[0])
      (minimalModel p).ι (𝟙 Δ[0]) (𝟙 Δ[0]) (by simp) (by simp)) :=
  categoricalEquivalences_minimalModel_pullback p (𝟙 _)

end
end MinimalModelsImportTests
