import HigherToposTheory.Chapter2.SliceCategoricalEquivalences
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

universe u

-- The second edge of the inner two-horn maps to the forward coherent edge.
-- The ambient map then sends the walking isomorphism to the point.
example :
    let p := (horn.{u} 2 1).ι ≫ stdSimplex.σ (0 : Fin 2) ≫ yonedaEquiv.symm coherentIso.hom.edge
    let q := stdSimplex.isTerminalObj₀.from coherentIso.{u}
    SimplicialMap.IsCategoricalEquivalence (simplicialOvercategoryPostcomp p q) ∧
      SimplicialMap.IsCategoricalEquivalence
        (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 _) q (Category.id_comp _)) := by
  intro p q
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have hq : SimplicialMap.IsCategoricalEquivalence q :=
    (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{u}) .zero).1
  exact ⟨hq.simplicialOvercategoryPostcomp p, hq.simplicialUndercategoryChange p⟩
