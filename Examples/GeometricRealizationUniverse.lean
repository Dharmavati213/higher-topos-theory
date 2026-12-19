import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

-- The natural isomorphism lifts from universe zero to universe one.
noncomputable example : SSet.uliftFunctor.{1,0} ⋙ SSet.toTop.{1} ≅
    SSet.toTop.{0} ⋙ TopCat.uliftFunctor.{1,0} :=
  geometricRealizationULiftIso.{0,1}

private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.δ (0 : Fin 2))

-- Naturality for a face inclusion between simplicial sets in universe zero.
example :
    (SSet.toTop.map (SSet.uliftFunctor.{1,0}.map endpoint)).hom.comp
        (geometricRealizationULiftHomeomorph.{0,1} (Δ[0] : SSet.{0})) =
      (geometricRealizationULiftHomeomorph.{0,1} (Δ[1] : SSet.{0}) : C(_, _)).comp
        (SSet.toTop.map endpoint).hom :=
  geometricRealizationULiftHomeomorph_naturality.{0,1} endpoint

example : simplicialGeometricWeakEquivalences (SSet.uliftFunctor.{1,0}.map endpoint) :=
  (simplicialGeometricWeakEquivalences_ulift_iff.{0,1} endpoint).2
    (simplicialGeometricWeakEquivalences_stdSimplex endpoint)

-- The lifted 1-simplex is weakly contractible.
example : IsWeaklyContractible (SSet.uliftFunctor.{1,0}.obj (Δ[1] : SSet.{0})) :=
  (isWeaklyContractible_ulift_iff.{0,1} _).2
    (simplicialGeometricWeakEquivalences_stdSimplex (stdSimplex.isTerminalObj₀.from _))
