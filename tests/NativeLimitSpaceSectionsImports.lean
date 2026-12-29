module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``exists_nativeLimitSpaceSectionsIso, ``nonempty_nativeLimitSpaceSectionsIso,
    ``exists_nativeLimitSpaceSectionsIso_of_larger_universe, ``nativeSpaceLimitFunctorIso, ``nativeClassifiedSectionsLimitIso,
    ``uliftClassifiedSectionIso_postcompose, ``ClassifiedSectionComparison,
    ``classifiedSectionComparisonOfPullback, ``classifiedSectionComparisonOfCovariantMap,
    ``ClassifiedSectionMapCompatible.of_edgeLift,
    ``nativeLimitSectionComparison_naturality, ``classifiedSectionsChosenLimitIso_naturality]

open CategoryTheory

universe u

-- Test that an apex comparison proves invertibility of the native limit map
-- through the ordinary public root.
example {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    {x y : SpacesDiagramHomotopyCategory J} (f : x ⟶ y)
    [IsIso ((liftedLimitFunctor J).map f)] :
    IsIso ((nativeSpaceLimitFunctor J).map f) := by
  let : (kanHomotopyUniverseLift.{u,u+1}).ReflectsIsomorphisms :=
    kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.reflectsIsomorphisms
  have : IsIso (kanHomotopyUniverseLift.{u,u+1}.map ((nativeSpaceLimitFunctor J).map f)) := by
    change IsIso ((nativeSpaceLimitFunctor J ⋙ kanHomotopyUniverseLift.{u,u+1}).map f)
    exact (NatIso.isIso_map_iff (nativeSpaceLimitFunctorIso J) f).2 inferInstance
  exact isIso_of_reflects_iso ((nativeSpaceLimitFunctor J).map f) kanHomotopyUniverseLift.{u,u+1}
