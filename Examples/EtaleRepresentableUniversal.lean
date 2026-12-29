module

import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Converse
import HigherToposTheory.Chapter6.EtaleSliceFibration

/-! The identity geometric morphism gives a representable universal arrow. -/

open SSet LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms

universe u

namespace HigherToposTheory

example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    let π := geometricMorphismId hX
    IsUniversalLTopSheafMorphism
      (lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)) := by
  intro π
  refine (universal_and_smallFibers_of_representableByEtaleMorphism ?_).1
  exact ⟨X, X, π, isEtale_geometricMorphismId hX, AreHomotopic.refl _⟩

end HigherToposTheory
