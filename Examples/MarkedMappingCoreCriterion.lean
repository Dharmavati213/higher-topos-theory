module

import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory Limits MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.MarkedMappingCoreCriterion

private abbrev B : SSet.{0} := Δ[2]
private abbrev J : SSet.{0} := coherentIso

private def hornOverBase :
    MarkedSSetOver.mk (flat.obj (Λ[2, 1] : SSet.{0})) (horn 2 1).ι ⟶
      MarkedSSetOver.mk (flat.obj B) (𝟙 B) :=
  Over.homMk (flat.map (horn 2 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

private noncomputable abbrev projection : B ⨯ J ⟶ B := Limits.prod.fst

private theorem projectionCartesian : IsCartesianFibration projection := by
  have square : IsPullback (Limits.prod.snd : B ⨯ J ⟶ J) projection
      (stdSimplex.isTerminalObj₀.from J) (stdSimplex.isTerminalObj₀.from B) :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (prodIsProd B J) stdSimplex.isTerminalObj₀).flip
  exact isCartesianFibration_of_isPullback square (isCartesianFibration_toPoint J)

-- A nonterminal base, with a horn inclusion and a fiber containing a nonidentity equivalence.
example : HasSimplicialHomotopyInverse
    (sharpMapOverPrecomp hornOverBase
      (MarkedSSetOver.mk (natural projection projectionCartesian) projection)) :=
  (isCartesianEquivalence_iff_sharpMapOverPrecomp hornOverBase).1
      (isCartesianEquivalence_of_markedAnodyne hornOverBase
        (markedAnodyne_flat_map_horn_ι (by decide) (by decide))) projection projectionCartesian

-- The same core test for an ordinary functor, with a nonempty indexing shape.
example :
    HasSimplicialHomotopyInverse
      (equivalenceCoreMap ((ihom (Δ[1] : SSet.{0})).map (stdSimplex.isTerminalObj₀.from J))) := by
  let f := stdSimplex.isTerminalObj₀.from J
  have h : ∀ K : SSet.{0}, HasSimplicialHomotopyInverse (equivalenceCoreMap ((ihom K).map f)) :=
    ((categoricalEquivalence_functorSpaces_tfae f).out 1 3).1
      (isCategoricalEquivalence_nerve_of_unique (E := WalkingIso.{0}) .zero).1
  exact h Δ[1]

end HigherToposTheory.Examples.MarkedMappingCoreCriterion
