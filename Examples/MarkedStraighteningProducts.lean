module

import HigherToposTheory.Chapter3.MarkedStraighteningCartesianEquivalence
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Examples: marked straightening and products (HTT 3.2.1.12–3.2.1.16)

The examples straighten over the interval `Δ[1]`, whose simplicial category `C[Δ¹]` has two
objects, so the straightened diagrams genuinely vary with the object.
-/

open CategoryTheory Limits SSet MonoidalCategory
open HigherToposTheory HigherToposTheory.MarkedSSet HigherToposTheory.MarkedSimplicialPresheafDiagram
open scoped Simplicial

namespace HigherToposTheory.Examples

/-- The realized interval `C[Δ¹]`. -/
private noncomputable abbrev Interval : SmallSimplicialCategory.{0} :=
  coherentRealization.obj (Δ[1] : SSet.{0})

-- Notation 3.2.1.12: the exterior product is computed objectwise on `C[Δ¹] × C[Δ¹]`.
example (x : SimplicialCategoryProduct.obj Interval Interval) :
    (exteriorProduct ((coherentMarkedStraighteningFunctor (𝟙 Interval)).obj intervalFlatOver)
        ((coherentMarkedStraighteningFunctor (𝟙 Interval)).obj intervalSharpOver)).value x =
      ((coherentMarkedStraighteningFunctor (𝟙 Interval)).obj intervalFlatOver).value x.1 ⊗
        ((coherentMarkedStraighteningFunctor (𝟙 Interval)).obj intervalSharpOver).value x.2 :=
  exteriorProduct_value _ _ x

-- Proposition 3.2.1.13 for the unmarked interval against the marked interval: the comparison
-- `St⁺(Δ¹♭ × Δ¹♯) ⟶ St⁺(Δ¹♭) ⊠ St⁺(Δ¹♯)` is a Cartesian equivalence at every object of
-- `C[Δ¹] × C[Δ¹]`.
example (x : SimplicialCategoryProduct.obj Interval Interval) :
    absoluteCartesianEquivalences (component
      (coherentMarkedStraighteningProductComparison (𝟙 Interval) (𝟙 Interval)
        intervalFlatOver intervalSharpOver) x) :=
  coherentMarkedStraighteningProductComparison_cartesianEquivalence _ _ _ _ x

-- Corollary 3.2.1.15 for `M = Δ¹♭` over `Δ¹` and the parameter `K = Δ¹♯`: the value of the target
-- at `x` is `St⁺(Δ¹♭)(x) × Δ¹♯`, and the natural map is an objectwise Cartesian equivalence.
example (x : Interval) :
    (markedDiagramTensor ((coherentMarkedStraighteningFunctor (𝟙 Interval)).obj intervalFlatOver)
        (sharp.obj (Δ[1] : SSet.{0}))).value x =
      ((coherentMarkedStraighteningFunctor (𝟙 Interval)).obj intervalFlatOver).value x ⊗
        sharp.obj (Δ[1] : SSet.{0}) :=
  markedDiagramTensor_value _ _ x

example (x : Interval) :
    absoluteCartesianEquivalences (component
      (markedStraighteningProductPointComparison (𝟙 Interval) intervalFlatOver
        (sharp.obj (Δ[1] : SSet.{0}))) x) :=
  markedStraighteningProductPointComparison_cartesianEquivalence _ _ _ x

-- Naturality in the parameter, along the projection `Δ¹♯ ⟶ Δ⁰♯`.
example :
    (coherentMarkedStraighteningFunctor (𝟙 Interval)).map
        (markedSSetOverProductMap (𝟙 intervalFlatOver)
          (sharp.map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})))) ≫
      markedStraighteningProductPointComparison (𝟙 Interval) intervalFlatOver
        (sharp.obj (Δ[0] : SSet.{0})) =
    markedStraighteningProductPointComparison (𝟙 Interval) intervalFlatOver
        (sharp.obj (Δ[1] : SSet.{0})) ≫
      markedDiagramTensorMap (𝟙 _) (sharp.map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))) :=
  markedStraighteningProductPointComparison_natural_right _ _ _

/-- The flat walking coherent isomorphism maps to the point by a Cartesian equivalence, although
the map is not an isomorphism. -/
private theorem coherentIso_toPoint :
    absoluteCartesianEquivalences
      (flat.map (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0})) := by
  apply absoluteCartesianEquivalences_flat_map
  rw [← SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  have h : stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0} =
      terminal.from _ ≫ (terminalIsoIsTerminal stdSimplex.isTerminalObj₀).hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  exact (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j hj)).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

-- Corollary 3.2.1.16 for the Cartesian equivalence `J♭ ⟶ Δ⁰♭` over the point, straightened along
-- the identity of `C[Δ⁰]`.
example (x : coherentRealization.obj (Δ[0] : SSet.{0})) :
    absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[0] : SSet.{0})))).map
        (overPointFunctor.map (flat.map (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}))))
      x) :=
  coherentMarkedStraightening_map_cartesianEquivalence _ _ coherentIso_toPoint x

end HigherToposTheory.Examples
