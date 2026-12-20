module

import HigherToposTheory.Chapter4.CofinalityColimitCharacterization

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

private abbrev lift := SSet.uliftFunctor.{1, 0}

example : ¬ PreservesSimplicialColimits (lift.map (stdSimplex.{0}.δ (1 : Fin 2))) := by
  let : FunctorToTypes.Small.{0} (lift.obj (Δ[0] : SSet.{0})) := fun _ ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{0} (lift.obj (Δ[1] : SSet.{0})) := fun _ ↦ small_of_injective ULift.down_injective
  intro h
  have hc := ((cofinality_tfae (lift.map (stdSimplex.{0}.δ (1 : Fin 2)))).out 3 1).1 h
  exact not_isCofinal_initialEndpoint ((isCofinal_cofinalLift_iff _).1 hc)

example : PreservesSimplicialColimits (lift.map (stdSimplex.{0}.δ (0 : Fin 2))) := by
  let : FunctorToTypes.Small.{0} (lift.obj (Δ[0] : SSet.{0})) := fun _ ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{0} (lift.obj (Δ[1] : SSet.{0})) := fun _ ↦ small_of_injective ULift.down_injective
  exact ((cofinality_tfae (lift.map (stdSimplex.{0}.δ (0 : Fin 2)))).out 1 3).1
    ((isCofinal_cofinalLift_iff _).2 isCofinal_terminalEndpoint)

end HigherToposTheory
