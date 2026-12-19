import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import HigherToposTheory.Chapter2.SimplicialWalkingArrow

/-! A representable on the enriched walking arrow is nonconstant, and the edge
parameter is retained by a transformation from that representable. -/

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

namespace CoherentUnstraighteningProductsWitness

private abbrev edge : SSet.{1} := Δ[1]
private abbrev W : SmallSimplicialCategory.{1} := SimplicialWalkingArrow.asSCat edge
private abbrev x : W := SimplicialWalkingArrow.source edge
private abbrev y : W := SimplicialWalkingArrow.target edge
private abbrev R : SimplicialPresheaf W := enrichedHomPresheaf (𝟙 W) x
private abbrev E : SimplicialPresheaf W := SimplicialPresheaf.const W edge
private abbrev base : coherentRealization.obj (simplicialNerveFunctor.obj W) ⟶ W :=
  coherentRealizationAdjunction.counit.app W

private def edgeEvaluation : R.ParameterizedTransformation E edge where
  app _ := CartesianMonoidalCategory.snd _ _
  naturality a b := by
    rw [SimplicialPresheaf.const_action]
    rfl

example : Nonempty (R.value x _⦋0⦌) ∧ IsEmpty (R.value y _⦋0⦌) :=
  ⟨⟨PUnit.unit⟩, ⟨fun v ↦ v.property⟩⟩

private abbrev zeroVertex : edge _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev oneVertex : edge _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

example :
    (edgeEvaluation.app x).app (op ⦋0⦌) ⟨PUnit.unit, zeroVertex⟩ ≠
      (edgeEvaluation.app x).app (op ⦋0⦌) ⟨PUnit.unit, oneVertex⟩ := by
  change zeroVertex ≠ oneVertex
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h)

example :
    coherentUnstraighteningParameterizedMap R base
        (edgeEvaluation.reparameterize (SSet.const oneVertex : (Δ[0] : SSet.{1}) ⟶ edge)) =
      (R.unstraightening base).left ◁ SSet.const oneVertex ≫
        coherentUnstraighteningParameterizedMap R base edgeEvaluation :=
  coherentUnstraighteningParameterizedMap_reparameterize R base _ edgeEvaluation

end CoherentUnstraighteningProductsWitness
