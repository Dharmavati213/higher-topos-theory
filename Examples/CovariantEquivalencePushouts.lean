module

import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CovariantEquivalencePushouts
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HomotopicMorphisms
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
Over `Δ[1]`, collapse the walking isomorphism to the initial vertex and
push this map out after adjoining a disjoint copy of `Δ[1]` to its source.
The collapse identifies two vertices, and the pushout is a covariant
equivalence over the interval.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace CovariantEquivalencePushoutExamples

noncomputable section

private abbrev point := (Δ[0] : SSet.{u})
private abbrev interval := (Δ[1] : SSet.{u})
private abbrev vertex : point.{u} ⟶ interval.{u} := stdSimplex.δ (1 : Fin 2)
private abbrev collapse : coherentIso.{u} ⟶ point.{u} := stdSimplex.isTerminalObj₀.from _

private def source : Over interval.{u} := Over.mk (collapse ≫ vertex)
private def target : Over interval.{u} := Over.mk vertex

private def enlargedSource : Over interval.{u} :=
  Over.mk (coprod.desc (collapse ≫ vertex) (𝟙 interval))

private def collapseOver : source.{u} ⟶ target.{u} := Over.homMk collapse rfl

private def attachInterval : source.{u} ⟶ enlargedSource.{u} :=
  Over.homMk coprod.inl (coprod.inl_desc _ _)

example :
    ¬ Mono collapseOver.{u}.left ∧ covariantCofibrations interval attachInterval.{u} ∧
      covariantHEquivalences interval (pushout.inr collapseOver.{u} attachInterval.{u}) := by
  have hNonmono : ¬ Mono collapseOver.{u}.left := by
    intro h
    have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app collapse.{u}).1 h (op ⦋0⦌))
    exact coherentIso_x₀_ne_x₁
      (hinj (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
  have hi : covariantCofibrations interval attachInterval.{u} := by
    apply (covariantCofibrations_iff _).2
    change Mono (coprod.inl : coherentIso.{u} ⟶ coherentIso.{u} ⨿ interval)
    have h : (coprod.inl : coherentIso.{u} ⟶ coherentIso.{u} ⨿ interval) ≫
        coprod.desc (𝟙 coherentIso) (SSet.const coherentIso.x₀) = 𝟙 coherentIso :=
      coprod.inl_desc _ _
    exact mono_of_mono_fac h
  have hj : covariantHEquivalences interval collapseOver.{u} := by
    apply covariantHEquivalences_of_rlp_monomorphisms
    let : (coherentIso.{u}).KanComplex := coherentIso_kanComplex
    change (monomorphisms SSet.{u}).rlp collapse.{u}
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).2
      coherentIso_isWeaklyContractible
  exact ⟨hNonmono, hi, covariantHEquivalences_of_isPushout_of_covariantCofibration
    (IsPushout.of_hasPushout _ _) hj hi⟩

end
end CovariantEquivalencePushoutExamples
