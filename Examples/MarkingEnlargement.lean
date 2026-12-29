module

import HigherToposTheory.Chapter3.MarkingEnlargement
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace MarkingEnlargementExamples

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso
private abbrev forward : I ⟶ J := yonedaEquiv.symm coherentIso.hom.edge

private theorem idEdge_eq_const {X : SSet.{0}} (x : X _⦋0⦌) :
    (Edge.id x).edge = SSet.yonedaEquiv (SSet.const (X := I) x) := by
  rw [Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

/-- Add exactly one edge to the degenerate marking. -/
private def addEdge {X : SSet.{0}} (e : I ⟶ X) :
    overPoint (flat.obj X) ⟶ overPoint (ofEdges X {e}) :=
  markingInclusionOverPoint X (flat.obj X).const_mem (fun _ h ↦ Or.inr h)

/-- Marking the forward arrow of the walking isomorphism is a trivial cofibration. -/
example : forward ∉ (flat.obj J).marked ∧
    cofibrationsOver (Δ[0] : SSet.{0}) (addEdge forward) ∧
    IsCartesianEquivalence (addEdge forward) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h : (Edge.id x).edge = coherentIso.hom.edge := by
      rw [idEdge_eq_const, hx]
      exact Equiv.apply_symm_apply _ _
    have h₀ := (Edge.id x).src_eq.symm.trans ((congrArg (J.δ 1) h).trans coherentIso.hom.src_eq)
    have h₁ := (Edge.id x).tgt_eq.symm.trans ((congrArg (J.δ 0) h).trans coherentIso.hom.tgt_eq)
    exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0))
      (h₀.symm.trans h₁))
  · apply (markingInclusionOverPoint_trivialCofibration_iff J (flat.obj J).const_mem
      (fun _ h ↦ Or.inr h)).2
    intro Q _ f hf e he
    rcases he with he | he
    · obtain rfl : e = forward := he
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      exact ⟨(coherentIso.invStructHom.map f).ofEq (by
        rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])⟩
    · exact hf _ he

/-- The same marking enlargement on the ordinary directed interval fails:
the identity functor sends the newly marked arrow to a nonisomorphism. -/
example : ¬ IsCartesianEquivalence (addEdge (𝟙 I)) := by
  intro hi
  have hc : cofibrationsOver (Δ[0] : SSet.{0}) (addEdge (𝟙 I)) :=
    (cofibrations_iff _).2 (show Mono (𝟙 I) from inferInstance)
  have h := (markingInclusionOverPoint_trivialCofibration_iff I
    (flat.obj I).const_mem (fun _ h ↦ Or.inr h)).1 ⟨hc, hi⟩
  let : I.Quasicategory := quasicategory_stdSimplex 1
  have hdeg (e : I ⟶ I) (he : e ∈ (flat.obj I).marked) :
      IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ 𝟙 I)))) := by
    obtain ⟨x, rfl⟩ := he
    rw [Category.comp_id]
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨(Edge.InvStruct.invStructId x).ofEq (idEdge_eq_const x)⟩
  have hForward := h I (𝟙 I) hdeg (𝟙 I) (Or.inl rfl)
  rw [Category.comp_id] at hForward
  let := hForward
  have hBack := le_of_hom_homotopyCategory_stdSimplex
    (inv (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (𝟙 I)))))
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hBack

end MarkingEnlargementExamples
