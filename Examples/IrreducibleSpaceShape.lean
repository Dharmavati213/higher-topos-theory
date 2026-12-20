module

import HigherToposTheory.Chapter7.IrreducibleSpaceShape
import Mathlib.Topology.Order

/-! The original support unit takes the proper nonempty open of the Sierpiński
space to the whole space. Its edge is the ordinary proper inclusion. -/

open CategoryTheory TopologicalSpace HigherToposTheory HigherToposTheory.IrreducibleSpaceShape
open CartesianMonoidalCategory MonoidalCategory SSet

open scoped Simplicial

noncomputable section

private theorem true_mem_of_nonempty_open {U : Set Prop}
    (hU : IsOpen U) (hne : U.Nonempty) : True ∈ U := by
  obtain ⟨p, hp⟩ := hne
  by_cases h : p
  · exact (propext ⟨fun _ ↦ trivial, fun _ ↦ h⟩ : p = True) ▸ hp
  · have hep : p = False := propext ⟨h, False.elim⟩
    have hF : False ∈ U := hep ▸ hp
    have hnhds := hU.mem_nhds hF
    rw [nhds_false] at hnhds
    have e : U = Set.univ := by simpa using hnhds
    rw [e]
    trivial

private instance : IrreducibleSpace Prop where
  toPreirreducibleSpace := PreirreducibleSpace.of_forall_nonempty_inter
    (fun _ _ hU hV hUne hVne ↦ ⟨True, true_mem_of_nonempty_open hU hUne, true_mem_of_nonempty_open hV hVne⟩)
  toNonempty := ⟨True⟩

private def properOpen : Opens Prop := ⟨{True}, isOpen_singleton_true⟩

private theorem properOpen_ne_top : properOpen ≠ ⊤ := by
  intro h
  have hF : False ∈ (properOpen : Set Prop) := h.symm ▸ (show False ∈ ((⊤ : Opens Prop) : Set Prop) by trivial)
  have hFT : False = True := hF
  exact Eq.mpr hFT trivial

private theorem supportProperOpen :
    (supportOpens Prop ⋙ pointPreimage Prop).obj ⟨properOpen⟩ = ⟨⊤⟩ := by
  change (pointPreimage Prop).obj ((supportOpens Prop).obj ⟨properOpen⟩) = ⟨⊤⟩
  rw [supportOpens_obj_nonempty Prop properOpen ⟨True, rfl⟩, pointPreimage_obj_top]

example :
    let actual := (supportUnit Prop).app (⟨properOpen⟩ : ULift.{1} (Opens Prop))
    actual ≫ eqToHom supportProperOpen =
        homOfLE (show (⟨properOpen⟩ : ULift.{1} (Opens Prop)) ≤ ⟨⊤⟩ from le_top) ∧
      properOpen ≠ ⊤ ∧ (projectionUnit Prop).IsUnit ∧
      (projectionUnit Prop).h = fst (OpenSheaves (Point.{0}) : SSet.{1}) (Δ[1] : SSet.{1}) ∧
      IsQuasicategoryLeftAdjoint (spacePullback Prop) (globalSectionsToSpaces Prop) ∧
      shapeFunctor Prop = 𝟙 spaces.{0} :=
  ⟨Subsingleton.elim _ _, properOpen_ne_top, projectionUnit_isUnit Prop, projectionUnit_h Prop,
    spacePullback_isLeftAdjoint Prop, shapeFunctor_eq_id Prop⟩

private def discreteSpace (T : Type) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan ⟨(SimplicialObject.const (Type 0)).obj T, kanComplex_const T⟩

/-- Inverse image distinguishes the two-sheet and one-sheet sheaves. Evaluation
of the actual composite recovers the respective spaces. -/
example :
    (spacePullback Prop).app (Opposite.op ⦋0⦌) (discreteSpace Bool) ≠
      (spacePullback Prop).app (Opposite.op ⦋0⦌) (discreteSpace PUnit) := by
  intro h
  have hh := congrArg (fun t ↦ (globalSectionsToSpaces Prop).app (Opposite.op ⦋0⦌) t) h
  have hs := shapeFunctor_eq_id Prop
  rw [shapeFunctor] at hs
  change ((spacePullback Prop ≫ globalSectionsToSpaces Prop).app (Opposite.op ⦋0⦌)) (discreteSpace Bool) =
    ((spacePullback Prop ≫ globalSectionsToSpaces Prop).app (Opposite.op ⦋0⦌)) (discreteSpace PUnit) at hh
  rw [hs] at hh
  change discreteSpace Bool = discreteSpace PUnit at hh
  have hTypes := congrArg
    (fun z : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv z).obj.obj (Opposite.op ⦋0⦌)) hh
  have he : Bool = PUnit := by simpa only [discreteSpace, spaces.vertexEquiv_ofKan, Functor.const_obj_obj] using hTypes
  let : Subsingleton Bool := he.symm ▸ inferInstanceAs (Subsingleton PUnit)
  exact Bool.false_ne_true (Subsingleton.elim _ _)
