module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import Mathlib.Order.Interval.Set.Infinite

/-! Witnesses for HTT Lemma 5.4.5.14 and the join lemma in its proof.

The nerve of the disjoint union of two points is not filtered, while its join with the
filtered nerve of `ℕ` is. The point admits filtered colimits indexed by shapes in its own
universe. Hence so does the undercategory of a diagram indexed by the inner horn `Λ[2, 1]`.
The horn `Λ[2, 1]` itself is not an ∞-category. In particular every `ℕ`-indexed diagram in
that undercategory has a colimit cone. -/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (isInitial_iff_boundary)
open scoped Simplicial

universe u v

namespace UndercategoryFilteredColimitsExamples

noncomputable section

private theorem isFiltered_nerve_nat : HigherToposTheory.IsFiltered (nerve ℕ) := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ ?_
  have : Finite S := (hasCardinalLT_aleph0_iff _).1 hS
  exact (Set.toFinite S).bddAbove

private theorem not_isFiltered_nerve_sum :
    ¬ HigherToposTheory.IsFiltered (nerve (Unit ⊕ Unit)) := by
  intro h
  obtain ⟨b, hb⟩ := (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).1 h
    {Sum.inl (), Sum.inr ()} ((hasCardinalLT_aleph0_iff _).2 (Set.toFinite _).to_subtype)
  have hl := hb _ (Set.mem_insert _ _)
  have hr := hb _ (Set.mem_insert_of_mem _ rfl)
  rcases b with b | b
  · exact Sum.not_inr_le_inl hr
  · exact Sum.not_inl_le_inr hl

-- The join adds filteredness that the left factor lacks.
example : ¬ HigherToposTheory.IsFiltered (nerve (Unit ⊕ Unit)) ∧
    HigherToposTheory.IsFiltered (simplicialJoin (nerve (Unit ⊕ Unit)) (nerve ℕ)) :=
  ⟨not_isFiltered_nerve_sum, isKappaFiltered_simplicialJoin _ isFiltered_nerve_nat⟩

private theorem point_hasKappaFilteredColimits {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HasKappaFilteredColimits (Δ[0] : SSet.{u}) κ := by
  refine ⟨inferInstance, hκ, fun {K} _ p ↦ ?_⟩
  let t := stdSimplex.isTerminalObj₀.{u}
  refine ⟨t.from _, t.hom_ext _ _, ?_⟩
  unfold IsColimitDiagram IsInfinityColimit
  apply isInitial_iff_boundary.2
  intro n b _
  let p₀ := simplicialJoinInl K Δ[0] ≫ t.from (simplicialRightCone K)
  let g := (simplicialUndercategoryHomEquiv p₀ (Δ[n + 1] : SSet.{u})).symm
    ⟨t.from _, t.hom_ext _ _⟩
  refine ⟨g, (simplicialUndercategoryHomEquiv p₀ (∂Δ[n + 1] : SSet.{u})).injective ?_⟩
  exact Subtype.ext (t.hom_ext _ _)

-- The diagram shape need not be an ∞-category, and the regular cardinal lies in another
-- universe. Here `Δ[0]_{p/} ≅ Δ[0]`, so this only shows that the theorem applies to a `K`
-- that is not a quasicategory.
example (p : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0]) :
    ¬ (Λ[2, 1] : SSet.{u}).Quasicategory ∧
      HasKappaFilteredColimits (simplicialUndercategory p) (Cardinal.aleph 1 : Cardinal.{v}) :=
  ⟨not_quasicategory_horn_two_one,
    (point_hasKappaFilteredColimits Cardinal.isRegular_aleph_one).simplicialUndercategory p⟩

-- An `ℕ`-indexed diagram in that undercategory has a colimit cone.
example (p : (Λ[2, 1] : SSet.{0}) ⟶ Δ[0]) (q₀ : nerve ℕ ⟶ simplicialUndercategory p) :
    ∃ c : simplicialRightCone (nerve ℕ) ⟶ simplicialUndercategory p,
      simplicialRightConeDiagram.app _ ≫ c = q₀ ∧ IsColimitDiagram c :=
  ((point_hasKappaFilteredColimits Cardinal.isRegular_aleph0).simplicialUndercategory
    p).exists_colimit isFiltered_nerve_nat q₀

end

end UndercategoryFilteredColimitsExamples
