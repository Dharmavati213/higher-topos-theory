module

import HigherToposTheory.Chapter4.SmallSubcomplexColimitPreservation
import LeanFormalizations.Quasicategories.InitialObjects

/-!
The nerve of the countable chain with a greatest element is an
`ℵ₁`-small `ℵ₀`-filtered indexing shape. Its infinitely many objects
put this colimit outside the finite-shape preservation hypothesis.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits)
open scoped Cardinal Simplicial

namespace SmallSubcomplexColimitPreservationExamples

noncomputable section

private abbrev Point : SSet.{1} := Δ[0]
private abbrev Target : SSet.{1} := ⊤_ SSet
private abbrev I := ULift.{1} (WithTop ℕ)
private abbrev τ := Cardinal.aleph0.{2}
private abbrev κ := Cardinal.aleph.{2} 1

private def restriction : Point ⟶ Target := terminal.from Point

private def terminalUndercategory {K C : SSet.{1}} (p : K ⟶ C) (h : IsTerminal C) :
    IsTerminal (simplicialUndercategory p) := by
  refine IsTerminal.ofUniqueHom (fun Y ↦ (simplicialUndercategoryHomEquiv p Y).symm
    ⟨h.from _, h.hom_ext _ _⟩) ?_
  intro Y g
  apply (simplicialUndercategoryHomEquiv p Y).injective
  apply Subtype.ext
  exact h.hom_ext _ _

private theorem terminalColimit {K C : SSet.{1}} (p : K ⟶ C) (h : IsTerminal C)
    (c : (simplicialUndercategory p) _⦋0⦌) : IsInfinityColimit p c := by
  apply LeanFormalizations.Quasicategories.isInitial_iff_boundary.2
  intro n d _
  let ht := terminalUndercategory p h
  exact ⟨ht.from _, ht.hom_ext _ _⟩

private theorem pointIsKappaClosed : IsKappaClosed Point κ := by
  refine ⟨(quasicategory_iff_of_isTerminal (𝟙 Point) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.id_mem _⟩, Cardinal.isRegular_aleph_one, ?_⟩
  intro K _ p
  let ht := terminalUndercategory p stdSimplex.isTerminalObj₀
  exact ⟨SSet.yonedaEquiv (ht.from Point), terminalColimit p stdSimplex.isTerminalObj₀ _⟩

private theorem powerBound : ∀ a < τ, ∀ b < κ, b ^ a < κ := by
  intro a ha b hb
  apply Cardinal.lt_aleph_one_iff.2
  exact (Cardinal.le_powerlt b ha).trans ((Cardinal.powerlt_aleph0_le b).trans
    (max_le (Cardinal.lt_aleph_one_iff.1 hb) le_rfl))

private theorem smallIndex : HasCardinalLT I κ := by
  rw [HasCardinalLT, Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lt_aleph_one_iff,
    Cardinal.lift_le_aleph0]
  exact Cardinal.mk_le_aleph0

private theorem filteredIndex : IsKappaFiltered (nerve I) τ :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
    (fun _ _ ↦ ⟨⊤, fun _ _ ↦ le_top⟩)

private abbrev p : nerve I ⟶ Point := stdSimplex.isTerminalObj₀.from _

private def cone : (simplicialUndercategory p) _⦋0⦌ :=
  SSet.yonedaEquiv ((terminalUndercategory p stdSimplex.isTerminalObj₀).from Point)

/-- Apply the criterion to the specified cocone of the nerve of an infinite,
countable chain. The source and target use the standard point and the
chosen terminal simplicial set, respectively. -/
example :
    ¬ HasCardinalLT (nerve I).N τ ∧
      IsInfinityColimit (p ≫ restriction)
        ((simplicialUndercategoryPostcomp p restriction).app (op ⦋0⦌) cone) := by
  let : Target.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 Target) terminalIsTerminal).2
    ⟨innerFibrations.id_mem _⟩
  let criterion :=
    preservesKappaSmallColimits_iff_smallFilteredPosetColimits
      pointIsKappaClosed Cardinal.isRegular_aleph0 powerBound restriction
  have hfinite : PreservesKappaSmallColimits restriction τ :=
    (preservesKappaSmallColimits_iff_isInfinityColimit restriction τ).2 (by
      intro K _ q c _
      exact terminalColimit (q ≫ restriction) terminalIsTerminal _)
  have hfiltered : PreservesSmallFilteredPosetColimits restriction τ κ := by
    intro J _ _ _ q c _
    exact terminalColimit (q ≫ restriction) terminalIsTerminal _
  have hpreserves := criterion.2 ⟨hfinite, hfiltered⟩
  constructor
  · rw [hasCardinalLT_nerve_iff_of_partialOrder (κ := τ) le_rfl, hasCardinalLT_aleph0_iff]
    have : Infinite I := Infinite.of_injective (fun n : ℕ ↦ ULift.up (n : WithTop ℕ))
      (ULift.up_injective.comp WithTop.coe_injective)
    exact Infinite.not_finite
  · exact (criterion.1 hpreserves).2 I smallIndex filteredIndex
      (terminalColimit p stdSimplex.isTerminalObj₀ cone)

end

end SmallSubcomplexColimitPreservationExamples
