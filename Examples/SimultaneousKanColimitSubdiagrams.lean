module

import HigherToposTheory.Chapter5.SimultaneousKanColimitSubdiagrams
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! The two diagrams on the square gain a vertex in different directions. -/

open CategoryTheory Limits Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.SimultaneousKanColimitSubdiagrams

noncomputable section

private abbrev discrete := SimplicialObject.const (Type 0)
private abbrev point := discrete.obj PUnit
private abbrev Grid := Fin 2 × Fin 2

-- The source theorem uses the category associated to the partial order.
@[reducible] local instance : SmallCategory Grid := Preorder.smallCategory Grid

private def stages : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const PUnit.unit : discrete.obj PEmpty ⟶ point)

private def coordinate (b : Fin 2) (j : Grid) : Fin 2 :=
  if b = 0 then j.1 else j.2

private theorem coordinate_mono (b : Fin 2) : Monotone (coordinate b) := by
  intro i j h
  unfold coordinate
  split
  · exact h.1
  · exact h.2

private def diagrams (b : Fin 2) : Grid ⥤ SSet.{0} :=
  (coordinate_mono b).functor ⋙ stages

private def terminalCorner : IsTerminal ((1, 1) : Grid) :=
  IsTerminal.ofUniqueHom (fun j ↦ homOfLE ⟨Fin.le_last j.1, Fin.le_last j.2⟩)
    (fun _ _ ↦ Subsingleton.elim _ _)

private def lastStage (b : Fin 2) : Cocone (diagrams b) :=
  coconeOfDiagramTerminal terminalCorner (diagrams b)

private theorem discreteKan (T : Type) : SSet.KanComplex (discrete.obj T) := by
  let hT : IsTerminal point := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (hT.from _) hT).2
    (SSet.fibration_of_const _)

private theorem discreteFinite (T : Type) [Finite T] : SSet.Finite (discrete.obj T) := by
  let X : SSet.{0} := discrete.obj T
  let : X.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    apply Set.eq_univ_of_forall
    intro x
    exact SSet.σ_mem_degenerate X (0 : Fin (n + 1)) x⟩
  apply SSet.finite_of_hasDimensionLT X 1
  intro n _
  let : Finite (X _⦋n⦌) := ‹Finite T›
  infer_instance

private theorem stagesKan (j : Fin 2) : (stages.obj j).KanComplex := by
  fin_cases j
  · exact discreteKan PEmpty
  · exact discreteKan PUnit

private theorem stagesFinite (j : Fin 2) : (stages.obj j).Finite := by
  fin_cases j
  · exact discreteFinite PEmpty
  · exact discreteFinite PUnit

private abbrev κ : Cardinal.{1} := Cardinal.aleph 1
private abbrev τ : Cardinal.{1} := Cardinal.aleph (1 + 1)

local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
local instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_aleph_add_one 1⟩

private theorem stagesModels (j : Fin 2) :
    ∃ M : SSet.{0}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ stages.obj j, HasSimplicialHomotopyInverse a := by
  let := stagesFinite j
  exact ⟨stages.obj j, stagesKan j,
    hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le, 𝟙 _,
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (MorphismProperty.rlp_of_isIso _ _)⟩

private theorem exists_stage_with_vertex (b : Fin 2) (U : Set Grid)
    (h : HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison (lastStage b) U)) :
    ∃ a : U, coordinate b a.1 = 1 := by
  obtain ⟨inv, _, _⟩ := h
  let D : U ⥤ SSet.{0} := U.mono_coe.functor ⋙ diagrams b
  let E := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  have base : (lastStage b).pt _⦋0⦌ := by
    change (stages.obj (coordinate b (1, 1))) _⦋0⦌
    have hCoord : coordinate b (1, 1) = 1 := by simp [coordinate]
    rw [hCoord]
    exact PUnit.unit
  obtain ⟨a, v, -⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E (colimit.isColimit D)) (inv.app (op ⦋0⦌) base)
  refine ⟨a, ?_⟩
  change (stages.obj (coordinate b a.1)) _⦋0⦌ at v
  generalize hCoord : coordinate b a.1 = j at v ⊢
  fin_cases j
  · exact PEmpty.elim v
  · rfl

/-- Both canonical comparisons are homotopy equivalences on a common
filtered subset that starts at the bottom and must contain the top corner. -/
example :
    ∃ U : Set Grid, (0, 0) ∈ U ∧ (1, 1) ∈ U ∧ IsFiltered U ∧
      ∀ b, HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison (lastStage b) U) := by
  have hκτ : κ < τ := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hτ := Cardinal.aleph0_lt_aleph_one.trans hκτ
  let : HasTerminal Grid := terminalCorner.hasTerminal
  let : IsCardinalFiltered Grid τ := isCardinalFiltered_of_hasTerminal _ _
  obtain ⟨U, hU, _, hFiltered, hEquiv⟩ := exists_smallFilteredSubposet_simultaneousKanColimits
    Cardinal.aleph0_lt_aleph_one hκτ (hasCardinalLT_of_finite (Fin 2) τ hτ.le)
    diagrams lastStage (fun b ↦ colimitOfDiagramTerminal terminalCorner (diagrams b))
    (fun b j ↦ stagesKan (coordinate b j)) (fun b j ↦ stagesModels (coordinate b j))
    ({(0, 0)} : Set Grid) (hasCardinalLT_of_finite _ _ hτ.le)
  let := hFiltered
  obtain ⟨a, ha⟩ := exists_stage_with_vertex 0 U (hEquiv 0)
  obtain ⟨b, hb⟩ := exists_stage_with_vertex 1 U (hEquiv 1)
  let top := IsFiltered.max a b
  have hleft : a ≤ top := leOfHom (IsFiltered.leftToMax a b)
  have hright : b ≤ top := leOfHom (IsFiltered.rightToMax a b)
  change a.1.1 = 1 at ha
  change b.1.2 = 1 at hb
  have htop : top.1 = (1, 1) := Prod.ext
    (le_antisymm (Fin.le_last _) (ha ▸ hleft.1))
    (le_antisymm (Fin.le_last _) (hb ▸ hright.2))
  exact ⟨U, hU (Set.mem_singleton _), htop ▸ top.2, hFiltered, hEquiv⟩

/-- Even with an empty family and empty seed, the common subposet is nonempty. -/
example : ∃ U : Set Grid, HasCardinalLT U τ ∧ IsFiltered U ∧ Nonempty U := by
  have hκτ : κ < τ := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hτ := Cardinal.aleph0_lt_aleph_one.trans hκτ
  let : HasTerminal Grid := terminalCorner.hasTerminal
  let : IsCardinalFiltered Grid τ := isCardinalFiltered_of_hasTerminal _ _
  obtain ⟨U, _, hSize, hFiltered, _⟩ := exists_smallFilteredSubposet_simultaneousKanColimits
    Cardinal.aleph0_lt_aleph_one hκτ (hasCardinalLT_of_finite (PEmpty : Type) τ hτ.le)
    (fun b ↦ PEmpty.elim b) (fun b ↦ PEmpty.elim b) (fun b ↦ PEmpty.elim b)
    (fun b ↦ PEmpty.elim b) (fun b ↦ PEmpty.elim b)
    (∅ : Set Grid) (hasCardinalLT_of_finite _ _ hτ.le)
  exact ⟨U, hSize, hFiltered, hFiltered.nonempty⟩

end

end HigherToposTheory.Examples.SimultaneousKanColimitSubdiagrams
