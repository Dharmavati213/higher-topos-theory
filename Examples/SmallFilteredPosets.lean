/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import HigherToposTheory.Chapter5.SmallFilteredPosets
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.SetTheory.Cardinal.Regular

open CategoryTheory Limits Set
open Cardinal
open scoped Cardinal

namespace HigherToposTheory.SmallFilteredPosetsExample

local instance : Fact (Cardinal.aleph0.{1}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
local instance : Fact ((ℵ₁ : Cardinal.{1})).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem sharpBound_aleph0_aleph_one :
    HasSharpCardinalBound Cardinal.aleph0.{1} (ℵ₁ : Cardinal.{1}) := by
  intro a ha b hb
  exact Cardinal.lt_aleph_one_iff.mpr
    (Cardinal.power_le_aleph0 (Cardinal.lt_aleph_one_iff.mp ha) hb)

private abbrev Square := Finset Bool

private def left : Square := {false}

private def right : Square := {true}

private def endpoints : Set Square := {left, right}

private theorem top_not_mem_endpoints : (⊤ : Square) ∉ endpoints := by
  intro ht
  rw [endpoints, mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with hl | hr
  · have := (show true ∈ (⊤ : Square) by simp)
    rw [hl] at this
    simp [left] at this
  · have := (show false ∈ (⊤ : Square) by simp)
    rw [hr] at this
    simp [right] at this

private theorem hull_contains_top (B : Set Square) [IsCardinalFiltered B Cardinal.aleph0.{1}]
    (hB : endpoints ⊆ B) : (⊤ : Square) ∈ B := by
  let := isFiltered_of_isCardinalFiltered B Cardinal.aleph0.{1}
  let l : B := ⟨left, hB (by simp [endpoints])⟩
  let r : B := ⟨right, hB (by simp [endpoints])⟩
  let t := IsFiltered.max l r
  have hl : left ≤ t.1 := leOfHom (IsFiltered.leftToMax l r)
  have hr : right ≤ t.1 := leOfHom (IsFiltered.rightToMax l r)
  have htop : (⊤ : Square) ≤ t.1 := by
    intro b _
    cases b
    · exact hl (by simp [left])
    · exact hr (by simp [right])
  exact (top_unique htop : t.1 = ⊤) ▸ t.2

/-- A strict bound: every filtered enlargement of the two incomparable
endpoints in the square contains their common upper vertex. -/
example : ∃ (B : Set Square), endpoints ⊆ B ∧ (¬B ⊆ endpoints) ∧
    IsCardinalFiltered B Cardinal.aleph0.{1} ∧ HasCardinalLT B (ℵ₁ : Cardinal.{1}) := by
  have : IsCardinalFiltered Square Cardinal.aleph0.{1} :=
    (isTerminalTop (α := Square)).isCardinalFiltered _
  have h := sharpBound_aleph0_aleph_one
  obtain ⟨B, hB, hf, hs⟩ := exists_small_filtered_superset h endpoints
    (hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le)
  exact ⟨B, hB, fun hRev ↦ top_not_mem_endpoints (hRev (hull_contains_top B hB)), hf, hs⟩

/-- The equal-cardinal case adds a common upper vertex to the same subset. -/
example : ∃ (B : Set Square), endpoints ⊆ B ∧ (⊤ : Square) ∈ B ∧
    HasCardinalLT B Cardinal.aleph0.{1} := by
  have : IsCardinalFiltered Square Cardinal.aleph0.{1} :=
    (isTerminalTop (α := Square)).isCardinalFiltered _
  let h : HasSharpCardinalBound Cardinal.aleph0.{1} Cardinal.aleph0.{1} :=
    fun _ ha _ hb ↦ Cardinal.power_lt_aleph0 ha hb
  obtain ⟨B, hB, hf, hs⟩ := exists_small_filtered_superset h endpoints
    (hasCardinalLT_of_finite _ _ le_rfl)
  exact ⟨B, hB, hull_contains_top B hB, hs⟩

/-- The natural numbers admit the exhaustion at `ℵ₁` even though the countable
family of all natural numbers has no upper bound in the ambient order. -/
example :
    (¬ IsCardinalFiltered ℕ (ℵ₁ : Cardinal.{1})) ∧
      IsCardinalFiltered (SmallFilteredSubposet ℕ Cardinal.aleph0.{1} ℵ₁) ℵ₁ ∧
      Nonempty (IsColimit (smallFilteredSubposetCocone ℕ Cardinal.aleph0.{1} ℵ₁)) := by
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{1} :=
    (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
  have h := sharpBound_aleph0_aleph_one
  refine ⟨?_, isCardinalFiltered_smallFilteredSubposet h,
    ⟨isColimit_smallFilteredSubposetCocone ℕ Cardinal.aleph0.{1} ℵ₁ h⟩⟩
  intro hNat
  have hSmall : HasCardinalLT ℕ (ℵ₁ : Cardinal.{1}) := by
    simp [HasCardinalLT]
  let upper := IsCardinalFiltered.max (id : ℕ → ℕ) hSmall
  have hle : upper + 1 ≤ upper :=
    leOfHom (IsCardinalFiltered.toMax (id : ℕ → ℕ) hSmall (upper + 1))
  exact Nat.not_succ_le_self _ hle

end HigherToposTheory.SmallFilteredPosetsExample
