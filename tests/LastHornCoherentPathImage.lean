module

import HigherToposTheory.Chapter5.LastHornCoherentPathImage

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.LastHornCoherentPathLifts
open HigherToposTheory.LastHornPathCategory
open scoped Simplicial

namespace LastHornCoherentPathImageTests

noncomputable section

private abbrev Ordinal := cosimplicialThickening.{0}.obj ⦋4⦌
private abbrev first : Ordinal := ⟨⊥⟩
private abbrev last : Ordinal := ⟨⊤⟩
private abbrev V := Vertex.{0} 2
private abbrev P := SimplicialThickening.Path (⊥ : V) (⊤ : V)

private def start (v : V) : P where
  I := {⊥, v, ⊤}
  left := by simp
  right := by simp
  left_le _ _ := bot_le
  le_right _ _ := le_top

private def full : P where
  I := Set.univ
  left := by trivial
  right := by trivial
  left_le _ _ := bot_le
  le_right _ _ := le_top

private def chain (v : V) : (ambientHom (⊥ : V) ⊤) _⦋1⦌ :=
  ComposableArrows.mk₁ (InducedCategory.homMk
    (homOfLE (show (start v).I ⊆ full.I from Set.subset_univ _)) : start v ⟶ full)

private theorem in_actual_image_iff {x y : Ordinal}
    (s : (ambientHom x.as y.as) _⦋1⦌) :
    s ∈ (pathHom x.as y.as).obj (op ⦋1⦌) ↔
      ∃ (a b : coherentRealization.obj (Λ[4, 4] : SSet.{0})),
        (toThickening 2).obj a = x ∧ (toThickening 2).obj b = y ∧
        ∃ t : (a ⟶[SSet.{0}] b) _⦋1⦌,
          HEq (((toThickening 2).map a b).app (op ⦋1⦌) t) s := by
  constructor
  · obtain ⟨a, rfl⟩ := toThickening_obj_surjective 2 x
    obtain ⟨b, rfl⟩ := toThickening_obj_surjective 2 y
    intro hs
    rw [← range_toThickening_map] at hs
    obtain ⟨t, ht⟩ := hs
    exact ⟨a, b, rfl, rfl, t, heq_of_eq ht⟩
  · rintro ⟨a, b, rfl, rfl, t, ht⟩
    rw [← range_toThickening_map]
    exact ⟨t, eq_of_heq ht⟩

-- The chain {0,1,4} ⊂ {0,1,2,3,4} has no omitted vertex, so no single
-- coface supplies its lift. The fixed earlier vertex 1 supplies the composite.
example :
    (∀ k : V, k ∈ ((chain (ULift.up 1)).obj 1).I) ∧
    ∃ (a b : coherentRealization.obj (Λ[4, 4] : SSet.{0})),
      (toThickening 2).obj a = first ∧ (toThickening 2).obj b = last ∧
      ∃ t : (a ⟶[SSet.{0}] b) _⦋1⦌,
        HEq (((toThickening 2).map a b).app (op ⦋1⦌) t) (chain (ULift.up 1)) := by
  refine ⟨fun _ ↦ Set.mem_univ _, (in_actual_image_iff (x := first) (y := last) _).mp ?_⟩
  apply (mem_pathHom_extreme_iff 2 _).mpr
  exact Or.inl ⟨ULift.up 1, by decide, by decide, Or.inr (by simp [chain, start])⟩

-- In {0,3,4} ⊂ {0,1,2,3,4}, both earlier coordinates vary and the
-- penultimate coordinate is fixed at one. This chain has no actual preimage.
example :
    penultimate.{0} 2 ∈ ((chain (penultimate 2)).obj 0).I ∧
    ¬ ∃ (a b : coherentRealization.obj (Λ[4, 4] : SSet.{0})),
      (toThickening 2).obj a = first ∧ (toThickening 2).obj b = last ∧
      ∃ t : (a ⟶[SSet.{0}] b) _⦋1⦌,
        HEq (((toThickening 2).map a b).app (op ⦋1⦌) t) (chain (penultimate 2)) := by
  refine ⟨by simp [chain, start], ?_⟩
  intro h
  have hm := (in_actual_image_iff (x := first) (y := last) _).mpr h
  rcases (mem_pathHom_extreme_iff 2 _).mp hm with ⟨k, hk, hk', hn | hin⟩ | hpen
  · exact hn (Set.mem_univ _)
  · change k ∈ ({⊥, penultimate 2, ⊤} : Set V) at hin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin
    rcases hin with he | he | he
    · exact hk.ne' he
    · exact hk'.ne he
    · exact hk'.not_ge (he.symm ▸ le_top)
  · exact hpen (Set.mem_univ _)

end

end LastHornCoherentPathImageTests
