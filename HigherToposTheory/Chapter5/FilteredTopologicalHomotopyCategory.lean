module

public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Filtered topological homotopy categories

[HTT Remark 5.3.1.2, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)
(April 9, 2017). Ordinary filteredness of the path-component category can
be expressed using finite common targets and eventual paths between
parallel morphisms after enriched postcomposition. In particular the
finite-family condition includes the empty family. The two hypotheses
are the common-target clause and the dimension-zero case of the sphere
clause of Definition 5.3.1.1, in the form described by Remark 5.3.1.3.
-/

public section

open CategoryTheory

universe u v

namespace HigherToposTheory.TopologicalCategory

variable {C : TopologicalCategory.{u, v}}

private theorem classOf_surjective (x y : C) :
    Function.Surjective (classOf (x := x) (y := y)) :=
  ZerothHomotopy.mk_surjective

/-- The topological homotopy category is filtered exactly when finite
families have actual morphisms to a common target and actual parallel
morphisms become joined by a path after a common enriched postcomposition. -/
theorem isFiltered_homotopyCategory_iff :
    CategoryTheory.IsFiltered (HomotopyCategory C) ↔
      (∀ (n : ℕ) (a : Fin n → C), ∃ z : C, Nonempty (∀ i, homSpace (a i) z)) ∧
      (∀ (x y : C) (f g : homSpace x y), ∃ (z : C) (h : homSpace y z),
        Joined (composePoints f h) (composePoints g h)) := by
  constructor
  · intro hC
    let := hC
    classical
    constructor
    · intro n a
      obtain ⟨z, hz⟩ := CategoryTheory.IsFiltered.sup_objs_exists (Finset.univ.image (toHo ∘ a))
      refine ⟨z, ⟨fun i ↦ ?_⟩⟩
      have hi := Finset.mem_image_of_mem (toHo ∘ a) (Finset.mem_univ i)
      exact (classOf_surjective (a i) z (hz hi).some).choose
    · intro x y f g
      obtain ⟨z, k, hk⟩ := IsFilteredOrEmpty.cocone_maps (classOf f) (classOf g)
      obtain ⟨h, rfl⟩ := classOf_surjective y z k
      refine ⟨z, h, (classOf_eq_iff _ _).1 ?_⟩
      rw [classOf_composePoints f h, classOf_composePoints g h]
      exact hk
  · rintro ⟨hObj, hMap⟩
    refine {
      cocone_objs := ?_
      cocone_maps := ?_
      nonempty := ?_ }
    · intro x y
      obtain ⟨z, ⟨f⟩⟩ := hObj 2 (fun i ↦ if i = 0 then x else y)
      exact ⟨z, classOf (f 0), classOf (f 1), trivial⟩
    · intro x y f g
      obtain ⟨f, rfl⟩ := classOf_surjective x y f
      obtain ⟨g, rfl⟩ := classOf_surjective x y g
      obtain ⟨z, h, hh⟩ := hMap x y f g
      refine ⟨z, classOf h, ?_⟩
      rw [← classOf_composePoints f h, ← classOf_composePoints g h]
      exact (classOf_eq_iff _ _).2 hh
    · obtain ⟨z, _⟩ := hObj 0 Fin.elim0
      exact ⟨z⟩

end HigherToposTheory.TopologicalCategory
