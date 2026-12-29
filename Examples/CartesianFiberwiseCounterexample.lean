module

import HigherToposTheory.Chapter3.CartesianFiberwiseCounterexample
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

open CategoryTheory SSet HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

-- The underlying map is an isomorphism on every strict fiber. It cannot be
-- realized as a map between the two naturally marked simplicial sets.
example :
    ∃ (X Y S : SSet.{0}) (p : X ⟶ S) (q : Y ⟶ S) (r : X ⟶ Y) (w : r ≫ q = p)
      (hp : IsCartesianFibration p) (hq : IsCartesianFibration q),
      (∀ s : (Δ[0] : SSet.{0}) ⟶ S, IsIso (baseChangeMap w s)) ∧
      ¬ ∃ f : natural p hp ⟶ natural q hq, f.hom = r := by
  obtain ⟨X, Y, S, p, q, r, w, hp, hq, hFiber, e, _, he, hImage⟩ :=
    CartesianFiberwiseCounterexample.exists_fiberwiseIso_not_preservesCartesian
  refine ⟨X, Y, S, p, q, r, w, hp, hq, hFiber, ?_⟩
  rintro ⟨f, hf⟩
  have heMarked := f.map_mem ((mem_natural_marked_iff hp e).2 he)
  have heCartesian := (mem_natural_marked_iff hq _).1 heMarked
  change IsCartesianEdge q (e ≫ f.hom) at heCartesian
  rw [hf] at heCartesian
  exact hImage heCartesian
