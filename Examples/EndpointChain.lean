import HigherToposTheory.Chapter1.EndpointChain

open HigherToposTheory EndpointChain

namespace EndpointChainTests

variable {A : Type*} [PartialOrder A] {a b x y : A}

-- The two arms of a diamond cannot occur together on one support.
example (s : EndpointChain a b) (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hx : x ∈ s.chain.finset) (hy : y ∈ s.chain.finset) : False :=
  (s.chain.comparable ⟨x, hx⟩ ⟨y, hy⟩).elim hxy hyx

example (h : ¬ a ≤ b) : IsEmpty (EndpointChain a b) :=
  ⟨fun s => h s.le⟩

example (s : EndpointChain a a) : s = single a := s.eq_single

-- No finiteness condition on the ambient order or interval.
example (n : ℕ) (h : 0 < n) :
    (n : WithTop ℕ) ∉ (edge (show (0 : ℕ) ≤ (⊤ : WithTop ℕ) from le_top)).chain.finset := by
  rw [mem_edge]
  simp [h.ne']

-- A monotone relabelling may collapse both endpoints.
example (h : a ≤ b) (f : A →o A) (hf : f a = f b) :
    ∀ z ∈ ((edge h).map f).chain.finset, z = f a := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (mem_map _ _ _).mp hz
  rcases (mem_edge _ _).mp hw with rfl | rfl
  · rfl
  · exact hf.symm

end EndpointChainTests
