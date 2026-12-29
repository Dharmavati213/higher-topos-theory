module

import HigherToposTheory.Chapter1.ClassicalCWSkeleta

open CategoryTheory Limits Set Topology HigherToposTheory

namespace ClassicalCWSkeletaExample

private def swapOnSkeleta : Cocone (classicalCWSkeletonDiagram Bool) where
  pt := TopCat.of Bool
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨fun x ↦ !x.val, continuous_of_discreteTopology⟩
      naturality := by intros; ext; rfl }

private noncomputable def swap : TopCat.of Bool ⟶ TopCat.of Bool :=
  (classicalCWSkeletonIsColimit Bool).desc swapOnSkeleta

private theorem swap_apply (b : Bool) : swap b = !b := by
  have hb : b ∈ ⋃ n : ℕ, classicalCWSkeleton Bool n := by
    change b ∈ ⋃ n : ℕ, (CWComplex.skeletonLT (Set.univ : Set Bool) n : Set Bool)
    rw [CWComplex.iUnion_skeletonLT_eq_complex]
    exact Set.mem_univ b
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
  exact ConcreteCategory.congr_hom ((classicalCWSkeletonIsColimit Bool).fac swapOnSkeleta n) ⟨b, hn⟩

example : classicalCWSkeleton Bool 0 = ∅ := CWComplex.skeletonLT_zero_eq_empty

example : swap false = true := swap_apply false

example : swap true = false := swap_apply true

end ClassicalCWSkeletaExample
