module

import HigherToposTheory.Chapter6.GeometricMorphismFunctorCategories
import all Examples.GeometricMorphismComposition

/-!
A moving vertex of `Fun_*(P, P)` (**HTT Definition 6.3.1.10**), where `P` is the ∞-topos of
presheaves on three discrete points. The composite of the geometric automorphisms induced by two
overlapping transpositions is a geometric morphism, so its pushforward is a vertex of
`Fun_*(P, P)`; on an actual presheaf it moves the value at `0`, so it differs from the identity.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

/-- The pushforward of the composite permutation is a vertex of `Fun_*(P, P)` which is not the
identity functor. -/
theorem geometricMorphismFunctors_moving :
    (functorSimplicialSetVertexEquiv P P).symm (f.comp g).pushforward ∈
        (geometricMorphismFunctors P P).obj (op ⦋0⦌) ∧
      (f.comp g).pushforward ≠ 𝟙 P := by
  refine ⟨pushforward_mem_geometricMorphismFunctors _, ?_⟩
  have hPush : value 0 ((f.comp g).pushforward.app (op ⦋0⦌) probe) = spaceAt 1 := by
    change value 0 (((pre (indexIso (Equiv.swap 1 2)).hom).app spaces).app (op ⦋0⦌)
      (((pre (indexIso (Equiv.swap 0 1)).hom).app spaces).app (op ⦋0⦌) probe)) = _
    rw [probe, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
    change spaceAt (Equiv.swap 0 1 (Equiv.swap 1 2 0)) = spaceAt 1
    congr 1
  have hZero : value 0 probe = spaceAt 0 := by
    simp [value, probe, probeDiagram]
  intro h
  rw [h] at hPush
  exact absurd (spaceAt_injective (hPush.symm.trans hZero)) (by decide)
