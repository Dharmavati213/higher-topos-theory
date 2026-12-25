module

import HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint

/-!
# Examples for free cocompletions of large ∞-categories (HTT Corollary 5.3.6.10)

Concrete instances of `HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint`:

1. The nerve of the large category `Type u` is a quasicategory in `SSet.{u + 1}` that is not
   essentially `u`-small. Its free cocompletion under `u`-small colimits, preserving no colimits
   (`𝒦 = ⊥`), exists in `SSet.{u + 1}`, the universe of `nerve (Type u)`.
2. The same holds relative to all `u`-small colimit diagrams of `nerve (Type u)`
   (`𝒦 = 𝒦'` the class of degreewise `u`-small simplicial sets).
3. HTT Corollary 5.3.6.10 for `⊥ ≤ smallSSet`: the inclusion of the large ∞-categories with
   `u`-small colimits into all large ∞-categories has a left adjoint, with no free-cocompletion
   hypothesis.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint

namespace LargeCocompletionInclusionAdjointExamples

universe u

/-- The degreewise `u`-small simplicial sets in `SSet.{u + 1}`: the small shapes of colimits. -/
abbrev smallSSet : ObjectProperty SSet.{u + 1} := fun K ↦ FunctorToTypes.Small.{u} K

/-- The nerve of `Type u` has a same-universe free cocompletion under `u`-small colimits. -/
example : ∃ (P : SSet.{u + 1}) (j : nerve (Type u) ⟶ P),
    IsFreeCocompletion smallSSet.{u}
      (colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u + 1}) (nerve (Type u))) j :=
  exists_isFreeCocompletion_colimitDiagramsIndexedBy bot_le (fun _ h ↦ h) _

/-- The free cocompletion of `nerve (Type u)` preserving its `u`-small colimits. -/
example : ∃ (P : SSet.{u + 1}) (j : nerve (Type u) ⟶ P),
    IsFreeCocompletion smallSSet.{u}
      (colimitDiagramsIndexedBy smallSSet.{u} (nerve (Type u))) j :=
  exists_isFreeCocompletion_colimitDiagramsIndexedBy le_rfl (fun _ h ↦ h) _

/-- HTT Corollary 5.3.6.10 for `⊥ ≤ smallSSet`, unconditionally. -/
example : ∃ L : catInfinityColimit (⊥ : ObjectProperty SSet.{u + 1}) ⟶
      catInfinityColimit smallSSet.{u},
    IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion bot_le) :=
  (exists_leftAdjoint_catInfinityColimitInclusion_of_small bot_le fun _ h ↦ h).imp
    fun _ h ↦ h.1

end LargeCocompletionInclusionAdjointExamples
