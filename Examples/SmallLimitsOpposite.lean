import HigherToposTheory.Chapter5.SmallLimitsOpposite
import Examples.InfinityColimits

/-!
# A small diagram and its opposite

The coproduct of `False` and `True` gives a limit of the opposite diagram.
Existence of a limit for that opposite diagram also gives a colimit in
the original category.
-/

open CategoryTheory HigherToposTheory InfinityColimitsTests SSet
open scoped Simplicial

namespace SmallLimitsOppositeExamples

private noncomputable abbrev diagram := pairDiagram False True

private theorem hasColimit : ∃ c, IsInfinityColimit diagram c :=
  ⟨disjunctionCocone False True, isInfinityColimit_disjunctionCocone False True⟩

example : ∃ c, IsInfinityLimit (opFunctor.map diagram) c := by
  have h := (exists_isInfinityColimit_iff_exists_isInfinityLimit_op diagram (Iso.refl _)).1
    hasColimit
  have he : opFunctor.map diagram ≫ (Iso.refl (nerve Prop).op).hom = opFunctor.map diagram :=
    Category.comp_id _
  exact he ▸ h

example (h : ∃ c, IsInfinityLimit (opFunctor.map diagram) c) :
    ∃ c, IsInfinityColimit diagram c := by
  apply (exists_isInfinityColimit_iff_exists_isInfinityLimit_op diagram (Iso.refl _)).2
  have he : opFunctor.map diagram ≫ (Iso.refl (nerve Prop).op).hom = opFunctor.map diagram :=
    Category.comp_id _
  exact he.symm ▸ h

example {κ : Cardinal} (h : HasCardinalLT Two.N κ) : HasCardinalLT Two.op.N κ :=
  (hasCardinalLT_nondegenerate_op_iff Two κ).2 h

end SmallLimitsOppositeExamples
