module

import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SheafTopos

/-! The quantifiers in HTT Definition 6.5.3.2 range over actual data. In every degree `n` the
`(n - 1)`-coskeleton of Notation 6.5.3.1 has a right extension and a unit transformation in the
∞-topos of spaces and in the ∞-topos of sheaves of spaces on any small topological space, so
`IsHypercovering` asks a genuine effective-epimorphism condition there in every degree. -/

open CategoryTheory TopologicalSpace HigherToposTheory Hypercovering SimplicialCoskeleton

universe u

namespace HigherToposTheoryExamples.Hypercoverings

/-- Spaces: the unit maps `Uₙ ⟶ (coskₙ₋₁ U•)ₙ` exist in every degree. -/
example (n : ℕ) : ∃ (R : RightExtension (matchingDegree n) spaces.{u})
    (η : AdjunctionUnitTransformation (restriction (matchingDegree n) spaces.{u}) R.extension),
    @AdjunctionUnitTransformation.IsUnit _ _ _ _ η (functorSimplicialSet_quasicategory _ _) :=
  nonempty_unit (IsInfinityTopos.admitsCountableLimits isInfinityTopos_spaces) n

/-- Sheaves of spaces on a topological space: the unit maps exist in every degree. -/
example (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (n : ℕ) :
    ∃ (R : RightExtension (matchingDegree n) (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
      (η : AdjunctionUnitTransformation
        (restriction (matchingDegree n) (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) R.extension),
      @AdjunctionUnitTransformation.IsUnit _ _ _ _ η (functorSimplicialSet_quasicategory _ _) :=
  nonempty_unit (IsInfinityTopos.admitsCountableLimits (isInfinityTopos_sheavesOfSpace X)) n

/-- The degree-zero matching object is computed from the empty truncated index. -/
example : matchingDegree 0 = ⊥ := rfl

/-- In degree `n + 1` the cutoff is `n`. -/
example (n : ℕ) : matchingDegree (n + 1) = (n : WithBot ℕ) := rfl

end HigherToposTheoryExamples.Hypercoverings
