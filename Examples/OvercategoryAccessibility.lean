import HigherToposTheory.Chapter6.OvercategoryAccessibility
import Examples.LiteralAccessibility

/-!
# An overcategory of an infinite diagram
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.OvercategoryAccessibility

/-- For a diagram `p` in the nerve of a partially ordered set `A`, there is an object of
`N(A)_{/p}` over `a` if and only if `a` is a lower bound of the values of `p`. -/
theorem exists_overcategory_object_iff {A : Type u} [PartialOrder A] {K : SSet.{u}}
    (p : K ⟶ nerve A) (a : A) :
    (∃ x : (simplicialOvercategory p) _⦋0⦌,
      nerveEquiv ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x) = a) ↔
      ∀ k : K _⦋0⦌, a ≤ posetNerveEval p k := by
  sorry

/-- The family of the finite sets `{0, n + 1}`. -/
def pairs (n : ULift.{1} ℕ) : ULift.{1} (Finset ℕ) := ⟨{0, n.down + 1}⟩

/-- The infinite discrete diagram `n ↦ {0, n + 1}` in the nerve of the finite subsets of `ℕ`. -/
def pairsDiagram : nerve (Discrete (ULift.{1} ℕ)) ⟶ nerve (ULift.{1} (Finset ℕ)) :=
  nerveMap (Discrete.functor pairs)

end HigherToposTheory.Examples.OvercategoryAccessibility
