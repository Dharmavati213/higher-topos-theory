import HigherToposTheory.Chapter5.ProductColimits
import Examples.InfinityColimits

/-!
The two coordinates of a product diagram are the pairs
`(True, False)` and `(False, True)` in the nerve of propositions.
The product of their disjunction cocones is colimiting, with the
specified cocones recovered by the actual product projections.
-/

open CategoryTheory Limits HigherToposTheory InfinityColimitsTests SSet
open scoped Simplicial

namespace ProductColimitsExamples

noncomputable section

private abbrev factors (_ : Bool) := nerve Prop

private def cocones (i : Bool) : simplicialJoin Two (Δ[0] : SSet.{0}) ⟶ factors i :=
  (simplicialUndercategoryVertexEquiv (pairDiagram (i = false) (i = true))
    (disjunctionCocone (i = false) (i = true))).val

private def productCone : simplicialJoin Two (Δ[0] : SSet.{0}) ⟶ ∏ᶜ factors :=
  Pi.lift cocones

example : IsColimitDiagram productCone ∧ ∀ i, productCone ≫ Pi.π factors i = cocones i := by
  have hπ (i : Bool) : productCone ≫ Pi.π factors i = cocones i := Pi.lift_comp_π cocones i
  refine ⟨(isColimitDiagram_pi_iff productCone).2 ?_, hπ⟩
  intro i
  rw [hπ i]
  exact (isInfinityColimit_iff_isColimitDiagram _ _).1
    (isInfinityColimit_disjunctionCocone (i = false) (i = true))

end

end ProductColimitsExamples
