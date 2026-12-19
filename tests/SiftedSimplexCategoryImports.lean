module
import HigherToposTheory.Chapter5.SiftedSimplexCategory

/-!
Narrow-import witnesses for HTT Lemma 5.5.8.4.

The module alone supplies the comparison isomorphism `N(C) × N(E) ≅ N(C × E)` as an instance,
the criterion for sifted nerves and both forms of the lemma.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace SiftedSimplexCategoryImportTests

-- The comparison is an isomorphism by instance search.
example (C E : Type u) [Category.{u} C] [Category.{u} E] : IsIso (nerveProdComparison C E) :=
  inferInstance

-- The lemma makes the nerve of the diagonal functor of `Δᵒᵖ` cofinal.
example : IsCofinal (nerveMap (Functor.diag SimplexCategoryᵒᵖ)) :=
  (isCofinal_lift_id_id_nerve_iff _).1 isSifted_nerve_simplexCategory_op.isCofinal_diag

end SiftedSimplexCategoryImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsSifted.of_iso,
  ``HigherToposTheory.isIso_nerveProdComparison,
  ``HigherToposTheory.lift_id_id_comp_nerveProdComparison,
  ``HigherToposTheory.isCofinal_lift_id_id_nerve_iff,
  ``HigherToposTheory.isSifted_nerve_iff,
  ``HigherToposTheory.isWeaklyContractible_nerve_structuredArrow_diag_simplexCategory_op,
  ``HigherToposTheory.isSifted_nerve_simplexCategory_op,
  ``HigherToposTheory.isSifted_op_nerve_simplexCategory]
