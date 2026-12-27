module

import HigherToposTheory.Chapter5.PresheafTensorProduct
import HigherToposTheory.Chapter5.PresheafSlices

/-!
# Presheaf tensor products on the walking arrow

* The bivariant Yoneda extension for `A = B = Δ[1]` with the cocomplete target
  `Fun^L(P(Δ[1]), P(Δ[0]))`, which is a category of colimit-preserving functors rather than a
  presheaf ∞-category.
* `P(Δ[1] × Δ[2])` is a universal recipient of separately colimit-preserving bifunctors out of
  `P(Δ[1]) × P(Δ[2])`, tested against the same non-presheaf target.
* Precomposition with the universal bifunctor `T` sends the identity of `P(Δ[1] × Δ[2])` to `T`,
  and `T` restricts along the two Yoneda maps to the Yoneda map of the product up to homotopy.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresheafTensorProduct
open scoped Simplicial

namespace HigherToposTheoryExamples.PresheafTensorProduct

noncomputable section

/-- A cocomplete target that is not given as a presheaf ∞-category. -/
private abbrev target : SSet.{1} :=
  (funL.{0, 1} (PresheafAmbient.presheaves.{0, 0} Δ[1]) (PresheafAmbient.presheaves.{0, 0} Δ[0]) :
    SSet.{1})

private instance : target.Quasicategory := quasicategory_funL _ _

private theorem target_admitsSmallColimits : PresheafAmbient.AdmitsSmallColimits.{0} target :=
  admitsSmallColimits_funL (admitsSmallColimits_presheaves.{0, 0} Δ[0])

/-- Separately colimit-preserving bifunctors `P(Δ¹) × P(Δ¹) ⟶ Fun^L(P(Δ¹), P(Δ⁰))` are equivalent,
by restriction along the two Yoneda maps, to functors `Δ¹ × Δ¹ ⟶ Fun^L(P(Δ¹), P(Δ⁰))`. -/
example : categoricalEquivalences (bifunctorRestriction.{0, 0} Δ[1] Δ[1] target) :=
  categoricalEquivalences_bifunctorRestriction.{0, 0} Δ[1] Δ[1] target_admitsSmallColimits

/-- `P(Δ¹ × Δ²)` represents separately colimit-preserving bifunctors out of `P(Δ¹) × P(Δ²)`, tested
on the non-presheaf target and on `P(Δ⁰)`. -/
example : ∃ (T : PresheafAmbient.presheaves.{0, 0} Δ[1] ⊗ PresheafAmbient.presheaves.{0, 0} Δ[2] ⟶
      PresheafAmbient.presheaves.{0, 0} (Δ[1] ⊗ Δ[2]))
    (hT : PreservesSmallColimitsSeparately.{0, 1} T),
    categoricalEquivalences (tensorPrecomp.{0, 0} hT target) ∧
      categoricalEquivalences (tensorPrecomp.{0, 0} hT (PresheafAmbient.presheaves.{0, 0} Δ[0])) := by
  obtain ⟨T, hT, _, hU⟩ := exists_universal_tensorBifunctor.{0, 0} Δ[1] Δ[2]
  exact ⟨T, hT, hU target_admitsSmallColimits, hU (admitsSmallColimits_presheaves.{0, 0} Δ[0])⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_id (X : SSet.{1}) :
    PresheafAmbient.PreservesSmallColimits.{0} (𝟙 X) := by
  intro K _ q hq
  rw [Category.comp_id]
  exact hq

/-- The universal bifunctor is recovered from the identity of `P(Δ¹ × Δ²)` by precomposition, and
its restriction along the two Yoneda maps is the Yoneda map of `Δ¹ × Δ²` up to homotopy. -/
example : ∃ (T : PresheafAmbient.presheaves.{0, 0} Δ[1] ⊗ PresheafAmbient.presheaves.{0, 0} Δ[2] ⟶
      PresheafAmbient.presheaves.{0, 0} (Δ[1] ⊗ Δ[2]))
    (hT : PreservesSmallColimitsSeparately.{0, 1} T),
    ((tensorPrecomp.{0, 0} hT (PresheafAmbient.presheaves.{0, 0} (Δ[1] ⊗ Δ[2]))).app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv _ _ (𝟙 _),
          (functionSpaceVertexEquiv_mem_funL _).2 (preservesSmallColimits_id _)⟩).val =
        functionSpaceVertexEquiv _ _ T ∧
      AreHomotopic
        ((PresheafAmbient.yoneda.{0, 0} Δ[1] ⊗ₘ PresheafAmbient.yoneda.{0, 0} Δ[2]) ≫ T)
        (tensorYoneda.{0, 0} Δ[1] Δ[2]) := by
  obtain ⟨T, hT, hTy, _⟩ := exists_universal_tensorBifunctor.{0, 0} Δ[1] Δ[2]
  refine ⟨T, hT, ?_, hTy⟩
  rw [tensorPrecomp_vertex hT _ (preservesSmallColimits_id _), Category.comp_id]

end

end HigherToposTheoryExamples.PresheafTensorProduct
