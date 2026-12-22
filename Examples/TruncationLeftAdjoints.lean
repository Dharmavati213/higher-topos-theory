module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.TruncationLeftAdjoints
import HigherToposTheory.Chapter5.TruncationEssentialImage

/-!
Non-vacuous example exercising HTT Corollary 5.5.6.22
(`HigherToposTheory.Chapter5.TruncationLeftAdjoints`):
For the non-trivial `(-2)`-truncation reflection `R : Δ[2] ⟶ τ≤(-2) Δ[2]`
(which collapses the 2-simplex onto its strictly smaller full subcategory
spanned by vertex 2) and the `(-1)`-category `D = Δ[0]` (which admits all
finite limits), precomposition with `R` induces a categorical equivalence
`FunLeft (τ≤(-2) Δ[2]) Δ[0] ⟶ FunLeft Δ[2] Δ[0]`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncationLeftAdjoints

private abbrev triangle : SSet.{0} := Δ[2]
private abbrev vertex (i : Fin 3) : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem truncated_eq_hFinal :
    truncatedObjectProperty (-2) triangle = hFinal triangle := by
  let : triangle.Quasicategory := quasicategory_stdSimplex 2
  funext c
  exact propext ((isTruncatedObject_neg_two_iff_isFinal _).trans
    (SimplicialMap.isHFinal_iff_isFinal _).symm)

/-- The point `Δ[0]` admits limits of all diagrams (in particular, all finite diagrams). -/
private theorem exists_isInfinityLimit_stdSimplex_zero
    {K : SSet.{0}} (p : K ⟶ (Δ[0] : SSet.{0})) :
    ∃ c : (simplicialOvercategory p) _⦋0⦌, IsInfinityLimit p c := by
  have hTerm : IsTerminal (simplicialOvercategory p) :=
    IsTerminal.ofUniqueHom
      (fun Z ↦ (simplicialOvercategoryHomEquiv p Z).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      (fun Z f ↦ by
        apply (simplicialOvercategoryHomEquiv p Z).injective
        exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let v : (simplicialOvercategory p) _⦋0⦌ :=
    SSet.yonedaEquiv (hTerm.from (Δ[0] : SSet.{0}))
  refine ⟨v, fun n f _ ↦ ⟨hTerm.from _, hTerm.hom_ext _ _⟩⟩

/-- Non-vacuous instantiation of HTT Corollary 5.5.6.22 on `C = Δ[2]`, `D = Δ[0]`,
and `n = -2` (so `D` is an `(n + 1) = (-1)`-category), also witnessing that
`τ≤(-2) Δ[2]` is strictly smaller than `Δ[2]`. -/
example :
    vertex 0 ∉ (truncatedObjects (-2) triangle).obj (op ⦋0⦌) ∧
    ∃ (R : triangle ⟶ (truncatedObjects (-2) triangle : SSet.{0}))
      (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects (-2) triangle).ι),
      let : triangle.Quasicategory := quasicategory_stdSimplex 2
      let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
      SimplicialMap.IsCategoricalEquivalence
        (truncationLeftAdjointPrecomposition (D := (Δ[0] : SSet.{0})) hR) := by
  let : triangle.Quasicategory := quasicategory_stdSimplex 2
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  have hnot0 : vertex 0 ∉ (truncatedObjects (-2) triangle).obj (op ⦋0⦌) := by
    intro h0
    have hf0 : IsFinal triangle (vertex 0) :=
      (isTruncatedObject_neg_two_iff_isFinal (vertex 0)).1
        ((mem_fullSubcategory_obj_zero _ (vertex 0)).1 h0)
    obtain ⟨e, he₁, he₀⟩ := hf0.exists_hom (vertex 2)
    have hs : e 0 = 2 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₁
    have ht : e 1 = 0 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₀
    have hle : (2 : Fin 3) ≤ 0 := by
      rw [← hs, ← ht]
      exact (stdSimplex.objEquiv e).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    exact (by decide : ¬ (2 : Fin 3) ≤ 0) hle
  have h2 : SimplicialMap.IsHFinal (vertex 2) :=
    (SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_stdSimplex_two_two
  have hrefl : IsReflectiveSubcategory (truncatedObjectProperty (-2) triangle) :=
    truncated_eq_hFinal ▸ isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨vertex 2, h2⟩
  obtain ⟨R, hR⟩ := hrefl
  refine ⟨hnot0, R, hR, ?_⟩
  exact truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory
    (n := -2) (le_refl (-2)) hR
    (fun _ _ p ↦ exists_isInfinityLimit_stdSimplex_zero p)
    ⟨(Δ[0] : SSet.{0}), 𝟙 (Δ[0] : SSet.{0}), isNCategory_stdSimplex_zero (-2 + 1),
      SimplicialMap.IsCategoricalEquivalence.id _⟩

end HigherToposTheory.Examples.TruncationLeftAdjoints
