module

import HigherToposTheory.Chapter5.FilteredColimitQuasicategoryReplacement
import HigherToposTheory.Chapter2.InitialFinalObjects
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import Mathlib.CategoryTheory.Limits.Preorder

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

noncomputable section

-- The unit supplies the missing two-simplex of the actual non-quasicategory horn.
example : ¬ (Λ[2, 1] : SSet.{0}).Quasicategory ∧
    ∃ fill : Δ[2] ⟶ filteredColimitQuasicategoryReplacement.obj Λ[2, 1],
      filteredColimitQuasicategoryReplacementUnit.app Λ[2, 1] = Λ[2, 1].ι ≫ fill :=
  ⟨not_quasicategory_horn_two_one,
    Quasicategory.hornFilling (by decide) (by decide)
      (filteredColimitQuasicategoryReplacementUnit.app Λ[2, 1])⟩

example : Mono (filteredColimitQuasicategoryReplacement.map Λ[2, 1].ι) := inferInstance

private def boundedNerve (n : ℕ) : (nerve ℕ).Subcomplex where
  obj d := {x | ∀ i : Fin (d.unop.len + 1), x.obj i ≤ n}
  map a _ hx i := hx (a.unop.toOrderHom i)

private theorem monotone_boundedNerve : Monotone boundedNerve :=
  fun _ _ h _ _ hx i ↦ (hx i).trans h

private theorem boundedNerve_lub : IsLUB (Set.range boundedNerve) ⊤ := by
  suffices hu : (⨆ n, boundedNerve n) = ⊤ by
    rw [← hu]
    exact isLUB_iSup
  apply top_unique
  intro d x _
  exact le_iSup boundedNerve (x.obj (Fin.last d.unop.len)) d
    (fun i ↦ leOfHom (x.map (homOfLE (Fin.le_last i))))

-- An actual infinite filtered colimit, whose stages have bounded vertices in `nerve ℕ`.
private abbrev stages := Preorder.colimitCoconeOfIsLUB monotone_boundedNerve.functor boundedNerve_lub

example (n : ℕ) : boundedNerve n ≠ ⊤ := by
  intro h
  have hx : (CategoryTheory.nerveEquiv.symm (n + 1)) ∈ (boundedNerve n).obj (Opposite.op ⦋0⦌) := by
    rw [h]
    trivial
  exact Nat.not_succ_le_self n (hx 0)

example : IsColimit (filteredColimitQuasicategoryReplacement.mapCocone
    (SSet.Subcomplex.toSSetFunctor.mapCocone stages.cocone)) := by
  let := preservesColimitsOfShape_filteredColimitQuasicategoryReplacement (J := ℕ)
  exact isColimitOfPreserves _ (isColimitOfPreserves _ stages.isColimit)

end
