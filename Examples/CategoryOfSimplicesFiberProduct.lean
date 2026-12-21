module

import HigherToposTheory.Chapter6.CategoryOfSimplicesFiberProduct

/-!
An object of the fiber product of `Δ ⥤ SSet` and `Over K ⥤ SSet` need not come from a simplex
on the nose. The top subcomplex of `Δ[n]` is a simplicial set different from `Δ[n]` with an
isomorphism to it, so a simplex `σ : Δ[n] ⟶ K` also gives the object `(⦋n⦌, ⊤ ⟶ Δ[n] ⟶ K)`
whose structure isomorphism is not an identity. The inverse of the equivalence sends it back
to `σ`, and the counit identifies it with the image of `σ`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

namespace CategoryOfSimplicesFiberProductExamples

noncomputable section

variable {K : SSet.{0}} {n : ℕ} (σ : (Δ[n] : SSet.{0}) ⟶ K)

/-- The simplex `σ`, presented through the top subcomplex of `Δ[n]`. -/
private def topPresentation : CategoricalPullback SSet.stdSimplex.{0} (Over.forget K) where
  fst := ⦋n⦌
  snd := Over.mk ((⊤ : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ σ)
  iso := (Subcomplex.topIso _).symm

/-- The inverse of the equivalence recovers the simplex `σ`. -/
example : (CategoryOfSimplices.fiberProductEquivalence K).inverse.obj (topPresentation σ) =
    CategoryOfSimplices.mk σ :=
  rfl

/-- The top presentation is isomorphic to the image of `σ`. -/
example : (CategoryOfSimplices.fiberProductEquivalence K).functor.obj (CategoryOfSimplices.mk σ) ≅
    topPresentation σ :=
  (CategoryOfSimplices.fiberProductEquivalence K).counitIso.app (topPresentation σ)

end

end CategoryOfSimplicesFiberProductExamples
