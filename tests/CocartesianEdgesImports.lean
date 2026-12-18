import HigherToposTheory.Chapter2.CocartesianEdges

/-!
Narrow-import regressions for the coCartesian edges defined before HTT Proposition 2.4.1.8, and
for Proposition 2.4.1.8. Run with
`lake env lean -DwarningAsError=true tests/CocartesianEdgesImports.lean` after building the Book.
-/

open CategoryTheory Limits MonoidalCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace CocartesianEdgesImportTests

noncomputable section

variable {X S : SSet.{u}}

/-! The definition: a `p`-coCartesian edge is a `pᵒᵖ`-Cartesian edge of `Xᵒᵖ`. -/

example (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ IsCartesianEdge (opFunctor.map p) (opEdgeMap e) :=
  Iff.rfl

example (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPCocartesianEdge p e ↔ IsCocartesianEdge p e :=
  Iff.rfl

-- The opposite edge runs from the target of `e` to its source.
example (e : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e =
      LeanFormalizations.Quasicategories.opVertexMap (stdSimplex.δ (1 : Fin 2) ≫ e) :=
  LeanFormalizations.Quasicategories.opEdgeMap_endpoint e 0

/-! The edge `{0} × Δ¹` and the initial prism of Proposition 2.1.2.6. -/

example (m : ℕ) : prismVerticalEdge.{u} m ≫ CartesianMonoidalCategory.snd _ _ = 𝟙 _ :=
  CartesianMonoidalCategory.lift_snd _ _

example (m : ℕ) :
    prismVerticalEdge.{u} m ≫ CartesianMonoidalCategory.fst _ _ =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  CartesianMonoidalCategory.lift_fst _ _

example (m : ℕ) : initialPrism.{u} m = (boundary m).unionProd initialEndpoint :=
  rfl

/-! Proposition 2.4.1.8. -/

end

end CocartesianEdgesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isCocartesianEdge_iff_shared,
  ``HigherToposTheory.isPCocartesianEdge_iff_shared,
  ``HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op,
  ``HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn,
  ``HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge,
  ``HigherToposTheory.initialPrismVerticalEdge_ι,
  ``HigherToposTheory.prismStage_start,
  ``HigherToposTheory.prismStage_end,
  ``HigherToposTheory.isPCocartesianEdge_iff_hasLift_initialPrism]
