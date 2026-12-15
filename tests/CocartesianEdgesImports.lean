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

example (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ LeanFormalizations.Quasicategories.IsCocartesianEdge p e :=
  isCocartesianEdge_iff_shared p e

example (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPCocartesianEdge p e ↔ LeanFormalizations.Quasicategories.IsCocartesianEdge p e :=
  isPCocartesianEdge_iff_shared p e

example (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p e ↔ IsCocartesianEdge (opFunctor.map p) (opEdgeMap e) :=
  isCartesianEdge_iff_isCocartesianEdge_op p e

-- The dual of Remark 2.4.1.4: first outer horns with initial edge `e`.
example (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {c : Δ[0 + n + 2] ⟶ S}
        (sq : CommSq d (horn (0 + n + 2) 0).ι p c),
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d = e → sq.HasLift :=
  isCocartesianEdge_iff_hasLift_firstOuterHorn p e

-- Definition 2.4.2.1 with the Book coCartesian edges: outgoing coCartesian lifts.
example (p : X ⟶ S) :
    IsCocartesianFibration p ↔
      InnerFibration p ∧
        ∀ (g : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X),
          x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ g →
          ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
            stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ e ≫ p = g ∧ IsCocartesianEdge p e :=
  isCocartesianFibration_iff_exists_isCocartesianEdge p

/-! The edge `{0} × Δ¹` and the initial prism of Proposition 2.1.2.6. -/

example (m : ℕ) : prismVerticalEdge.{u} m ≫ CartesianMonoidalCategory.snd _ _ = 𝟙 _ :=
  CartesianMonoidalCategory.lift_snd _ _

example (m : ℕ) :
    prismVerticalEdge.{u} m ≫ CartesianMonoidalCategory.fst _ _ =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  CartesianMonoidalCategory.lift_fst _ _

example (n : ℕ) :
    initialPrismVerticalEdge.{u} n ≫ (initialPrism (n + 1)).ι = prismVerticalEdge (n + 1) :=
  initialPrismVerticalEdge_ι n

example (m : ℕ) : initialPrism.{u} m = (boundary m).unionProd initialEndpoint :=
  rfl

-- The filtration `X(m + 1) ⊆ ⋯ ⊆ X(0)` of Proposition 2.1.2.6 used in the proof.
example (m : ℕ) : prismStage.{u} m (m + 1) = initialPrism m :=
  prismStage_start m

example (m : ℕ) : prismStage.{u} m 0 = ⊤ :=
  prismStage_end m

/-! Proposition 2.4.1.8. -/

example {Y : SSet.{u}} (p : Y ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ Y) :
    IsPCocartesianEdge p e ↔
      ∀ (n : ℕ) {f : (initialPrism (n + 1) : SSet.{u}) ⟶ Y} {g : Δ[n + 1] ⊗ Δ[1] ⟶ S}
        (sq : CommSq f (initialPrism (n + 1)).ι p g),
        initialPrismVerticalEdge n ≫ f = e → sq.HasLift :=
  isPCocartesianEdge_iff_hasLift_initialPrism p e

end

end CocartesianEdgesImportTests
