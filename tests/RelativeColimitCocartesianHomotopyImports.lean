import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy

/-!
Narrow-import regression test for HTT Proposition 4.3.1.9
(`HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy`).

Run with
`lake env lean -DwarningAsError=true tests/RelativeColimitCocartesianHomotopyImports.lean`
after building the Book.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory SSet
open scoped MonoidalCategory Simplicial

universe u

namespace RelativeColimitCocartesianHomotopyImportTests

noncomputable section

/-- Dual of HTT Proposition 3.1.1.11 for undercategories and coCartesian edges. -/
example {A B : MarkedSSet.{u}} {f : A ⟶ B}
    (hf : MarkedSSet.markedAnodyne (MarkedSSet.oppositeFunctor.map f))
    {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (q : B.obj ⟶ X)
    (hq : ∀ e ∈ B.marked, IsCocartesianEdge p (e ≫ q)) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison f.hom q p) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_markedAnodyne_op hf p q hq

/-- CoCartesian natural transformation relative comparison. -/
example {K X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ X)
    (hcocart : ∀ x : K _⦋0⦌,
      IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ h)) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (lift (stdSimplex.isTerminalObj₀.from K ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 K)) h p) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
    p h hcocart

/-- Undercategory restriction along a `p`-coCartesian edge over a degenerate base edge. -/
example {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hf : IsCocartesianEdge p f)
    (hdeg : ∃ s : S _⦋0⦌, f ≫ p = SSet.const s) :
    trivialKanFibrations
      (simplicialUndercategoryChange (r := SSet.stdSimplex.δ (1 : Fin 2) ≫ f)
        f (SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 X) (by simp)) :=
  trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate p f hf hdeg

/-- HTT Proposition 4.3.1.9. -/
example {K X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p]
    (h : (Δ[1] : SSet.{u}) ⊗ simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (hcocart : ∀ x : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌,
      IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ h))
    (hdeg : ∃ s : S _⦋0⦌,
      lift (𝟙 (Δ[1] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ h ≫ p =
        SSet.const s) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl K (Δ[0] : SSet.{u}))
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫ h) p) ↔
    trivialKanFibrations (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl K (Δ[0] : SSet.{u}))
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫ h) p) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
    p h hcocart hdeg

end

end RelativeColimitCocartesianHomotopyImportTests

example : List Lean.Name := [
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_markedAnodyne_op,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRestrict_of_isCocartesianEdge_degenerate,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy]
