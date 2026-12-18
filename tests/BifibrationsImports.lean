import HigherToposTheory.Chapter2.Bifibrations

/-!
Narrow-import regressions for HTT Definition 2.4.7.2, Remark 2.4.7.4 and Lemma 2.4.7.5. Run with
`lake env lean -DwarningAsError=true tests/BifibrationsImports.lean` after building the Book.
-/

open CategoryTheory Limits HigherToposTheory SSet CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace BifibrationsImportTests

noncomputable section

open SSet.HomotopyCategory (homMk)

/-! Definition 2.4.7.2. -/

-- The first condition lifts `Λⁿ₀` when `π_T` degenerates `Δ^{0,1}`; the second lifts `Λⁿₙ` when
-- `π_S` degenerates `Δ^{n-1,n}`.
example {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) :
    IsBifibration p ↔
      InnerFibration p ∧
        (∀ (n : ℕ) {a : (Λ[n + 1, 0] : SSet.{u}) ⟶ X} {f : Δ[n + 1] ⟶ S ⊗ T}
          (sq : CommSq a (horn (n + 1) 0).ι p f),
          IsDegenerateEdge (stdSimplexInitialEdge n ≫ f ≫ snd S T) → sq.HasLift) ∧
        (∀ (n : ℕ) {a : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ X} {f : Δ[n + 1] ⟶ S ⊗ T}
          (sq : CommSq a (horn (n + 1) (Fin.last (n + 1))).ι p f),
          IsDegenerateEdge (stdSimplexFinalEdge n ≫ f ≫ fst S T) → sq.HasLift) :=
  Iff.rfl

example (n : ℕ) : stdSimplexInitialEdge.{u} n =
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)) := rfl

example (n : ℕ) : stdSimplexFinalEdge.{u} n =
    stdSimplex.map (SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1))
      (Fin.le_last _)) := rfl

/-! Remark 2.4.7.4. -/

/-! Lemma 2.4.7.5. -/

-- The fibers of `q` are left fibered over `S`.
example {X S T : SSet.{u}} {p : X ⟶ S ⊗ T} (hp : IsBifibration p) (t : T _⦋0⦌) :
    IsLeftFibration (pullback.fst (p ≫ snd S T) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) ≫
      p ≫ fst S T) :=
  hp.isLeftFibration_fiberProj t

end

end BifibrationsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isDegenerateEdge_iff_mem_degenerate,
  ``HigherToposTheory.IsBifibration.isLeftFibration_of_isTerminal,
  ``HigherToposTheory.IsBifibration.isRightFibration_of_isTerminal,
  ``HigherToposTheory.isBifibration_iff_isLeftFibration,
  ``HigherToposTheory.isBifibration_iff_isRightFibration,
  ``HigherToposTheory.hasLift_lastHorn_of_isLeftFibration,
  ``HigherToposTheory.hasLift_firstHorn_of_isRightFibration,
  ``HigherToposTheory.IsBifibration.isCartesianFibration_snd,
  ``HigherToposTheory.IsBifibration.isCartesianEdge_snd_iff_isIso,
  ``HigherToposTheory.IsBifibration.isCartesianEdge_snd_iff,
  ``HigherToposTheory.IsBifibration.isCartesianEdge_of_isDegenerateEdge]
