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

example {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) :
    IsDegenerateEdge e ↔ yonedaEquiv e ∈ T.degenerate 1 :=
  isDegenerateEdge_iff_mem_degenerate e

example (n : ℕ) : stdSimplexInitialEdge.{u} n =
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)) := rfl

example (n : ℕ) : stdSimplexFinalEdge.{u} n =
    stdSimplex.map (SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1))
      (Fin.le_last _)) := rfl

/-! Remark 2.4.7.4. -/

example {X S T : SSet.{u}} {p : X ⟶ S ⊗ T} (hp : IsBifibration p) (hT : IsTerminal T) :
    IsLeftFibration p :=
  hp.isLeftFibration_of_isTerminal hT

example {X S T : SSet.{u}} {p : X ⟶ S ⊗ T} (hp : IsBifibration p) (hS : IsTerminal S) :
    IsRightFibration p :=
  hp.isRightFibration_of_isTerminal hS

example {X S T : SSet.{u}} [S.Quasicategory] {p : X ⟶ S ⊗ T} (hT : IsTerminal T) :
    IsBifibration p ↔ IsLeftFibration p :=
  isBifibration_iff_isLeftFibration hT

example {X S T : SSet.{u}} [T.Quasicategory] {p : X ⟶ S ⊗ T} (hS : IsTerminal S) :
    IsBifibration p ↔ IsRightFibration p :=
  isBifibration_iff_isRightFibration hS

-- Joyal-type lifting for one-sided fibrations over an ∞-category.
example {Y Z : SSet.{u}} [Y.Quasicategory] {q : Z ⟶ Y} (hq : IsLeftFibration q) {n : ℕ}
    {a : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ Z} {g : Δ[n + 1] ⟶ Y}
    (sq : CommSq a (horn (n + 1) (Fin.last (n + 1))).ι q g)
    (hg : IsDegenerateEdge (stdSimplexFinalEdge n ≫ g)) : sq.HasLift :=
  hasLift_lastHorn_of_isLeftFibration hq sq hg

example {Y Z : SSet.{u}} [Y.Quasicategory] {q : Z ⟶ Y} (hq : IsRightFibration q) {n : ℕ}
    {a : (Λ[n + 1, 0] : SSet.{u}) ⟶ Z} {g : Δ[n + 1] ⟶ Y}
    (sq : CommSq a (horn (n + 1) 0).ι q g)
    (hg : IsDegenerateEdge (stdSimplexInitialEdge n ≫ g)) : sq.HasLift :=
  hasLift_firstHorn_of_isRightFibration hq sq hg

/-! Lemma 2.4.7.5. -/

example {X S T : SSet.{u}} [S.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p) :
    IsCartesianFibration (p ≫ snd S T) :=
  hp.isCartesianFibration_snd

example {X S T : SSet.{u}} [S.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p)
    {x y : X _⦋0⦌} (f : Edge x y) :
    IsCartesianEdge (p ≫ snd S T) (yonedaEquiv.symm f.edge) ↔
      IsIso (homMk (f.map (p ≫ fst S T))) :=
  hp.isCartesianEdge_snd_iff_isIso f

example {X S T : SSet.{u}} [S.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge (p ≫ snd S T) e ↔
      IsIso (homMk (Edge.mk' (yonedaEquiv (e ≫ p ≫ fst S T)))) :=
  hp.isCartesianEdge_snd_iff e

-- Quasi-Cartesian edges, those over degenerate edges of `S`, are Cartesian.
example {X S T : SSet.{u}} [S.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsDegenerateEdge (e ≫ p ≫ fst S T)) :
    IsCartesianEdge (p ≫ snd S T) e :=
  hp.isCartesianEdge_of_isDegenerateEdge e he

-- The fibers of `q` are left fibered over `S`.
example {X S T : SSet.{u}} {p : X ⟶ S ⊗ T} (hp : IsBifibration p) (t : T _⦋0⦌) :
    IsLeftFibration (pullback.fst (p ≫ snd S T) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) ≫
      p ≫ fst S T) :=
  hp.isLeftFibration_fiberProj t

end

end BifibrationsImportTests
