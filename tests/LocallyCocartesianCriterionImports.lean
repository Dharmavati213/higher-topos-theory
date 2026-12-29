module

import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
Narrow-import regressions for HTT Lemma 5.2.2.3 and Corollary 5.2.2.4. Run with
`lake env lean -DwarningAsError=true tests/LocallyCocartesianCriterionImports.lean` after
building the Book.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

universe u

namespace LocallyCocartesianCriterionImportTests

noncomputable section

example {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCocartesianEdge p e ↔
      IsLocallyCartesianEdge (SSet.opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e) :=
  isLocallyCocartesianEdge_iff_op p e

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyPCocartesianEdge p e ↔ IsLocallyCocartesianEdge p e :=
  Iff.rfl

example {X' X S' S : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback a p' p g) (e : (Δ[1] : SSet.{u}) ⟶ X')
    (he : IsCocartesianEdge p (e ≫ a)) : IsCocartesianEdge p' e :=
  isCocartesianEdge_of_isPullback pb e he

example {X S : SSet.{u}} {p : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCocartesianEdge p e) : IsLocallyCocartesianEdge p e :=
  he.isLocallyCocartesianEdge

example {X' X S' S : SSet.{u}} {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (h : IsPullback q p' p g) (e : (Δ[1] : SSet.{u}) ⟶ X') :
    IsLocallyCocartesianEdge p' e ↔ IsLocallyCocartesianEdge p (e ≫ q) :=
  isLocallyCocartesianEdge_iff_of_isPullback h e

example {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyCartesianEdge p e ↔
      IsLocallyCocartesianEdge (SSet.opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e) :=
  isLocallyCartesianEdge_iff_isLocallyCocartesianEdge_op p e

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsLocallyCartesianFibration p)
    {e : (Δ[1] : SSet.{u}) ⟶ S}
    (hcomp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X,
      (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ p = e →
      IsLocallyCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) →
      IsLocallyCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      IsLocallyCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ))
    {eBar : (Δ[1] : SSet.{u}) ⟶ X} (heBar : eBar ≫ p = e)
    (hloc : IsLocallyCocartesianEdge p eBar) :
    IsCocartesianEdge p eBar :=
  hp.isCocartesianEdge_of_isLocallyCocartesianEdge hcomp heBar hloc

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ IsLocallyCocartesianEdge p e :=
  hp.isCocartesianEdge_iff_isLocallyCocartesianEdge e

end

end LocallyCocartesianCriterionImportTests

example : List Lean.Name := [
  ``HigherToposTheory.IsLocallyCocartesianEdge,
  ``HigherToposTheory.IsLocallyPCocartesianEdge,
  ``HigherToposTheory.isCocartesianEdge_of_isPullback,
  ``HigherToposTheory.IsCocartesianEdge.isLocallyCocartesianEdge,
  ``HigherToposTheory.isLocallyCocartesianEdge_iff_op,
  ``HigherToposTheory.isLocallyCocartesianEdge_iff_of_isPullback,
  ``HigherToposTheory.isLocallyCartesianEdge_iff_isLocallyCocartesianEdge_op,
  ``HigherToposTheory.IsLocallyCartesianFibration.isCocartesianEdge_of_isLocallyCocartesianEdge,
  ``HigherToposTheory.IsCartesianFibration.isCocartesianEdge_iff_isLocallyCocartesianEdge]
