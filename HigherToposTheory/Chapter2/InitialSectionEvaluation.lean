module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.InitialObjects

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InfinityColimits
import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# Initiality of evaluations of initial sections

The actual simplicial set of sections evaluates in the strict fiber over each
base vertex. If two sections are strongly initial, their evaluations are
initial together. This is the uniqueness step of
[HTT 2.4.4.9(2), April 9, 2017, printed p. 134](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=152).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Evaluate a section at a base vertex, with values in the strict pullback over that vertex. -/
noncomputable def strictFiberSectionEvaluation {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    sectionSpace p (𝟙 S) ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) :=
  pointSectionEvaluation p (𝟙 S) (SSet.const s) ≫
    eqToHom (congrArg (fun i : (Δ[0] : SSet.{u}) ⟶ S ↦ pullback p i)
      (Category.comp_id (SSet.const s)))

/-- The first pullback leg is the restriction of the actual section family to the given vertex. -/
@[reassoc]
theorem comp_strictFiberSectionEvaluation_fst {X S K : SSet.{u}} (p : X ⟶ S)
    (s : S _⦋0⦌) (h : K ⟶ sectionSpace p (𝟙 S)) :
    h ≫ strictFiberSectionEvaluation p s ≫ pullback.fst p (SSet.const s) =
      lift (SSet.const s) (𝟙 K) ≫ (sectionSpaceHomEquiv p (𝟙 S) K h).val := by
  rw [strictFiberSectionEvaluation, Category.assoc,
    pullback_fst_after_point_cast p (Category.comp_id (SSet.const s : Δ[0] ⟶ S)),
    pointSectionEvaluation_fst_eq_family, ← Category.assoc]
  congr 1

/-- The second pullback leg agrees with the map from the section space to the standard point. -/
@[reassoc]
theorem strictFiberSectionEvaluation_snd {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    strictFiberSectionEvaluation p s ≫ pullback.snd p (SSet.const s) =
      pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)) :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- If two sections of a Cartesian fibration are initial, their evaluations at any
base vertex are initial together in the actual strict fiber. -/
theorem isInitial_strictFiberSectionEvaluation_iff {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (s : S _⦋0⦌) {a b : (sectionSpace p (𝟙 S)) _⦋0⦌}
    (ha : IsInitial (sectionSpace p (𝟙 S)) a) (hb : IsInitial (sectionSpace p (𝟙 S)) b) :
    IsInitial _ ((strictFiberSectionEvaluation p s).app (op ⦋0⦌) a) ↔
      IsInitial _ ((strictFiberSectionEvaluation p s).app (op ⦋0⦌) b) := by
  let := hp.innerFibration
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let := SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s : Δ[0] ⟶ S))
  exact isInitial_app_iff_of_isInitial (strictFiberSectionEvaluation p s) ha hb

end HigherToposTheory
