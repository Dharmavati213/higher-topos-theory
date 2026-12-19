module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
import all HigherToposTheory.Chapter2.OrdinalStraightening

/-!
The discretely enriched three-object chain over the interval has two
objects in its initial fiber. The arrow from 1 to 2 represents the mixed
Homs, while the arrow from 0 to 2 fails at the probing object 1.
-/

open CategoryTheory EnrichedCategory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped MonoidalCategory Simplicial

noncomputable section

private abbrev chain := discreteSimplicialCategory (Cat.of (Fin 3))

private def label (a : Fin 3) : ULift.{0} (Fin 2) :=
  ULift.up (if a = 2 then 1 else 0)

private def collapse : Fin 3 ⥤ ULift.{0} (Fin 2) :=
  (show Monotone label from by decide).functor

private def projection : chain ⟶ discreteSimplicialInterval.{0} :=
  discreteSimplicialMap collapse.toCatHom

private theorem endpoint (a : Fin 3) :
    discreteSimplicialIntervalEndpoint (projection.obj a) = (label a).down :=
  congrArg discreteSimplicialIntervalEndpoint (discreteSimplicialMap_obj collapse.toCatHom a)

private theorem chain_fibrant (a b : chain) : (a ⟶[SSet.{0}] b).KanComplex :=
  kanComplex_const (show Type from ((show Fin 3 from a) ⟶ (show Fin 3 from b)))

private def chainArrow {a b : Fin 3} (h : a ≤ b) :
    𝟙_ SSet.{0} ⟶ ((show chain from a) ⟶[SSet.{0}] (show chain from b)) :=
  (discreteOrdinalHomTerminal h).from _

example : IsCartesianFibration (simplicialCorrespondenceProjection projection) := by
  apply (isCartesianFibration_simplicialCorrespondenceProjection_iff projection chain_fibrant).2
  intro y hy
  change discreteSimplicialIntervalEndpoint (projection.obj (show Fin 3 from y)) = 1 at hy
  rw [endpoint] at hy
  have hy' : (show Fin 3 from y) = 2 := by
    by_contra h
    simp [label, h] at hy
  change y = (show chain from (2 : Fin 3)) at hy'
  subst y
  refine ⟨(show chain from (1 : Fin 3)), ?_, chainArrow (by decide : (1 : Fin 3) ≤ 2), ?_⟩
  · rw [endpoint]
    decide
  · intro a ha
    change discreteSimplicialIntervalEndpoint (projection.obj (show Fin 3 from a)) = 0 at ha
    rw [endpoint] at ha
    have ha' : (show Fin 3 from a) ≤ 1 := by
      by_contra! h
      have hat : (show Fin 3 from a) = 2 := Fin.eq_of_val_eq (by omega)
      simp [label, hat] at ha
    let : IsIso (simplicialCorrespondencePostcompose a (chainArrow (by decide : (1 : Fin 3) ≤ 2))) :=
      isIso_of_isTerminal (discreteOrdinalHomTerminal ha')
        (discreteOrdinalHomTerminal (ha'.trans (by decide : (1 : Fin 3) ≤ 2))) _
    exact hasSimplicialHomotopyInverse_of_isIso _

example :
    ¬ HasSimplicialHomotopyInverse
      (simplicialCorrespondencePostcompose (M := chain) (show chain from (1 : Fin 3))
        (chainArrow (by decide : (0 : Fin 3) ≤ 2))) := by
  rintro ⟨g, -, -⟩
  let point : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  let f : (1 : Fin 3) ⟶ (0 : Fin 3) := g.app (op ⦋0⦌) point
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom f)
