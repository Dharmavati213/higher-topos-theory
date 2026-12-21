module

import HigherToposTheory.Chapter3.ContravariantHomotopyPullback
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
The cospan over the walking arrow is supported at its initial vertex. Its two
legs forget independent codiscrete coordinates of sizes two and three. The
replacement collapses both coordinates into one fibrant replacement of the
initial-vertex object.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.ContravariantHomotopyPullback

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev base : SSet.{0} := Δ[1]
private abbrev initialVertex : point ⟶ base := stdSimplex.δ (1 : Fin 2)
private abbrev center : Over base := Over.mk initialVertex

private abbrev projection (D : Type) : point ⊗ nerve (Codiscrete D) ⟶ point :=
  CartesianMonoidalCategory.fst _ _

private abbrev arm (D : Type) : Over base := Over.mk (projection D ≫ initialVertex)

private abbrev leg (D : Type) : arm D ⟶ center := Over.homMk (projection D) rfl

private abbrev leftLeg := leg Bool
private abbrev rightLeg := leg (Fin 3)
private abbrev corner := pullback leftLeg rightLeg

-- The first endpoint lifts into the center, and the other endpoint has no lift there.
example : (∃ x : point ⟶ center.left, x ≫ center.hom = initialVertex) ∧
    ¬ ∃ x : point ⟶ center.left, x ≫ center.hom = stdSimplex.δ (0 : Fin 2) := by
  refine ⟨⟨𝟙 _, Category.id_comp _⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hx' : x = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hx', Category.id_comp] at hx
  have h := congrArg (fun f : point ⟶ base => (SSet.yonedaEquiv f) 0) hx
  exact (by decide : (0 : Fin 2) ≠ 1) h

private theorem projection_rlp (D : Type) [Nonempty D] :
    (monomorphisms SSet.{0}).rlp (projection D) := by
  rw [rlp_monomorphisms]
  exact trivialKanFibration_fst_nerveCodiscrete point D

private theorem leg_rightFibration (D : Type) [Nonempty D] : rightFibrations (leg D).left := by
  have h := projection_rlp D
  rw [rlp_monomorphisms] at h
  exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_of_trivialKanFibrations h)

example :
    ∃ (R : Over base) (r : center ⟶ R) (gap : corner ⟶ pullback (𝟙 R) (𝟙 R)),
      contravariantHFibrations base (Over.mkIdTerminal.from R) ∧
      contravariantHEquivalences base r ∧
      gap ≫ pullback.fst (𝟙 R) (𝟙 R) = pullback.fst leftLeg rightLeg ≫ leftLeg ≫ r ∧
      gap ≫ pullback.snd (𝟙 R) (𝟙 R) = pullback.snd leftLeg rightLeg ≫ rightLeg ≫ r ∧
      contravariantHEquivalences base gap := by
  obtain ⟨M, _, hW, hF⟩ := exists_contravariantModelCategory base
  let := M
  let R := factorizationData (trivialCofibrations (Over base)) (fibrations (Over base))
    (Over.mkIdTerminal.from center)
  let : IsFibrant R.Z := (isFibrant_iff_of_isTerminal R.p Over.mkIdTerminal).2
    ((fibration_iff _).2 R.hp)
  let : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
  have collapse (D : Type) [Nonempty D] : WeakEquivalence (leg D) :=
    (weakEquivalence_iff _).2 (hW.symm ▸
      contravariantHEquivalences_of_rlp_monomorphisms (leg D) (projection_rlp D))
  let : WeakEquivalence leftLeg := collapse Bool
  let : WeakEquivalence rightLeg := collapse (Fin 3)
  have sq := (IsPullback.of_hasPullback leftLeg rightLeg).map (Over.forget base)
  let a := leftLeg ≫ R.i
  let b := rightLeg ≫ R.i
  have result := contravariantHomotopyPullback_of_rightFibrations hW hF sq
    (leg_rightFibration Bool) (leg_rightFibration (Fin 3)) rightFibrations_initialEndpoint
    (p' := 𝟙 R.Z) (q' := 𝟙 R.Z) a b R.i (Category.comp_id _) (Category.comp_id _)
  dsimp only at result
  have ht : Over.mkIdTerminal.from R.Z = R.p := Over.mkIdTerminal.hom_ext _ _
  refine ⟨R.Z, R.i, _, hF ▸ (ht.symm ▸ R.hp), hW ▸ R.hi.2, result.1, result.2.1, ?_⟩
  exact hW ▸ result.2.2

end

end HigherToposTheory.Examples.ContravariantHomotopyPullback
