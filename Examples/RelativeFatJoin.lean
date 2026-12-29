import HigherToposTheory.Chapter4.RelativeFatJoin

/-! A point placed at the final vertex of the walking arrow contributes a
cylinder only over that vertex. Base change preserves this actual cylinder. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace RelativeFatJoinTests

noncomputable section

private abbrev I : SSet.{1} := Δ[1]
private abbrev point : SSet.{1} := Δ[0]
private def vertex (i : Fin 2) : point ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev leftOver : Over I := Over.mk (𝟙 I)
private abbrev rightOver : Over I := Over.mk (vertex 1)
private abbrev atVertex (i : Fin 2) := Over.pullback (vertex i)

open HigherToposTheory.RelativeFatJoin

-- The other vertex of the base cannot supply a pair for the relative cylinder.
example : IsEmpty (pairs ((atVertex 0).obj leftOver) ((atVertex 0).obj rightOver) _⦋0⦌) := by
  constructor
  intro z
  let y := (second ((atVertex 0).obj leftOver) ((atVertex 0).obj rightOver)).app (op ⦋0⦌) z
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := vertex 1) (g := vertex 0)) (op ⦋0⦌)) y
  have h' := congrArg stdSimplex.obj₀Equiv h
  change (1 : Fin 2) = 0 at h'
  exact (by decide : (1 : Fin 2) ≠ 0) h'

private def pairOverOne :
    point ⟶ pairs ((atVertex 1).obj leftOver) ((atVertex 1).obj rightOver) :=
  pullback.lift
    (pullback.lift (vertex 1) (𝟙 point) (by simp))
    (pullback.lift (𝟙 point) (𝟙 point) (by simp))
    (by simp [atVertex])

private def fiberCylinder :
    I ⟶ cylinder ((atVertex 1).obj leftOver) ((atVertex 1).obj rightOver) :=
  lift (stdSimplex.isTerminalObj₀.from I ≫ pairOverOne) (𝟙 I)

private def cylinderHeight : carrier leftOver rightOver ⟶ I :=
  RelativeFatJoin.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _)
    (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (by simp) (by simp)

-- The transported fiber edge still traverses the entire interval.
example :
    fiberCylinder ≫ middle ((atVertex 1).obj leftOver) ((atVertex 1).obj rightOver) ≫
      (baseChangeIso leftOver rightOver (vertex 1)).hom.left ≫
      pullback.fst (obj leftOver rightOver).hom (vertex 1) ≫ cylinderHeight = 𝟙 I := by
  rw [middle_baseChangeIso_assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst_assoc, Category.assoc,
    cylinderBaseChangeIso_fst_assoc, middleOver_left, cylinderHeight, middle_desc]
  let m : pairs ((atVertex 1).obj leftOver) ((atVertex 1).obj rightOver) ⟶
      pairs leftOver rightOver :=
    (pairsBaseChangeIso leftOver rightOver (vertex 1)).hom ≫
      pullback.fst (pairsOver leftOver rightOver).hom (vertex 1)
  change fiberCylinder ≫ (m ▷ I) ≫ snd (pairs leftOver rightOver) I = 𝟙 I
  rw [CartesianMonoidalCategory.whiskerRight_snd m I]
  exact CartesianMonoidalCategory.lift_snd _ _

end

end RelativeFatJoinTests
