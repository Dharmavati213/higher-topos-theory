module

import HigherToposTheory.Chapter1.ReedyCategory
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-! A square with one ascending coordinate and one descending coordinate. -/

namespace HigherToposTheory.Examples

open CategoryTheory

@[ext] private structure Grid where
  horizontal : Fin 2
  vertical : (Fin 2)ᵒᵈ
  deriving DecidableEq

private def Grid.coordinates (X : Grid) : Fin 2 × (Fin 2)ᵒᵈ := (X.1, X.2)

local instance : PartialOrder Grid :=
  PartialOrder.lift Grid.coordinates
    (fun _ _ h ↦ Grid.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

local instance : DecidableRel (α := Grid) (· ≤ ·) :=
  fun X Y ↦ inferInstanceAs (Decidable (X.coordinates ≤ Y.coordinates))

private def leftMaps : MorphismProperty Grid := fun X Y _ ↦ X.1 = Y.1
private def rightMaps : MorphismProperty Grid := fun X Y _ ↦ X.2 = Y.2

private def gridFactor {X Y : Grid} (f : X ⟶ Y) :
    leftMaps.MapFactorizationData rightMaps f where
  Z := ⟨X.1, Y.2⟩
  i := homOfLE ⟨le_rfl, (leOfHom f).2⟩
  p := homOfLE ⟨(leOfHom f).1, le_rfl⟩
  fac := Subsingleton.elim _ _
  hi := rfl
  hp := rfl

private theorem gridLift {A B X Y : Grid} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : leftMaps i) (hp : rightMaps p) : HasUniqueLiftingProperty i p :=
  hasUniqueLiftingProperty_iff.mpr fun {f g} _ ↦ by
    change A.1 = B.1 at hi
    change X.2 = Y.2 at hp
    have h₁ : B.1 ≤ X.1 := hi ▸ (leOfHom f).1
    have h₂ : B.2 ≤ X.2 := hp.symm ▸ (leOfHom g).2
    exact ⟨homOfLE ⟨h₁, h₂⟩, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩

private theorem gridFactorizationSystem : IsOrthogonalFactorizationSystem leftMaps rightMaps where
  hasFactorization := ⟨fun f ↦ ⟨gridFactor f⟩⟩
  left_iff i := by
    refine ⟨fun hi {_ _} _ hp ↦ gridLift hi hp, fun h ↦ ?_⟩
    let d := gridFactor i
    have sq : CommSq d.i i d.p (𝟙 _) := ⟨by rw [Category.comp_id, d.fac]⟩
    obtain ⟨lift, _, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.p d.hp) sq
    exact le_antisymm (leOfHom i).1 (leOfHom lift).1
  right_iff p := by
    refine ⟨fun hp {_ _} _ hi ↦ gridLift hi hp, fun h ↦ ?_⟩
    let d := gridFactor p
    have sq : CommSq (𝟙 _) d.i p d.p := ⟨by rw [Category.id_comp, d.fac]⟩
    obtain ⟨lift, _, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.i d.hi) sq
    exact le_antisymm (leOfHom p).2 (leOfHom lift).2

private def rank (X : Grid) : ℕ := X.1.val + (OrderDual.ofDual X.2).val

private theorem rank_lt_of_step {X Y : Grid} (h : reedyStep leftMaps rightMaps X Y) :
    rank X < rank Y := by
  obtain ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩ := reedyStep_iff.mp h
  · change X.2 = Y.2 at hf
    have hlt : X.1 < Y.1 :=
      lt_of_le_of_ne (leOfHom f).1 (fun eq ↦ hne (Grid.ext eq hf))
    have hcoord : X.1.val < Y.1.val := hlt
    unfold rank
    rw [hf]
    exact Nat.add_lt_add_right hcoord _
  · change Y.1 = X.1 at hg
    have hlt : Y.2 < X.2 :=
      lt_of_le_of_ne (leOfHom g).2 (fun eq ↦ hne (Grid.ext hg.symm eq.symm))
    have hcoord : (OrderDual.ofDual X.2).val < (OrderDual.ofDual Y.2).val := hlt
    unfold rank
    rw [hg]
    exact Nat.add_lt_add_left hcoord _

private def reedyGrid : ReedyCategory Grid where
  left := leftMaps
  right := rightMaps
  factorizationSystem := gridFactorizationSystem
  iso_eqToHom f := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := Subrelation.wf (fun h ↦ rank_lt_of_step h) (measure rank).wf

private def origin : Grid := ⟨0, OrderDual.toDual 0⟩
private def east : Grid := ⟨1, OrderDual.toDual 0⟩
private def north : Grid := ⟨0, OrderDual.toDual 1⟩

/-- The horizontal arrow contributes a forward right step, and the vertical arrow heading back
to the origin contributes a backward left step. Neither step can be reversed. -/
example : reedyStep reedyGrid.left reedyGrid.right origin east ∧
    reedyStep reedyGrid.left reedyGrid.right origin north ∧
    ¬ reedyStep reedyGrid.left reedyGrid.right east origin ∧
    ¬ reedyStep reedyGrid.left reedyGrid.right north origin := by
  have horizontal : origin ⟶ east := homOfLE (show origin ≤ east by decide)
  have vertical : north ⟶ origin := homOfLE (show north ≤ origin by decide)
  have hEast : reedyStep reedyGrid.left reedyGrid.right origin east :=
    reedyStep_iff.mpr ⟨by decide, Or.inl ⟨horizontal, rfl⟩⟩
  have hNorth : reedyStep reedyGrid.left reedyGrid.right origin north :=
    reedyStep_iff.mpr ⟨by decide, Or.inr ⟨vertical, rfl⟩⟩
  exact ⟨hEast, hNorth, reedyGrid.wellFounded_step.asymmetric origin east hEast,
    reedyGrid.wellFounded_step.asymmetric origin north hNorth⟩

end HigherToposTheory.Examples
