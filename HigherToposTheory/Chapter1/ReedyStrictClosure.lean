module

public import HigherToposTheory.Chapter1.ReedyCategory

/-!
# The strict Reedy order

[HTT Remark A.2.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853)
uses the transitive closure of the Reedy relation to select minimal objects.
The strict part is the relation of being joined by a nonempty chain of strict Reedy
steps. Adjoining equality gives the transitive closure of the original reflexive relation.
-/

public section

namespace HigherToposTheory

open CategoryTheory

universe u v

variable {J : Type u} [Category.{v} J]

/-- The strict Reedy order consists of nonempty chains of forward right and backward left steps. -/
abbrev reedyStrictClosure (left right : MorphismProperty J) : J → J → Prop :=
  Relation.TransGen (reedyStep left right)

/-- The strict Reedy closure is transitive. -/
theorem reedyStrictClosure_trans {left right : MorphismProperty J} {X Y Z : J}
    (hXY : reedyStrictClosure left right X Y) (hYZ : reedyStrictClosure left right Y Z) :
    reedyStrictClosure left right X Z :=
  hXY.trans hYZ

variable {left right : MorphismProperty J}

/-- Well-foundedness of the strict step passes to its transitive closure. -/
theorem wellFounded_reedyStrictClosure (h : WellFounded (reedyStep left right)) :
    WellFounded (reedyStrictClosure left right) :=
  h.transGen

/-- No object lies strictly below itself in the Reedy order. -/
theorem reedyStrictClosure_irrefl (h : WellFounded (reedyStep left right)) (X : J) :
    ¬ reedyStrictClosure left right X X :=
  (wellFounded_reedyStrictClosure h).irrefl.irrefl X

/-- Every nonempty set of Reedy objects has an element with no strict predecessor in the set. -/
theorem exists_reedyStrictClosure_minimal (h : WellFounded (reedyStep left right))
    {S : Set J} (hS : S.Nonempty) :
    ∃ X ∈ S, ∀ Y ∈ S, ¬ reedyStrictClosure left right Y X :=
  (wellFounded_reedyStrictClosure h).has_min S hS

namespace ReedyCategory

/-- The original relation before taking the transitive closure allows a forward
right map or a backward left map, including identities. -/
def oneStepRelation (R : ReedyCategory J) (X Y : J) : Prop :=
  (∃ f : X ⟶ Y, R.right f) ∨ ∃ g : Y ⟶ X, R.left g

/-- Identities give the reflexive part of the original Reedy relation. -/
theorem oneStepRelation_refl (R : ReedyCategory J) (X : J) : R.oneStepRelation X X := by
  refine Or.inl ⟨𝟙 X, (R.factorizationSystem.right_iff _).2 ?_⟩
  intro A B i _
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g sq
  exact ⟨g, ⟨by simpa using sq.w.symm, by simp⟩, fun d hd ↦ by simpa using hd.2⟩

/-- The only comparisons of the original relation not represented by a strict
step are those with equal endpoints. -/
theorem oneStepRelation_iff (R : ReedyCategory J) {X Y : J} :
    R.oneStepRelation X Y ↔ X = Y ∨ reedyStep R.left R.right X Y := by
  constructor
  · intro h
    by_cases he : X = Y
    · exact Or.inl he
    · exact Or.inr (reedyStep_iff.2 ⟨he, h⟩)
  · rintro (rfl | h)
    · exact R.oneStepRelation_refl X
    · exact (reedyStep_iff.1 h).2

/-- The transitive closure of the original relation is equality or a chain
of strict steps. -/
theorem transGen_oneStepRelation_iff (R : ReedyCategory J) {X Y : J} :
    Relation.TransGen R.oneStepRelation X Y ↔ X = Y ∨ reedyStrictClosure R.left R.right X Y := by
  constructor
  · intro h
    induction h with
    | single hs => exact (R.oneStepRelation_iff.1 hs).imp id Relation.TransGen.single
    | tail _ hs ih =>
      rcases R.oneStepRelation_iff.1 hs with rfl | hs
      · exact ih
      · rcases ih with rfl | ih
        · exact Or.inr (.single hs)
        · exact Or.inr (ih.tail hs)
  · rintro (rfl | h)
    · exact .single (R.oneStepRelation_refl X)
    · exact Relation.TransGen.mono (fun _ _ hr ↦ (reedyStep_iff.1 hr).2) _ _ h

/-- HTT Remark A.2.9.2. The weak order is the transitive closure of the original
one-step relation. Its strict part is the closure of the original strict step. -/
@[expose, instance_reducible] def objectOrder (R : ReedyCategory J) : PartialOrder J where
  le := Relation.TransGen R.oneStepRelation
  lt := reedyStrictClosure R.left R.right
  le_refl X := .single (R.oneStepRelation_refl X)
  le_trans _ _ _ h k := h.trans k
  le_antisymm X Y h k := by
    rcases R.transGen_oneStepRelation_iff.1 h with e | h
    · exact e
    · rcases R.transGen_oneStepRelation_iff.1 k with e | k
      · exact e.symm
      · exact (reedyStrictClosure_irrefl R.wellFounded_step X (h.trans k)).elim
  lt_iff_le_not_ge X Y := by
    constructor
    · intro h
      refine ⟨R.transGen_oneStepRelation_iff.2 (Or.inr h), ?_⟩
      intro k
      rcases R.transGen_oneStepRelation_iff.1 k with rfl | k
      · exact reedyStrictClosure_irrefl R.wellFounded_step _ h
      · exact reedyStrictClosure_irrefl R.wellFounded_step X (h.trans k)
    · rintro ⟨h, hn⟩
      rcases R.transGen_oneStepRelation_iff.1 h with rfl | h
      · exact (hn (.single (R.oneStepRelation_refl _))).elim
      · exact h

/-- The strict part of the original Reedy object order is well-founded. -/
theorem objectOrder_wellFounded (R : ReedyCategory J) :
    WellFounded (@LT.lt J R.objectOrder.toLT) :=
  wellFounded_reedyStrictClosure R.wellFounded_step

/-- Every nonempty set has a minimal object for the original Reedy order. -/
theorem exists_objectOrder_minimal (R : ReedyCategory J) {S : Set J} (hS : S.Nonempty) :
    ∃ X ∈ S, ∀ Y ∈ S, @LE.le J R.objectOrder.toLE Y X → Y = X := by
  obtain ⟨X, hX, hmin⟩ := exists_reedyStrictClosure_minimal R.wellFounded_step hS
  refine ⟨X, hX, fun Y hY h ↦ ?_⟩
  exact (R.transGen_oneStepRelation_iff.1 h).elim id (fun hs ↦ (hmin Y hY hs).elim)

end ReedyCategory

end HigherToposTheory
