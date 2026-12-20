module

public import HigherToposTheory.Chapter1.ReedyCategory

/-!
# The strict Reedy order

[HTT Remark A.2.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=853)
uses the transitive closure of the Reedy relation to select minimal objects.
We use its strict form, the relation of being joined by a nonempty chain of strict Reedy
steps. Adjoining equality gives the corresponding non-strict order.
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

end HigherToposTheory
