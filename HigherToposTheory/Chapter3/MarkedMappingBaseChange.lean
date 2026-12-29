module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Base change of marked mapping families

Restriction of a marked mapping family to a new simplicial base is obtained
by pulling back its target and retaining its parameter. Strict vertex
restriction is used for the implication (2) ⇒ (3) of
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

/-- Change the base of a family in the marked slice while retaining its parameter. -/
noncomputable def markedMapOverBaseChange {S T : SSet.{u}} (g : T ⟶ S)
    (X Y : MarkedSSetOver S) :
    markedMapOver X Y ⟶ markedMapOver ((Over.pullback (sharp.map g)).obj X)
      ((Over.pullback (sharp.map g)).obj Y) := by
  let G := Over.pullback (sharp.map g)
  let X' := G.obj X
  let Y' := G.obj Y
  let A := markedMapOver X Y
  let ev := markedMapOverEquiv X Y A (𝟙 A)
  let q : X'.left ⟶ X.left := pullback.fst X.hom (sharp.map g)
  have hq : q ≫ X.hom = X'.hom ≫ sharp.map g := pullback.condition
  have hw : ((q ▷ A) ≫ ev.1) ≫ Y.hom = (fst X'.left A ≫ X'.hom) ≫ sharp.map g := by
    rw [Category.assoc, ev.2, whiskerRight_fst_assoc, Category.assoc, hq]
  exact (markedMapOverEquiv X' Y' A).symm
    ⟨pullback.lift ((q ▷ A) ≫ ev.1) (fst X'.left A ≫ X'.hom) hw, pullback.lift_snd _ _ _⟩

/-- The restricted transpose projects to the original transpose evaluated after changing the
base of the source. Its projection to the new base is the slice equation of the transpose. -/
theorem markedMapOverEquiv_comp_baseChange {S T : SSet.{u}} (g : T ⟶ S)
    (X Y : MarkedSSetOver S) {K : MarkedSSet.{u}} (a : K ⟶ markedMapOver X Y) :
    (markedMapOverEquiv ((Over.pullback (sharp.map g)).obj X)
      ((Over.pullback (sharp.map g)).obj Y) K (a ≫ markedMapOverBaseChange g X Y)).1 ≫
        pullback.fst Y.hom (sharp.map g) =
      pullback.fst X.hom (sharp.map g) ▷ K ≫ (markedMapOverEquiv X Y K a).1 := by
  rw [markedMapOverEquiv_comp, markedMapOverBaseChange, Equiv.apply_symm_apply]
  dsimp only
  rw [Category.assoc, pullback.lift_fst, whisker_exchange_assoc,
    ← markedMapOverEquiv_comp, Category.comp_id]

end HigherToposTheory.MarkedSSet
