module

public import HigherToposTheory.Chapter3.CartesianTrivialFibrations
public import HigherToposTheory.Chapter3.CartesianEquivalences
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

/-!
# The natural markings of Cartesian fibrant objects

The forward implication of
[HTT Proposition 3.1.4.1, printed pp. 160–161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=178)
follows by restricting the extension property to marked anodyne maps.
The marked-anodyne characterization then applies to the actual structure
map to the maximally marked base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- The extension property defining fibrancy in the Cartesian model
structure on the marked slice. -/
def IsCartesianFibrant (X : MarkedSSetOver S) : Prop :=
  ∀ ⦃A B : MarkedSSetOver S⦄ (i : A ⟶ B), cofibrationsOver S i → IsCartesianEquivalence i →
    ∀ a : A ⟶ X, ∃ b : B ⟶ X, i ≫ b = a

/-- The extension property of a Cartesian fibrant object gives the
marked-anodyne lifting property of its actual structure map. -/
theorem IsCartesianFibrant.rlp_markedAnodyne {X : MarkedSSetOver S} (hX : IsCartesianFibrant X) :
    markedAnodyne.rlp X.hom := by
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i' : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
  let a' : Over.mk (i ≫ b) ⟶ X := Over.homMk a sq.w
  obtain ⟨d, hd⟩ := hX i' (markedAnodyne_le_cofibrations i hi)
    (isCartesianEquivalence_of_markedAnodyne i' hi) a'
  exact ⟨⟨{ l := d.left
            fac_left := congrArg Over.Hom.left hd
            fac_right := Over.w d }⟩⟩

/-- A Cartesian fibrant object has a Cartesian structure map and its
marking is exactly the natural marking of that map. -/
theorem IsCartesianFibrant.exists_eq_natural {X : MarkedSSetOver S} (hX : IsCartesianFibrant X) :
    ∃ hp : IsCartesianFibration X.hom.hom, X.left = natural X.hom.hom hp :=
  (rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX.rlp_markedAnodyne

end HigherToposTheory.MarkedSSet
