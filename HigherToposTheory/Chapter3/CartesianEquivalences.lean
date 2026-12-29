module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter3.MarkedMappingSpaces

/-!
# Cartesian equivalences

[HTT §3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=173), the definition after
Proposition 3.1.3.3 (April 9, 2017, printed p. 155).

A map of marked simplicial sets over `S` is a Cartesian equivalence
(`MarkedSSet.IsCartesianEquivalence`) when precomposition with it induces a categorical
equivalence, in the sense of
[HTT Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43), between the
mapping ∞-categories `Map♭_S(−, Z♮)` for every Cartesian fibration `Z ⟶ S`. This is condition (1)
of Proposition 3.1.3.3. The equivalence with condition (2), on the largest Kan complexes
`Map♯_S(−, Z♮)`, is proved in `HigherToposTheory.Chapter3.MarkedMappingCoreCriterion`.

The conclusion of Remark 3.1.3.4, that a map over `S` which is marked anodyne is a Cartesian
equivalence, is `MarkedSSet.isCartesianEquivalence_of_markedAnodyne` in
`HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherToposTheory

namespace MarkedSSet

variable {S : SSet.{u}}

/-- **HTT §3.1.3, the definition after Proposition 3.1.3.3.** A map `f : X ⟶ Y` of marked
simplicial sets over `S` is a *Cartesian equivalence* when, for every Cartesian fibration
`p : Z ⟶ S` with `Z` in the universe of `S`, precomposition with `f`, from `Map♭_S(Y, Z♮)` to
`Map♭_S(X, Z♮)`, is a categorical equivalence in the sense of HTT Definition 1.1.5.14. Both
sides are ∞-categories (Remark 3.1.3.1), and the source uses "equivalence of ∞-categories" for a
categorical equivalence between ∞-categories.

This is condition (1) of Proposition 3.1.3.3. The source defines Cartesian equivalences by the
equivalent conditions of that proposition; condition (2), on the largest Kan complexes
`Map♯_S`, and the equivalence of the two conditions are not formalized here. -/
def IsCartesianEquivalence {X Y : MarkedSSetOver S} (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z : SSet.{u}⦄ (p : Z ⟶ S) (hp : IsCartesianFibration p),
    SimplicialMap.IsCategoricalEquivalence
      (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p))

end MarkedSSet

end HigherToposTheory
