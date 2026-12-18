module

public import HigherToposTheory.Chapter3.CartesianEquivalences
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality

/-!
# Isomorphisms and two-out-of-three for Cartesian equivalences

These are the first two conditions of
[HTT Definition A.2.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=843)
for the class of Cartesian equivalences in Proposition 3.1.3.7. The test
against a naturally marked Cartesian fibration is contravariant in the
marked slice map.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- The Cartesian equivalences as a morphism property of the marked slice. -/
abbrev cartesianEquivalences (S : SSet.{u}) : MorphismProperty (MarkedSSetOver S) :=
  fun _ _ f ↦ IsCartesianEquivalence f

private theorem flatMapOverPrecomp_comp {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (T : MarkedSSetOver S) :
    flatMapOverPrecomp (f ≫ g) T = flatMapOverPrecomp g T ≫ flatMapOverPrecomp f T :=
  congrArg Hom.hom (markedMapOverPrecomp_comp f g T)

private noncomputable def flatTest (T : MarkedSSetOver S) : (MarkedSSetOver S)ᵒᵖ ⥤ SSet.{u} where
  obj X := flatMapOver X.unop T
  map f := flatMapOverPrecomp f.unop T
  map_id X := congrArg Hom.hom (markedMapOverPrecomp_id X.unop T)
  map_comp f g := flatMapOverPrecomp_comp g.unop f.unop T

/-- Every isomorphism in the marked slice is a Cartesian equivalence. -/
theorem isCartesianEquivalence_of_isIso {X Y : MarkedSSetOver S} (f : X ⟶ Y) [IsIso f] :
    IsCartesianEquivalence f := by
  intro Z p hp
  exact SimplicialMap.IsCategoricalEquivalence.of_isIso
    ((flatTest (MarkedSSetOver.mk (natural p hp) p)).map f.op)

instance : (cartesianEquivalences S).IsMultiplicative where
  id_mem X := isCartesianEquivalence_of_isIso (𝟙 X)
  comp_mem f g hf hg := by
    intro Z p hp
    rw [flatMapOverPrecomp_comp]
    exact (hg p hp).comp (hf p hp)

instance : (cartesianEquivalences S).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := by
    intro Z p hp
    have h := hfg p hp
    rw [flatMapOverPrecomp_comp] at h
    exact (hg p hp).of_precomp h
  of_precomp f g hf hfg := by
    intro Z p hp
    have h := hfg p hp
    rw [flatMapOverPrecomp_comp] at h
    exact (hf p hp).of_postcomp h

end HigherToposTheory.MarkedSSet
