module

public import HigherToposTheory.Chapter1.CoherentRealizationComponents

/-!
# The ordinary nerve adjunction on coherent components

[HTT Proposition 1.2.3.1, pp. 28–29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=46)
identifies the ordinary nerve as right adjoint to the functor that takes components of
the hom objects of the coherent realization. The natural comparison with Mathlib's
homotopy category transports its adjunction and identifies the unit and counit.
-/

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

/-- HTT Proposition 1.2.3.1 on the actual coherent realization and its component category.
No fibrancy assumption is made on the simplicial set. -/
noncomputable def coherentComponentNerveAdjunction :
    (coherentRealization.{u} ⋙ simplicialComponentFunctor) ⊣ nerveFunctor :=
  nerveAdjunction.ofNatIsoLeft coherentRealizationComponentsIso.symm

/-- The original unit compares to the Mathlib unit through the inverse component comparison. -/
theorem coherentComponentNerveAdjunction_unit_app (X : SSet.{u}) :
    coherentComponentNerveAdjunction.unit.app X =
      nerveAdjunction.unit.app X ≫ nerveFunctor.map (coherentRealizationComponentsIso.inv.app X) := by
  simp [coherentComponentNerveAdjunction, Adjunction.ofNatIsoLeft]

/-- The original counit is the comparison at the ordinary nerve followed by the Mathlib counit. -/
theorem coherentComponentNerveAdjunction_counit_app (C : Cat.{u, u}) :
    coherentComponentNerveAdjunction.counit.app C =
      coherentRealizationComponentsIso.hom.app (nerveFunctor.obj C) ≫ nerveAdjunction.counit.app C := by
  simp [coherentComponentNerveAdjunction, Adjunction.ofNatIsoLeft]

/-- A functor out of the original component category transposes to a map into the ordinary
nerve. The transposition agrees with Mathlib's after the component comparison. -/
theorem coherentComponentNerveAdjunction_homEquiv_apply {X : SSet.{u}} {C : Cat.{u, u}}
    (F : (coherentRealization ⋙ simplicialComponentFunctor).obj X ⟶ C) :
    coherentComponentNerveAdjunction.homEquiv X C F =
      nerveAdjunction.homEquiv X C (coherentRealizationComponentsIso.inv.app X ≫ F) :=
  Adjunction.homEquiv_ofNatIsoLeft_apply _ _ F

end HigherToposTheory
