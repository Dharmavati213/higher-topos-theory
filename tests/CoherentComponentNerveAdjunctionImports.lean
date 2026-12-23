module

import HigherToposTheory

open CategoryTheory HigherToposTheory

universe u

example : List Lean.Name :=
  [``coherentComponentNerveAdjunction,
   ``coherentComponentNerveAdjunction_unit_app,
   ``coherentComponentNerveAdjunction_counit_app,
   ``coherentComponentNerveAdjunction_homEquiv_apply]

-- The unit criterion of HTT 2.3.4.5 applies to the unit targeting the original components.
example (X : SSet.{u}) :
    List.TFAE [IsIso (coherentComponentNerveAdjunction.unit.app X),
      ∃ (E : Type u) (_ : SmallCategory E), Nonempty (X ≅ nerve E),
      IsNCategory 1 X] := by
  have unitIso : IsIso (coherentComponentNerveAdjunction.unit.app X) ↔
      IsIso (nerveAdjunction.unit.app X) := by
    rw [coherentComponentNerveAdjunction_unit_app, isIso_comp_right_iff]
  rw [propext unitIso]
  exact tfae_isIso_nerveAdjunction_unit X
