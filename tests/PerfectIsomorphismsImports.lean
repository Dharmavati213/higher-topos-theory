module

import HigherToposTheory

open CategoryTheory HigherToposTheory

example : List Lean.Name :=
  [``IsPerfectMorphismClass, ``IsPerfectMorphismClass.filteredColimits,
    ``IsPerfectMorphismClass.smallGenerator, ``isPerfectMorphismClass_isomorphisms]

universe w v u

example {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    {X Y : C} (e : X ≅ Y) : (MorphismProperty.isomorphisms C) e.hom :=
  (isPerfectMorphismClass_isomorphisms C).containsIsomorphisms _ (inferInstanceAs (IsIso e.hom))
