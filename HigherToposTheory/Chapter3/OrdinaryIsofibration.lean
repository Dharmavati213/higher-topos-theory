module

public import Mathlib.CategoryTheory.EqToHom

/-!
# Ordinary isofibrations (HTT Definition A.3.2.7)
-/

@[expose] public section

namespace HigherToposTheory.OrdinaryCat

open CategoryTheory

/-- A functor lifts every isomorphism out of the image of a specified source object.
The endpoint is prescribed by equality, and the lifted arrow maps to the given arrow
after transport along that equality. -/
def IsIsofibration {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) : Prop :=
  ∀ (x : C) (y : D) (e : F.obj x ≅ y),
    ∃ (x' : C) (h : F.obj x' = y) (e' : x ≅ x'),
      F.map e'.hom ≫ eqToHom h = e.hom

end HigherToposTheory.OrdinaryCat
