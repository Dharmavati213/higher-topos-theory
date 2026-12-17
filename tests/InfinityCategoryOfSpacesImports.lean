import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

/-!
Import checks for HTT Definition 1.2.16.1 and Remarks 1.2.16.2 and
1.2.16.4.
See `Examples/SpaceVertices.lean` for witnesses.
-/

open CategoryTheory MonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

namespace InfinityCategoryOfSpacesImportTests
noncomputable section

/-! ### Definition 1.2.16.1 and universes -/

-- `Kan` has objects in `Type (u + 1)` and morphisms in `Type u`; `S` lies in `SSet.{u + 1}`.
example : Type (u + 1) := KanCat.{u}
example (X Y : KanCat.{u}) : Type u := X ⟶ Y
example : SSet.{u + 1} := spaces.{u}
example : spaces.{u} = SimplicialNerve KanCat.{u} := rfl

-- `Kan` is a simplicial category whose hom objects are the internal homs `Y^X`.
example : SimplicialCategory KanCat.{u} := inferInstance
example (X Y : KanCat.{u}) : (X ⟶[SSet] Y) = (ihom X.obj).obj Y.obj :=
  KanCat.sHom_eq X Y
example (X Y : KanCat.{u}) : (X ⟶[SSet] Y) = functorSimplicialSet X.obj Y.obj :=
  KanCat.sHom_eq_functorSimplicialSet X Y

-- The vertex classified by a Kan complex is the shared nerve vertex.
example (X : KanCat.{u}) :
    SSet.yonedaEquiv.symm (spaces.ofKan X) =
      LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} X :=
  spaces.yonedaEquiv_symm_ofKan X

-- The vertex identification holds for the nerve of any simplicial category, e.g. `SSet`.
example (X : SSet.{u}) :
    simplicialNerveVertexEquiv SSet.{u} ((simplicialNerveVertexEquiv SSet.{u}).symm X) = X :=
  (simplicialNerveVertexEquiv SSet.{u}).apply_symm_apply X

/-! ### Remark 1.2.16.2 -/

-- Every hom object of `Kan` is a Kan complex, and `S` is a quasicategory.
example (X Y : KanCat.{u}) : (X ⟶[SSet] Y).KanComplex := inferInstance
example : spaces.{u}.Quasicategory := inferInstance
example : (SimplicialNerve KanCat.{u}).Quasicategory := inferInstance

/-! ### Remark 1.2.16.4 -/

-- The small spaces form a large ∞-category: their vertices are not `u`-small,
-- but they are `(u + 1)`-small.
example : ¬ Small.{u} (spaces.{u} _⦋0⦌) := not_small_spaces
example : Small.{u + 1} (spaces.{u} _⦋0⦌) := small_self _

-- The large spaces are the spaces one universe up, and are not `(u + 1)`-small.
example : largeSpaces.{u} = spaces.{u + 1} := rfl
example : SSet.{u + 2} := largeSpaces.{u}
example : ¬ Small.{u + 1} (largeSpaces.{u} _⦋0⦌) := not_small_largeSpaces
example : largeSpaces.{u}.Quasicategory := inferInstance

end
end InfinityCategoryOfSpacesImportTests
