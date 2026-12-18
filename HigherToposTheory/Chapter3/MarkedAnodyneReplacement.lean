module

public import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedSmallObject

/-!
# Marked-anodyne replacement over a simplicial base

The replacement used in
[HTT Proposition 3.1.4.1, printed pp. 160–161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=178)
factors the marked structure map into the maximally marked base. The
functorial factorization gives a natural marked-anodyne unit, and the
right lifting map gives the natural marking of a Cartesian fibration.
-/

public section

open CategoryTheory MorphismProperty

universe u

namespace HigherToposTheory.MarkedSSet

private def structureArrow (S : SSet.{u}) : MarkedSSetOver S ⥤ Arrow MarkedSSet.{u} where
  obj X := Arrow.mk X.hom
  map {X Y} f := Arrow.homMk f.left (𝟙 _) (by
    change f.left ≫ Y.hom = X.hom ≫ 𝟙 _
    exact (Over.w f).trans (Category.comp_id _).symm)
  map_id X := Arrow.hom_ext _ _ rfl rfl
  map_comp f g := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

private noncomputable abbrev replacementFactorization :
    FunctorialFactorizationData markedAnodyne.{u} markedAnodyne.{u}.rlp :=
  functorialFactorizationData _ _

/-- Factor each structure map over `S` through a marked-anodyne map followed
by a map with the corresponding right lifting property. -/
noncomputable def markedAnodyneReplacement (S : SSet.{u}) : MarkedSSetOver S ⥤ MarkedSSetOver S where
  obj X := Over.mk (replacementFactorization.p.app ((structureArrow S).obj X))
  map {X Y} f := Over.homMk (replacementFactorization.Z.map ((structureArrow S).map f)) (by
    have h := replacementFactorization.p.naturality ((structureArrow S).map f)
    change replacementFactorization.Z.map ((structureArrow S).map f) ≫
      replacementFactorization.p.app ((structureArrow S).obj Y) =
        replacementFactorization.p.app ((structureArrow S).obj X) ≫ 𝟙 _ at h
    exact h.trans (Category.comp_id _))
  map_id X := by
    apply Over.OverMorphism.ext
    change replacementFactorization.Z.map ((structureArrow S).map (𝟙 X)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp {X Y W} f g := by
    apply Over.OverMorphism.ext
    change replacementFactorization.Z.map ((structureArrow S).map (f ≫ g)) =
      replacementFactorization.Z.map ((structureArrow S).map f) ≫
        replacementFactorization.Z.map ((structureArrow S).map g)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- The left factors of the structure maps form a natural transformation
in the marked slice. -/
noncomputable def markedAnodyneReplacementUnit (S : SSet.{u}) :
    𝟭 (MarkedSSetOver S) ⟶ markedAnodyneReplacement S where
  app X := Over.homMk (replacementFactorization.i.app ((structureArrow S).obj X))
    replacementFactorization.fac_app
  naturality _ _ f := Over.OverMorphism.ext
    (replacementFactorization.i.naturality ((structureArrow S).map f))

variable {S : SSet.{u}}

/-- Each component of the replacement unit is marked anodyne. -/
theorem markedAnodyneReplacementUnit_markedAnodyne (X : MarkedSSetOver S) :
    markedAnodyne ((markedAnodyneReplacementUnit S).app X).left :=
  replacementFactorization.hi ((structureArrow S).obj X)

/-- The actual replacement structure map lifts against marked anodyne maps. -/
theorem markedAnodyneReplacement_rlp (X : MarkedSSetOver S) :
    markedAnodyne.rlp ((markedAnodyneReplacement S).obj X).hom :=
  replacementFactorization.hp ((structureArrow S).obj X)

/-- The replacement structure map is a Cartesian fibration and its marking
is the natural marking on that same map. -/
theorem markedAnodyneReplacement_exists_eq_natural (X : MarkedSSetOver S) :
    let Y := (markedAnodyneReplacement S).obj X
    ∃ hp : IsCartesianFibration Y.hom.hom, Y.left = natural Y.hom.hom hp :=
  (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 (markedAnodyneReplacement_rlp X)

end HigherToposTheory.MarkedSSet
