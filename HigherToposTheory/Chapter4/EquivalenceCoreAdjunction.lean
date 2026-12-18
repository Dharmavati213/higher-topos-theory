module

public import HigherToposTheory.Chapter1.EquivalenceCore
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# The equivalence core adjunction

[HTT §1.2.5, printed p. 36](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=54),
after Proposition 1.2.5.3. The inclusion of Kan complexes into
quasicategories has the equivalence core as its right adjoint. On the
underlying simplicial sets its counit is the core inclusion. The induced
map on cores of a categorical equivalence is a simplicial homotopy
equivalence.
-/

@[expose] public section

open CategoryTheory SSet LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

/-- Include the full subcategory of Kan complexes into the full subcategory
of quasicategories. -/
def kanInclusion : KanCat.{u} ⥤ QCat.{u} :=
  ObjectProperty.ιOfLE fun X h ↦
    letI : X.KanComplex := h
    inferInstance

/-- Take the actual equivalence core, regarded as an object of `KanCat`. -/
def equivalenceCoreRightAdjoint : QCat.{u} ⥤ KanCat.{u} :=
  ObjectProperty.lift SSet.KanComplex
    (ObjectProperty.ι SSet.Quasicategory ⋙ equivalenceCoreFunctor.{u})
    (fun X ↦
      letI : X.obj.Quasicategory := X.property
      equivalenceCore_kanComplex X.obj)

@[simp]
theorem equivalenceCoreRightAdjoint_map_hom {X Y : QCat.{u}} (f : X ⟶ Y) :
    (equivalenceCoreRightAdjoint.map f).hom = equivalenceCoreMap f.hom := rfl

/-- Postcomposition with the core inclusion exhibits the core functor
as right adjoint to the inclusion of Kan complexes. -/
def kanInclusionEquivalenceCoreAdjunction :
    kanInclusion.{u} ⊣ equivalenceCoreRightAdjoint.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv K X :=
      letI : K.obj.KanComplex := K.property
      let comparison := equivalenceCoreLiftEquiv K.obj X.obj
      { toFun f := ObjectProperty.homMk (comparison.symm f.hom)
        invFun f := ObjectProperty.homMk (comparison f.hom)
        left_inv f := ObjectProperty.hom_ext SSet.Quasicategory (comparison.apply_symm_apply f.hom)
        right_inv f := ObjectProperty.hom_ext SSet.KanComplex (comparison.symm_apply_apply f.hom) }
    homEquiv_naturality_left_symm := by
      intro K' K X f g
      apply ObjectProperty.hom_ext
      exact Category.assoc f.hom g.hom (equivalenceCore X.obj).ι
    homEquiv_naturality_right := by
      intro K X Y f g
      let _ : K.obj.KanComplex := K.property
      let source := equivalenceCoreLiftEquiv K.obj X.obj
      let target := equivalenceCoreLiftEquiv K.obj Y.obj
      apply ObjectProperty.hom_ext
      apply (cancel_mono (equivalenceCore Y.obj).ι).1
      change target.symm (f.hom ≫ g.hom) ≫ (equivalenceCore Y.obj).ι =
        (source.symm f.hom ≫ equivalenceCoreMap g.hom) ≫ (equivalenceCore Y.obj).ι
      rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc]
      exact (target.apply_symm_apply _).trans
        (congrArg (· ≫ g.hom) (source.apply_symm_apply f.hom)).symm }

@[simp]
theorem kanInclusionEquivalenceCoreAdjunction_counit_hom (X : QCat.{u}) :
    (kanInclusionEquivalenceCoreAdjunction.counit.app X).hom = (equivalenceCore X.obj).ι := by
  change 𝟙 (equivalenceCore X.obj : SSet.{u}) ≫ (equivalenceCore X.obj).ι = _
  exact Category.id_comp _

/-- A categorical equivalence in the sense of the Book induces a simplicial
map with a homotopy inverse on the two Kan cores. -/
theorem SimplicialMap.IsCategoricalEquivalence.hasSimplicialHomotopyInverse_equivalenceCoreMap
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    HasSimplicialHomotopyInverse (equivalenceCoreMap f) :=
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    hf.categoricalEquivalences

end HigherToposTheory
