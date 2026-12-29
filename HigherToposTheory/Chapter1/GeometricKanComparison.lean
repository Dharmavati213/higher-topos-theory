module

public import HigherToposTheory.Chapter1.RealizedKanComparison
public import LeanFormalizations.Quasicategories.KanReplacement
import HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter1.GridFaceKanComparison
import HigherToposTheory.Chapter1.GridPrismKanLift
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.SimultaneousGridPrism

/-!
# Geometric weak equivalences are the Kan-invertible maps

This discharges the identification of the geometric weak equivalences of
[HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37) with the maps
inverted by Kan replacement in the simplicial homotopy category of Kan complexes,
the first missing premise of
[HTT Lemma 2.2.3.7, p. 83](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).

A Kan fibration between Kan complexes that realizes to a weak homotopy equivalence
lifts against every cubical boundary: the square is approximated by a grid prism,
the prism lifts strictly against the fibration and its top corner is a Kan-class
comparison of pairs. Hence it lifts against all monomorphisms. For an arbitrary
map `f : A ⟶ B` factor `f` followed by the anodyne Kan replacement unit of `B`
as an anodyne extension followed by a Kan fibration. The fibration has Kan
source and target, and right cancellation of topological weak homotopy
equivalences shows that it realizes to one. No Kan hypothesis is placed on `A`
or `B`.
-/

public section

open CategoryTheory SSet MorphismProperty HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- A Kan fibration between Kan complexes whose geometric realization is a weak
homotopy equivalence has the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_of_simplicialGeometricWeakEquivalences {K L : SSet.{u}}
    [K.KanComplex] [L.KanComplex] (q : K ⟶ L) [Fibration q]
    (hq : simplicialGeometricWeakEquivalences q) : (monomorphisms SSet.{u}).rlp q := by
  refine (cubicalBoundary_lifting_iff_rlp_monomorphisms q).1 fun d => ⟨fun {a b} sq => ?_⟩
  obtain ⟨n, ⟨P⟩⟩ := RealizedGrid.exists_gridPrism q a b sq hq
  obtain ⟨hs, ht⟩ := P.top_isIso_kanClass
  exact P.hasLift_of_kanClass sq hs ht

/-- Right cancellation of geometric weak equivalences along a first factor. -/
private theorem simplicialGeometricWeakEquivalences_of_comp {X Y Z : SSet.{u}} {i : X ⟶ Y}
    {p : Y ⟶ Z} (hi : simplicialGeometricWeakEquivalences i)
    (hip : simplicialGeometricWeakEquivalences (i ≫ p)) :
    simplicialGeometricWeakEquivalences p := by
  have e : (toTop.map p).hom.comp (toTop.map i).hom = (toTop.map (i ≫ p)).hom := by
    rw [toTop.map_comp, TopCat.hom_comp]
  change IsWeakHomotopyEquivalence (toTop.map p).hom
  rw [← IsWeakHomotopyEquivalence.comp_right_iff hi, e]
  exact hip

/-- A geometric weak equivalence between arbitrary simplicial sets is inverted
by Kan replacement in the simplicial homotopy category of Kan complexes. -/
theorem isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences {A B : SSet.{u}}
    (f : A ⟶ B) (hf : simplicialGeometricWeakEquivalences f) :
    IsIso (toKanHomotopyCategory.map f) := by
  let η := kanReplacementUnit.app B
  have hη : anodyneExtensions η := anodyneExtensions_kanReplacementUnit B
  have : (kanReplacement.obj B).KanComplex := kanComplex_kanReplacement B
  let F := MorphismProperty.factorizationData modelCategoryQuillen.J.rlp.llp
    modelCategoryQuillen.J.rlp (f ≫ η)
  have hi : anodyneExtensions F.i := F.hi
  have : Fibration F.p := (modelCategoryQuillen.fibration_iff _).2 F.hp
  have : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hp : simplicialGeometricWeakEquivalences F.p := by
    refine simplicialGeometricWeakEquivalences_of_comp
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi) ?_
    rw [F.fac]
    change IsWeakHomotopyEquivalence (toTop.map (f ≫ η)).hom
    rw [toTop.map_comp, TopCat.hom_comp]
    exact (simplicialGeometricWeakEquivalences_of_anodyneExtensions hη).comp hf
  have : IsIso (toKanHomotopyCategory.map F.p) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan F.p).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms F.p
        (rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hp))
  have : IsIso (toKanHomotopyCategory.map F.i) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi
  have : IsIso (toKanHomotopyCategory.map η) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions hη
  have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map η) := by
    rw [← Functor.map_comp, ← F.fac, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map η)

/-- A map of simplicial sets realizes to a weak homotopy equivalence exactly when
Kan replacement inverts it in the simplicial homotopy category of Kan complexes. -/
theorem simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map {A B : SSet.{u}}
    (f : A ⟶ B) :
    simplicialGeometricWeakEquivalences f ↔ IsIso (toKanHomotopyCategory.map f) :=
  ⟨isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f,
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map f⟩

/-- The geometric weak equivalences are the maps inverted by `toKanHomotopyCategory`. -/
theorem simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms :
    simplicialGeometricWeakEquivalences.{u} =
      (isomorphisms KanHomotopyCategory.{u}).inverseImage toKanHomotopyCategory := by
  ext A B f
  exact simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f

/-- Weak homotopy equivalences are stable under composition with isomorphisms. -/
instance simplicialGeometricWeakEquivalences_respectsIso :
    simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- Kan replacement into the simplicial homotopy category of Kan complexes is a
localization of simplicial sets at the geometric weak equivalences. -/
instance toKanHomotopyCategory_isLocalization_simplicialGeometricWeakEquivalences :
    toKanHomotopyCategory.{u}.IsLocalization simplicialGeometricWeakEquivalences :=
  toKanHomotopyCategory_isLocalization_of_le _
    (fun _ _ _ hi => simplicialGeometricWeakEquivalences_of_anodyneExtensions hi)
    (fun _ _ f hf => isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf)

end
end HigherToposTheory
