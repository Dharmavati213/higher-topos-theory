module

public import HigherToposTheory.Chapter1.RealizedLiftingTests
public import LeanFormalizations.Quasicategories.KanReplacement
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.RealizedSimplicialCylinder

/-!
# Geometric weak equivalences from the ordinary Kan homotopy category

Realizing the two homotopies of a simplicial homotopy inverse gives genuine
continuous homotopies. For arbitrary simplicial sets, the natural anodyne
replacement units then compare the original map with the replacement map.
This supplies the geometric implication used for the Q-realization counit
[HTT Corollary 2.2.2.10, p. 77](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=95).
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet LeanFormalizations.Quasicategories
open scoped Topology unitInterval

universe u

namespace HigherToposTheory
noncomputable section

private def realizeHomotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    (toTop.map f).hom.Homotopy (toTop.map g).hom := by
  let F : C(I × |A|, |B|) := (toTop.map H.h).hom.comp (RealizedPrism.cylinderHomeo A).symm
  have he (right : Bool) (x : |A|) :
      F (RealizedPrism.endpoint right, x) = (if right then toTop.map g else toTop.map f) x := by
    rw [← RealizedPrism.cylinderHomeo_endpoint right x]
    change (toTop.map H.h) ((RealizedPrism.cylinderHomeo A).symm
      (RealizedPrism.cylinderHomeo A (toTop.map (if right then SSet.ι₁ else SSet.ι₀) x))) = _
    rw [Homeomorph.symm_apply_apply, ← toTop.map_comp_apply]
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte, H.h₀]
    · simp only [ite_true, H.h₁]
  exact ⟨F, fun x => he false x, fun x => he true x⟩

/-- An ordinary simplicial homotopy equivalence realizes to a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_homotopyInverse {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) : simplicialGeometricWeakEquivalences f := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  apply isWeakHomotopyEquivalence_of_homotopyInverse (toTop.map f).hom (toTop.map g).hom
  · have h := realizeHomotopy H
    rw [toTop.map_comp, toTop.map_id] at h
    exact h
  · have h := realizeHomotopy K
    rw [toTop.map_comp, toTop.map_id] at h
    exact h

/-- A map inverted by the actual ordinary Kan localization is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map
    {A B : SSet.{u}} (f : A ⟶ B) (hf : IsIso (toKanHomotopyCategory.map f)) :
    simplicialGeometricWeakEquivalences f := by
  have hReplacement : HasSimplicialHomotopyInverse (kanReplacement.map f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := replacementClassObj A) (Y := replacementClassObj B) _).mp hf
  have hMap : IsWeakHomotopyEquivalence (toTop.map (kanReplacement.map f)).hom :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hReplacement
  have hUnit (X : SSet.{u}) : IsWeakHomotopyEquivalence (toTop.map (kanReplacementUnit.app X)).hom :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit X)
  have hsquare :
      (toTop.map (kanReplacementUnit.app B)).hom.comp (toTop.map f).hom =
        (toTop.map (kanReplacement.map f)).hom.comp (toTop.map (kanReplacementUnit.app A)).hom := by
    have h := congrArg TopCat.Hom.hom (toTop.congr_map (kanReplacementUnit.naturality f))
    simpa only [Functor.id_map, Functor.map_comp, TopCat.hom_comp] using h
  apply ((hUnit B).comp_left_iff (toTop.map f).hom).mp
  rw [hsquare]
  exact hMap.comp (hUnit A)

end
end HigherToposTheory
