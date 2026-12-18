module

public import HigherToposTheory.Chapter1.RealizedLiftingTests
public import LeanFormalizations.Quasicategories.KanReplacement
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import LeanFormalizations.Quasicategories.CylinderMappingFiber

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

/-- Swapping the factors of the left prism gives the ordinary right-cylinder endpoint. -/
theorem RealizedPrism.face_comp_braiding_inv (A : SSet.{u}) (right : Bool) :
    RealizedPrism.face A right ≫ (β_ A (Δ[1] : SSet.{u})).inv =
      if right then SSet.ι₁ else SSet.ι₀ := by
  have h : RealizedPrism.face A right = leftCylinderEndpoint (if right then 1 else 0) A := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact (RealizedPrism.face_app (T := A) right d x).trans (by cases right <;> rfl)
  cases right
  · change _ = SSet.ι₀
    rw [h]
    change leftCylinderEndpoint 0 A ≫ _ = _
    rw [← ι₀_braiding_eq_leftCylinderEndpoint A, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change _ = SSet.ι₁
    rw [h]
    change leftCylinderEndpoint 1 A ≫ _ = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint A, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Geometric realization carries the ordinary simplicial cylinder homotopy
to a continuous homotopy with the corresponding endpoints. -/
def realizeSimplicialHomotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    (toTop.map f).hom.Homotopy (toTop.map g).hom := by
  let h := (β_ A (Δ[1] : SSet.{u})).inv ≫ H.h
  let F : C(I × |A|, |B|) := (toTop.map h).hom.comp (RealizedPrism.homeo A).symm
  have he (right : Bool) (x : |A|) :
      F (RealizedPrism.endpoint right, x) = (if right then toTop.map g else toTop.map f) x := by
    rw [← RealizedPrism.homeo_face right x]
    change (toTop.map h) ((RealizedPrism.homeo A).symm
      (RealizedPrism.homeo A (toTop.map (RealizedPrism.face A right) x))) = _
    rw [Homeomorph.symm_apply_apply, ← toTop.map_comp_apply]
    simp only [h, ← Category.assoc, RealizedPrism.face_comp_braiding_inv]
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte, H.h₀]
    · simp only [ite_true, H.h₁]
  exact ⟨F, fun x => he false x, fun x => he true x⟩

/-- An ordinary simplicial homotopy equivalence realizes to a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_homotopyInverse {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) : simplicialGeometricWeakEquivalences f := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  apply isWeakHomotopyEquivalence_of_homotopyInverse (toTop.map f).hom (toTop.map g).hom
  · have h := realizeSimplicialHomotopy H
    rw [toTop.map_comp, toTop.map_id] at h
    exact h
  · have h := realizeSimplicialHomotopy K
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
