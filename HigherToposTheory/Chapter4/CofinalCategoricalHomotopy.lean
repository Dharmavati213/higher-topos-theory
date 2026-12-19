module

public import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
public import Mathlib.CategoryTheory.Localization.Predicate
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Cofinality in the categorical localization

[HTT Corollary 4.1.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=245)
(April 2017, p. 227) says that cofinality depends only on the image of a
simplicial map in the localization at categorical equivalences.
-/

public section

open CategoryTheory MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem functionSpaceIsoClass_eq_of_localization_eq {A B : SSet.{u}}
    [B.Quasicategory] {f g : A ⟶ B} (h : AreEqualizedByLocalization categoricalEquivalences f g) :
    functionSpaceIsoClass f = functionSpaceIsoClass g := by
  let F : SSet.{u}ᵒᵖ ⥤ Type u :=
    MonoidalClosed.internalHom ⋙ (evaluation SSet SSet).obj B ⋙ hoFunctor ⋙ isomorphismClasses
  have hF : categoricalEquivalences.IsInvertedBy F.rightOp := by
    intro X Y i hi
    have : IsIso (F.map i.op) := (CategoryTheory.isIso_iff_bijective _).2 (hi B)
    change IsIso (F.map i.op).op
    infer_instance
  have he := congrArg Quiver.Hom.unop (h.map_eq_of_isInvertedBy F.rightOp hF)
  change (hoFunctor ⋙ isomorphismClasses).map ((pre f).app B) =
    (hoFunctor ⋙ isomorphismClasses).map ((pre g).app B) at he
  simpa only [pre_functionSpaceIsoClass, Category.comp_id] using
    ConcreteCategory.congr_hom he (functionSpaceIsoClass (𝟙 B))

/-- **HTT Corollary 4.1.1.10.** Maps with equal images in the localization
at categorical equivalences are cofinal under the same conditions. The
localizing class agrees with the printed notion by the comparison with
HTT Definition 1.1.5.14. -/
theorem isCofinal_iff_of_categoricalLocalization_eq {A B : SSet.{u}} {f g : A ⟶ B}
    (h : AreEqualizedByLocalization categoricalEquivalences f g) : IsCofinal f ↔ IsCofinal g := by
  obtain ⟨T, q, hT, hq⟩ := SimplicialMap.exists_isCategoricalEquivalence_quasicategory B
  let : T.Quasicategory := hT
  have hq' : AreEqualizedByLocalization categoricalEquivalences (f ≫ q) (g ≫ q) := by
    change categoricalEquivalences.Q.map (f ≫ q) = categoricalEquivalences.Q.map (g ≫ q)
    simpa only [Functor.map_comp] using congrArg (· ≫ categoricalEquivalences.Q.map q) h
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    (functionSpaceIsoClass_eq_of_localization_eq hq')
  have endpoint (v : coherentIso.{u} _⦋0⦌) : IsCofinal (lift (𝟙 A) (SSet.const v)) :=
    isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _
      (coherentIso.categoricalEquivalence_cylinder_endpoint A v))
  calc
    IsCofinal f ↔ IsCofinal (f ≫ q) := (isCofinal_comp_iff_of_isCategoricalEquivalence f hq).symm
    _ ↔ IsCofinal H := by rw [← h₀, isCofinal_comp_iff (endpoint coherentIso.x₀)]
    _ ↔ IsCofinal (g ≫ q) := by rw [← h₁, isCofinal_comp_iff (endpoint coherentIso.x₁)]
    _ ↔ IsCofinal g := isCofinal_comp_iff_of_isCategoricalEquivalence g hq

end HigherToposTheory
