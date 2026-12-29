module

public import HigherToposTheory.Chapter2.SliceEquivalences
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# The essential image of postcomposition on overcategories

A cone in the target of a categorical equivalence can be connected to the image
of a source cone by an equivalence in the slice, with the two cone maps as its
literal endpoints. This constructs the joined boundary data in the first part of
[HTT Lemma 2.4.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154),
April 9, 2017 edition, printed p. 136.
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (exists_coherentIso_of_isomorphic_vertices)

/-- A prescribed target cone is joined to the image of a source cone by an
edge whose free factor admits both inverse triangles. The cone extends the
original diagram, and the joined family has both specified endpoint maps. -/
theorem exists_overcategoryJoin_equivalence_to_postcomp {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (d : K ⟶ C) (p : C ⟶ D)
    (hp : SimplicialMap.IsCategoricalEquivalence p)
    (h : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D)
    (hh : simplicialJoinInr Δ[0] K ≫ h = d ≫ p) :
    ∃ (a : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
      (b : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ D),
      simplicialJoinInr Δ[0] K ≫ a = d ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ b = h ∧
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ b = a ≫ p ∧
      Nonempty (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ b))).InvStruct := by
  let F := simplicialOvercategoryPostcomp d p
  let π := simplicialOvercategoryProjection (d ≫ p)
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : (simplicialOvercategory (d ≫ p)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (mapHomotopyCategory F).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categoricalEquivalences_simplicialOvercategoryPostcomp d p hp.categoricalEquivalences)
  let h₀ := (simplicialOvercategoryHomEquiv (d ≫ p) Δ[0]).symm ⟨h, hh⟩
  obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F)
    (HomotopyCategory.mk (SSet.yonedaEquiv h₀))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_coherentIso_of_isomorphic_vertices
    (x := SSet.yonedaEquiv h₀) (y := F.app (op ⦋0⦌) x) e.symm
  let a₀ := SSet.yonedaEquiv.symm x
  let t := SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ J
  have ht : SSet.yonedaEquiv t = (coherentIso.hom.map J).edge := by
    dsimp only [t]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have ht₀ : stdSimplex.δ (1 : Fin 2) ≫ t = h₀ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, ht, (coherentIso.hom.map J).src_eq, hJ₀]
  have ht₁ : stdSimplex.δ (0 : Fin 2) ≫ t = a₀ ≫ F := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, ht, (coherentIso.hom.map J).tgt_eq, hJ₁,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let a := simplicialOvercategoryHomEquiv d Δ[0] a₀
  let b := (simplicialOvercategoryHomEquiv (d ≫ p) Δ[1] t).val
  refine ⟨a.val, b, a.property, ?_, ?_, ?_⟩
  · rw [← simplicialOvercategoryHomEquiv_naturality, ht₀]
    dsimp only [h₀]
    rw [Equiv.apply_symm_apply]
  · rw [← simplicialOvercategoryHomEquiv_naturality, ht₁, simplicialOvercategoryHomEquiv_postcomp]
  · have hfree : t ≫ π = simplicialJoinInl Δ[1] K ≫ b :=
      simplicialOvercategoryProjection_homEquiv (d ≫ p) t
    have he : (coherentIso.hom.map (J ≫ π)).edge =
        (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ b))).edge := by
      change _ = SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ b)
      rw [← hfree]
      dsimp only [t]
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    exact ⟨(coherentIso.invStructHom.map (J ≫ π)).ofEq he⟩

end HigherToposTheory
