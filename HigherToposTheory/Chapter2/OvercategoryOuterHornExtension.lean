module

public import HigherToposTheory.Chapter2.FirstOuterHornEquivalences
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.InitialObjects

import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# Reflecting the initial edge and filling the source outer horn

A cone over a standard boundary is a first outer horn. If the edge from the
apex to the first vertex becomes an equivalence after applying a categorical
equivalence, the horn fills in the source quasicategory. This proves the
source outer-horn filling step in [HTT Lemma 2.4.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154),
April 9, 2017 edition, printed p. 136.
-/

public section

open CategoryTheory SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (boundaryFirstVertex prefixPointJoinBoundaryIso
  prefixPointJoinBoundaryIso_hom_ι prefixPointJoinStdIso prefixPointJoinStdIso_map_initialVertex
  prefixPointJoinStdIso_base prefixPointJoinStdIso_point simplicialJoinStd_hom_ext
  simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr)

/-- The edge from the cone apex to vertex zero of the base boundary. -/
@[expose] noncomputable def boundaryConeInitialEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin
      (Δ[0] : SSet.{u}) ∂Δ[0 + n + 1] :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + n)))

/-- The boundary cone comparison sends its initial edge to the actual first
edge of the outer horn. -/
theorem boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso (n : ℕ) :
    boundaryConeInitialEdge.{u} n ≫ (prefixPointJoinBoundaryIso (0 + n + 1)).hom =
      firstOuterHornInitialEdge n := by
  let v := SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + n))
  have hv : v ≫ (boundary (0 + n + 1)).ι =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ 0) := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + n)) ≫
      (boundary (0 + n + 1)).ι) = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
    rfl
  apply (cancel_mono (horn (0 + n + 2) 0).ι).1
  change ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v) ≫
    (prefixPointJoinBoundaryIso (0 + n + 1)).hom) ≫ (horn (0 + n + 2) 0).ι = _
  simp only [Category.assoc]
  rw [firstOuterHornInitialEdge_ι, prefixPointJoinBoundaryIso_hom_ι, ← Category.assoc
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ v)),
    ← Functor.map_comp, prod_comp, Category.id_comp, hv, prefixPointJoinStdIso_map_initialVertex]
  have hpoint : (prefixPointJoinStdIso.{u} 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom := by
    apply simplicialJoinStd_hom_ext
    · rw [prefixPointJoinStdIso_point, simplicialJoinStdIso_zero_zero_inl]
      exact congrArg stdSimplex.map (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)
    · rw [prefixPointJoinStdIso_base, simplicialJoinStdIso_zero_zero_inr]
  rw [hpoint, Iso.inv_hom_id_assoc]

/-- A cone over a standard boundary extends across the whole simplex if the
image of its apex-to-first-vertex edge admits both inverse triangles. The map
on the original cone is retained by literal equality. -/
theorem exists_overcategoryJoin_extension_of_image_initialEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (n : ℕ) (p : C ⟶ D)
    (hp : SimplicialMap.IsCategoricalEquivalence p)
    (a : simplicialJoin (Δ[0] : SSet.{u}) ∂Δ[0 + n + 1] ⟶ C)
    (ha : Nonempty (Edge.mk' (SSet.yonedaEquiv (boundaryConeInitialEdge n ≫ a ≫ p))).InvStruct) :
    ∃ f : simplicialJoin (Δ[0] : SSet.{u}) Δ[0 + n + 1] ⟶ C,
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary (0 + n + 1)).ι) ≫ f = a := by
  let k := (boundary (0 + n + 1)).ι
  let e := prefixPointJoinBoundaryIso.{u} (0 + n + 1)
  let s := prefixPointJoinStdIso.{u} (0 + n + 1)
  let a' : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) ∂Δ[0 + n + 1] ⟶ C := a
  let b := e.inv ≫ a'
  have hEdge : firstOuterHornInitialEdge n ≫ b = boundaryConeInitialEdge n ≫ a' := by
    rw [← boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso]
    change (boundaryConeInitialEdge n ≫ e.hom) ≫ e.inv ≫ a' = boundaryConeInitialEdge n ≫ a'
    rw [Category.assoc, e.hom_inv_id_assoc]
  let c := Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ b))
  let : (mapHomotopyCategory p).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hp.categoricalEquivalences
  have himage : IsIso ((mapHomotopyCategory p).map (HomotopyCategory.homMk c)) := by
    rw [mapHomotopyCategory_map_homMk]
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    have hc : (Edge.mk' (SSet.yonedaEquiv (boundaryConeInitialEdge n ≫ a' ≫ p))).edge =
        (c.map p).edge := by
      change SSet.yonedaEquiv (boundaryConeInitialEdge n ≫ a' ≫ p) =
        p.app _ (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ b))
      rw [← Category.assoc, ← hEdge, SSet.yonedaEquiv_comp]
    exact ⟨ha.some.ofEq hc⟩
  let : IsIso (HomotopyCategory.homMk c) :=
    isIso_of_reflects_iso (HomotopyCategory.homMk c) (mapHomotopyCategory p)
  obtain ⟨g, hg⟩ := exists_firstOuterHornExtension_of_equivalence n b
    (inferInstanceAs (IsIso (HomotopyCategory.homMk c)))
  refine ⟨s.hom ≫ g, ?_⟩
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ k) ≫
    (prefixPointJoinStdIso (0 + n + 1)).hom ≫ g = a'
  rw [← Category.assoc, ← prefixPointJoinBoundaryIso_hom_ι, Category.assoc, hg]
  exact e.hom_inv_id_assoc a'

end HigherToposTheory
