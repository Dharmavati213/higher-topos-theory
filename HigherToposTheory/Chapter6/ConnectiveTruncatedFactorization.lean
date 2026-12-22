module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
public import HigherToposTheory.Chapter6.MonomorphismImages
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Morphisms connective by mapping spaces

stub
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
private theorem exists_edge_ofEq [C.Quasicategory] {a b a' b' : C _⦋0⦌} (e : Edge a b)
    (ha : a = a') (hb : b = b') :
    ∃ e' : Edge a' b', homMk e' = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) ∧
      ∀ n : ℤ, IsTruncatedMorphism n e → IsTruncatedMorphism n e' := by
  subst ha hb
  exact ⟨e, by simp, fun _ h ↦ h⟩

/-- Let `w` be the object of the slice over `y` given by `p : z ⟶ y`. If precomposition with a
morphism `e` from `f : x ⟶ y` to the identity of `y` is an equivalence on mapping spaces into `w`,
then every factorization of `f` through `p` comes from a section of `p`. -/
private theorem exists_section {x y z : C _⦋0⦌} {f : Edge x y} {p : Edge z y}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    (he : IsIso (nativePrecomposition (overcategoryVertex p) (SSet.yonedaEquiv.symm e.edge)))
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk z) (hg : g ≫ homMk p = homMk f) :
    ∃ s : Edge y z, homMk s ≫ homMk p = 𝟙 _ ∧ homMk f ≫ homMk s = g ∧
      ∀ n : ℤ, -2 ≤ n → IsTruncatedMorphism n p → IsTruncatedMorphism n s := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨k, rfl⟩ := exists_sourceHom_eq g hg
  obtain ⟨v, hv⟩ := exists_homMk_comp_eq_of_isIso_nativePrecomposition e he k
  obtain ⟨v, rfl⟩ := exists_edge_of_homotopyCategory_hom v
  change Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex p) at v
  replace hv : homMk e ≫ homMk v = k := hv
  obtain ⟨s, hs', hs''⟩ := exists_edge_ofEq (v.map π)
    (simplicialOvercategoryProjection_overcategoryVertex _)
    (simplicialOvercategoryProjection_overcategoryVertex _)
  have hs : homMk s = sourceHom (homMk v) := by
    rw [hs', sourceHom, overHomotopyFunctor_map_homMk]
    simp only [overIso, eqToIso.inv, eqToIso.hom, Over.comp_left, Over.eqToHom_left]
    rfl
  have hef : sourceHom (homMk e) = homMk f := by
    have := sourceHom_comp_homMk (homMk e)
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at this
  refine ⟨s, ?_, ?_, fun n hn hp ↦ ?_⟩
  · rw [hs, sourceHom_comp_homMk, HomotopyCategory.homMk_id]
  · rw [hs, ← hef, ← sourceHom_comp, hv]
  · have hfin := (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_overcategoryVertex_id y)
    have hv' : IsTruncatedMorphism n v := (isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n p).1 hp) v).1 (hfin.mono hn)
    exact hs'' n (((isRightFibration_simplicialOvercategoryProjection
      _).isTruncatedMorphism_map_iff n v).1 hv')

namespace ConnectivityAmbient

/-- A morphism `f : x ⟶ y` with a factorization `f = p ∘ g` into an `(n + 1)`-connective morphism `g`
and an `n`-truncated morphism `p` is `(n + 1)`-connective, if the object `p` of the slice over `y`
satisfies the mapping space condition of HTT Proposition 6.5.1.14 for `f`. -/
theorem isNConnective_of_factorization (hC : ConnectivityAmbient C) {n : ℤ} (hn : -2 ≤ n)
    {x y z : C _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {f : Edge x y} {g : Edge x z} {p : Edge z y} (hgp : homMk g ≫ homMk p = homMk f)
    (hg : IsNConnective (connectivityDegree (n + 1)) g) (hp : IsTruncatedMorphism n p)
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    (he : IsIso (nativePrecomposition (overcategoryVertex p) (SSet.yonedaEquiv.symm e.edge))) :
    IsNConnective (connectivityDegree (n + 1)) f := by
  -- The truncated part `p` has a section `s` with `s ∘ f = g`.
  obtain ⟨s, hsp, hfs, hs⟩ := exists_section e he (homMk g) hgp
  -- The section is `n`-truncated, so it has a section by the orthogonality with `g`.
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e', -⟩ := exists_edge_overcategoryVertex (f := g) (g := Edge.id z) (h := g) (by
    rw [HomotopyCategory.homMk_id, Category.comp_id])
  obtain ⟨d, hds, -, -⟩ := exists_section e' (hC.isIso_nativePrecomposition_overcategoryVertex hg e'
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n s).1 (hs n hn hp))) (homMk f) hfs
  have hdp : homMk d = homMk p := by
    rw [← Category.comp_id (homMk d), ← hsp, ← Category.assoc, hds, Category.id_comp]
  let i : HomotopyCategory.mk y ≅ HomotopyCategory.mk z := ⟨homMk s, homMk p, hsp, hdp ▸ hds⟩
  refine (isNConnective_iff_of_commSq (Iso.refl _) i ?_ _).2 hg
  exact hfs.trans (Category.id_comp _).symm

end ConnectivityAmbient

end

end HigherToposTheory
