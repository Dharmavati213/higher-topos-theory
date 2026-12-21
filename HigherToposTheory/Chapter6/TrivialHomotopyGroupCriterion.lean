module

public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import all HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import all LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# Trivial homotopy groups from factorizations through the base point

Let `x` be an object of a quasicategory `C` and let `ev : x ^ Sⁿ → x` be the evaluation at the
base point of a sphere cotensor. By
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)
(April 9, 2017, printed p. 658) the homotopy group of `x` in degree `n` is trivial when the
`0`-truncation of `ev` in the slice `C/x` is a final object. This file gives a criterion that only
involves homotopy classes of maps: it suffices that every map from `ev` to a `0`-truncated object of
`C/x` factors through the map from `ev` to the identity of `x`. Maps out of the identity are then
determined by their composite with that map, because the constant spheres give a section of `ev`.

## Main results

- `hasTrivialHomotopyGroup_of_forall_exists_comp_eq`: the criterion.
- `isLocalizationMorphism_zero_of_bijective`: an edge `a → b` to a `0`-truncated object exhibits
  `b` as a `0`-truncation of `a` as soon as it induces bijections on homotopy classes of maps into
  `0`-truncated objects. Mapping spaces into `0`-truncated objects are discrete, so this is the
  condition of HTT Definition 5.2.7.6 for `0`-truncated objects.
- `isIso_map_of_bijective_mapπ₀`: a map of `0`-truncated Kan complexes which is bijective on path
  components is an isomorphism in the homotopy category of spaces.
- `isFinal_overcategoryVertex_id`: the identity is a final object of the slice.

The converse of the criterion is `HasTrivialHomotopyGroup.bijective_sphereEvaluation_comp` for
quasicategories with pullbacks and a final object.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- A map of `0`-truncated Kan complexes which is bijective on path components becomes an
isomorphism in the homotopy category of spaces. -/
theorem isIso_map_of_bijective_mapπ₀ {K L : SSet.{u}} [K.KanComplex] [L.KanComplex]
    (hK : IsHomotopyTruncated 0 K) (hL : IsHomotopyTruncated 0 L) {m : K ⟶ L}
    (hm : Function.Bijective (mapπ₀ m)) : IsIso ((Q).map m) := by
  have label (X : SSet.{u}) [X.KanComplex] (hX : IsHomotopyTruncated 0 X) :
      IsIso ((Q).map (componentLabel X)) :=
    Localization.inverts Q simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (isHomotopyTruncated_zero_iff_componentLabel.1 hX))
  let e : π₀ K ≅ π₀ L := (Equiv.ofBijective _ hm).toIso
  have nat : m ≫ componentLabel L =
      componentLabel K ≫ ((Functor.const SimplexCategoryᵒᵖ).mapIso e).hom := by
    ext n σ
    change π₀.mk (L.map (⦋0⦌.const n.unop 0).op (m.app n σ)) =
      mapπ₀ m (π₀.mk (K.map (⦋0⦌.const n.unop 0).op σ))
    rw [mapπ₀_mk]
    exact congrArg π₀.mk (ConcreteCategory.congr_hom (m.naturality (⦋0⦌.const n.unop 0).op) σ).symm
  have := label K hK
  have := label L hL
  have h : IsIso ((Q).map m ≫ (Q).map (componentLabel L)) := by
    rw [← Functor.map_comp, nat, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Q).map (componentLabel L))

/-- Points of a localized simplicial set are its path components. -/
private def unitPointComponentsEquiv (X : SSet.{u}) : π₀ X ≃ (𝟙_ H ⟶ (Q).obj X) :=
  (localizedSimplexEquiv Q ⦋0⦌ X).trans (simplicialGeometricUnitPointEquiv X)

private theorem unitPointComponentsEquiv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    unitPointComponentsEquiv Y (mapπ₀ f c) = unitPointComponentsEquiv X c ≫ (Q).map f := by
  simp only [unitPointComponentsEquiv, Equiv.trans_apply, localizedSimplexEquiv_naturality,
    unitPointEquiv_postcomp]

private theorem bijective_comp_iff_of_iso {A B A' B' : H} (f : A ⟶ B) (f' : A' ⟶ B')
    (i : A ≅ A') (j : B ≅ B') (w : f ≫ j.hom = i.hom ≫ f') :
    Function.Bijective (fun p : 𝟙_ H ⟶ A ↦ p ≫ f) ↔
      Function.Bijective (fun p : 𝟙_ H ⟶ A' ↦ p ≫ f') := by
  have heq : (fun p : 𝟙_ H ⟶ A ↦ p ≫ f) =
      (fun q ↦ q ≫ j.inv) ∘ (fun p : 𝟙_ H ⟶ A' ↦ p ≫ f') ∘ (fun p ↦ p ≫ i.hom) := by
    funext p
    simp only [Function.comp_apply, Category.assoc, ← w, Iso.hom_inv_id, Category.comp_id]
  let ei : (𝟙_ H ⟶ A) ≃ (𝟙_ H ⟶ A') := (Iso.homCongr (Iso.refl _) i)
  let ej : (𝟙_ H ⟶ B') ≃ (𝟙_ H ⟶ B) := (Iso.homCongr (Iso.refl _) j.symm)
  have hi : (fun p ↦ p ≫ i.hom) = ei := by
    funext p; simp [ei, Iso.homCongr_apply]
  have hj : (fun q ↦ q ≫ j.inv) = ej := by
    funext p; simp [ej, Iso.homCongr_apply]
  rw [heq, hi, hj]
  exact ⟨fun h ↦ (ej.bijective.of_comp_iff' _).1 ((ei.bijective.of_comp_iff _).1 h),
    fun h ↦ ej.bijective.comp (h.comp ei.bijective)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `e : a ⟶ b` be an edge of a quasicategory and `z` a `0`-truncated object. If composition
with `e` is a bijection on homotopy classes of maps into `z`, then it is an equivalence of mapping
spaces into `z`. -/
private theorem isIso_homotopyHomPrecompose_of_bijective {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) {z : C _⦋0⦌} (hz : IsTruncatedObject 0 z)
    (h : Function.Bijective
      fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z)) := by
  -- Composition with `e` on the homs of the underlying category of the enrichment.
  let conj (x : C _⦋0⦌) : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk z) ≃
      (eVertex C x ⟶ eVertex C z) :=
    (hoToForgetEnrichmentFF C).homEquiv.trans
      (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x)) (eqToIso (hoToForgetEnrichment_obj z)))
  have hconj (s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z) :
      conj a (homMk e ≫ s) = eEdge e ≫ conj b s := by
    rw [eEdge_eq]
    simp [conj, Functor.FullyFaithful.homEquiv]
  have hE : Function.Bijective fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k := by
    have heq : (fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k) =
        conj a ∘ (fun s ↦ homMk e ≫ s) ∘ (conj b).symm := by
      funext k
      simp only [Function.comp_apply, hconj, Equiv.apply_symm_apply]
    rw [heq]
    exact (conj a).bijective.comp (h.comp (conj b).symm.bijective)
  -- Composition with the enriched precomposition on points.
  let φ := homotopyHomPrecompose (homotopyEnrichmentEdge e)
    (SimplicialMap.homotopyEnrichmentVertex C z)
  have hφ : Function.Bijective fun p : 𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex C b ⟶[H]
      SimplicialMap.homotopyEnrichmentVertex C z) ↦ p ≫ φ := by
    have heq : (fun p : 𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex C b ⟶[H]
        SimplicialMap.homotopyEnrichmentVertex C z) ↦ p ≫ φ) =
          (eHomEquiv H) ∘ (fun k ↦ eEdge e ≫ k) ∘ (eHomEquiv H).symm := by
      funext p
      simp only [Function.comp_apply]
      rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp, Equiv.apply_symm_apply]
      rfl
    rw [heq]
    exact (eHomEquiv H).bijective.comp (hE.comp (eHomEquiv H).symm.bijective)
  -- Pass to the opposite quasicategory, where precomposition is an actual simplicial map.
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let z' := SSet.opObjEquiv.symm z
  let m := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose z' (opEdge e)
  have hpost := rightMappingSpaceHomotopyIso_postcompose z' (opEdge e)
  have k := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at k
  have w : (Q).map m ≫ ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso a z).hom =
      ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso b z).hom ≫ φ := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hpost, k]
  have hm : Function.Bijective (mapπ₀ m) := by
    have h₁ := (bijective_comp_iff_of_iso _ _ _ _ w).2 hφ
    have heq : mapπ₀ m = (unitPointComponentsEquiv _).symm ∘ (fun p ↦ p ≫ (Q).map m) ∘
        unitPointComponentsEquiv _ := by
      funext c
      simp only [Function.comp_apply, ← unitPointComponentsEquiv_naturality, Equiv.symm_apply_apply]
    rw [heq]
    exact (unitPointComponentsEquiv _).symm.bijective.comp
      (h₁.comp (unitPointComponentsEquiv _).bijective)
  have htrunc (x : C _⦋0⦌) : IsHomotopyTruncated 0
      (LeanFormalizations.Quasicategories.rightMappingSpace z' (SSet.opObjEquiv.symm x)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso (X := C.op) _ _).hom)
        0).1 ((isHomotopyTruncated_rightMappingSpace_op_iff x z 0).2 (hz x))
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z'
    (SSet.opObjEquiv.symm b)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z'
    (SSet.opObjEquiv.symm a)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have := isIso_map_of_bijective_mapπ₀ (htrunc b) (htrunc a) hm
  let i := (rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso b z
  have : IsIso (i.hom ≫ φ) := by
    rw [← w]
    infer_instance
  exact IsIso.of_isIso_comp_left i.hom φ

/-- **Localization at `0`-truncated objects from homotopy classes.** Let `e : a ⟶ b` be an edge of a
quasicategory with `b` a `0`-truncated object. If for every `0`-truncated object `z` composition
with `e` is a bijection from the homotopy classes of maps `b ⟶ z` to those of maps `a ⟶ z`, then
`e` exhibits `b` as a `0`-truncation of `a`. -/
theorem isLocalizationMorphism_zero_of_bijective {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (hb : IsTruncatedObject 0 b)
    (h : ∀ z : C _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
      fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) :
    IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm e.edge) :=
  (isLocalizationMorphism_iff_isIso_precompose_edge _ e).2
    ⟨hb, fun z hz ↦ isIso_homotopyHomPrecompose_of_bijective e hz (h z hz)⟩

/-- The identity of `x` is a final object of the slice over `x`. -/
theorem isFinal_overcategoryVertex_id {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id x)) := by
  have hid : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have h : sharedOvercategoryVertex (Edge.id x) =
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity x := by
    rw [sharedOvercategoryVertex, LeanFormalizations.Quasicategories.pointOvercategoryIdentity]
    congr 2
    rw [hid, SSet.comp_const]
  rw [overcategoryVertex, h]
  exact (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity x).map_iso
    (simplicialOvercategoryIsoShared _).symm

/-- **Trivial homotopy groups from factorizations through the base point.** Let `x` be an object
of a quasicategory and let `ev : a ⟶ x` be the evaluation at the base point of a cotensor
`a = x ^ Sⁿ`, given by a limit cone `q`. Suppose that, in the slice over `x`, every map from `ev` to
a `0`-truncated object factors through the map from `ev` to the identity of `x`. Then the homotopy
group of `x` in degree `n` is trivial: the identity of `x` is a `0`-truncation of `ev`. -/
theorem hasTrivialHomotopyGroup_of_forall_exists_comp_eq {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    (h : ∀ z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      IsTruncatedObject 0 z →
        ∀ ψ : HomotopyCategory.mk (overcategoryVertex ev) ⟶ HomotopyCategory.mk z,
          ∃ χ : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶ HomotopyCategory.mk z,
            ∀ u : HomotopyCategory.mk (overcategoryVertex ev) ⟶
              HomotopyCategory.mk (overcategoryVertex (Edge.id x)), u ≫ χ = ψ) :
    HasTrivialHomotopyGroup x n := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hfin := isFinal_overcategoryVertex_id x
  have ht : IsTruncatedObject (-2) (overcategoryVertex (Edge.id x)) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2 hfin
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨u, hu₁, hu₀⟩ := hfin.exists_hom (overcategoryVertex ev)
  let u' : Edge (overcategoryVertex ev) (overcategoryVertex (Edge.id x)) := Edge.mk u hu₁ hu₀
  -- The constant spheres give a map from the identity of `x` to `ev`.
  obtain ⟨k⟩ := nonempty_evaluation_hom (ev := Edge.id x) (SSet.comp_const _ x) hq hlim (by
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]) hev
  have hk : k ≫ homMk u' = 𝟙 _ := hterm.hom_ext _ _
  refine ⟨q, hq, hlim, a, ev, hev, _, ht, u', isLocalizationMorphism_zero_of_bijective u'
    (ht.mono (by norm_num)) fun z hz ↦ ⟨fun χ χ' hχ ↦ ?_, fun ψ ↦ ?_⟩⟩
  · dsimp only at hχ
    rw [← Category.id_comp χ, ← hk, Category.assoc, hχ, reassoc_of% hk]
  · obtain ⟨χ, hχ⟩ := h z hz ψ
    exact ⟨χ, hχ _⟩

end

end HigherToposTheory
