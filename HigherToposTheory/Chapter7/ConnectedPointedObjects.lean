module

public import HigherToposTheory.Chapter6.CechNerveFunctor
public import HigherToposTheory.Chapter6.TruncationConnectivityDescent
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
public import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.LeftExactLocalizations.VerticalPullbackPrism
import all HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.SuffixPointJoinHorn
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.CechNerveFunctor
import all HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter6.DiagonalConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Connected pointed objects, diagonal pullback squares, and HTT Lemma 7.2.2.11(1)

This module establishes the object-level connectivity and truncation characterizations for pointed
objects in a quasicategory satisfying `ConnectivityAmbient` (in particular, in any ∞-topos), and
proves **HTT Lemma 7.2.2.11(1)**
([HTT p. 745](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=745), printed p. 727):

- `IsNConnectiveObject`, `IsConnectedObject`, `connectedPointedObjects` (`X₀ ⊆ Fun(Δ¹, X)`).
- `ConnectivityAmbient.exists_unified_diagonal`: for any morphism `p : x ⟶ y`, a single diagonal
  edge `δ : x ⟶ x ×_y x` witnessing both HTT Lemma 5.5.6.15 (`isTruncatedMorphism_iff_diagonal`)
  and HTT Proposition 6.5.1.18 (`ConnectivityAmbient.isNConnective_succ_iff`).
- `ConnectivityAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject`: a pointed object
  `g : t ⟶ x` (`t` final) is an effective epimorphism if and only if `x` is connected.
- `ConnectivityAmbient.isTruncatedObject_succ_iff_pointed` and
  `ConnectivityAmbient.isNConnectiveObject_succ_iff_pointed`: for a pointed effective epimorphism
  `g : t ⟶ x` (`t` final), `x` is `(m + 1)`-truncated (resp. `(m + 1)`-connective) if and only if
  `g` is `m`-truncated (resp. `m`-connective).
- `IsTruncatedObject.of_productSquare` and `ConnectivityAmbient.isNConnectiveObject_of_productSquare_pointed`:
  binary products preserve `k`-truncated objects and pointed `m`-connective objects.
- **HTT Lemma 7.2.2.11(1)**: `cechUnderlyingGroupoid` restricts unconditionally to a categorical
  equivalence `connectedPointedObjects C ⟶ effectiveGroupObjects C`, and under effectiveness of
  groupoid objects (`∀ U, IsGroupoidObject U → IsEffectiveGroupoid U`) to a categorical equivalence
  `connectedPointedObjects C ⟶ groupObjects C`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint leftCylinderEndpoint
  exists_edge_of_homotopyCategory_hom simplicialJoin simplicialJoinInl simplicialJoinInr
  simplicialJoinBifunctor simplicialJoinStdIso simplicialJoinInl_naturality
  simplicialJoinInr_naturality simplicialJoinAssociator
  rightMappingSpace rightMappingSpace_kanComplex)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Connectivity of objects and connected pointed objects -/

/-- An object `x` of a quasicategory `C` is `n`-connective if a morphism `x ⟶ t` to a final
object `t` is `n`-connective (HTT Definition 6.5.1.10). -/
@[expose] def IsNConnectiveObject {C : SSet.{u}} (n : WithBot (WithTop ℕ)) (x : C _⦋0⦌) : Prop :=
  ∃ (t : C _⦋0⦌) (_ : IsFinal C t) (f : Edge x t), IsNConnective n f

/-- For any chosen final object `t` and edge `f : x ⟶ t`, `x` is `n`-connective iff `f` is
`n`-connective. -/
theorem isNConnectiveObject_iff_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {x t : C _⦋0⦌} (ht : IsFinal C t) (f : Edge x t) (n : WithBot (WithTop ℕ)) :
    IsNConnectiveObject n x ↔ IsNConnective n f := by
  constructor
  · rintro ⟨t', ht', f', hf'⟩
    exact (isNConnective_iff_of_isFinal ht' ht (Iso.refl _) f' f n).1 hf'
  · exact fun hf ↦ ⟨t, ht, f, hf⟩

/-- Connectivity of objects is invariant under isomorphism in the homotopy category. -/
theorem isNConnectiveObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {x x' : C _⦋0⦌} (α : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (n : WithBot (WithTop ℕ)) :
    IsNConnectiveObject n x ↔ IsNConnectiveObject n x' := by
  constructor
  · rintro ⟨t, ht, f, hf⟩
    obtain ⟨f', -⟩ := exists_edge_of_homotopyCategory_hom (α.inv ≫ homMk f)
    exact ⟨t, ht, f', (isNConnective_iff_of_isFinal ht ht α f f' n).1 hf⟩
  · rintro ⟨t, ht, f', hf'⟩
    obtain ⟨f, -⟩ := exists_edge_of_homotopyCategory_hom (α.hom ≫ homMk f')
    exact ⟨t, ht, f, (isNConnective_iff_of_isFinal ht ht α.symm f' f n).1 hf'⟩

private theorem const_app_zero {X C : SSet.{u}} (x : C _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const x : X ⟶ C).app (op ⦋0⦌) v = x := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  exact h

/-- Every equivalence is `n`-connective for every `n : WithBot (WithTop ℕ)` (including `∞`). -/
theorem ConnectivityAmbient.isNConnective_of_isIso {C : SSet.{u}} (hC : ConnectivityAmbient C)
    {x y : C _⦋0⦌} (f : Edge x y) [IsIso (homMk f)] (n : WithBot (WithTop ℕ)) :
    IsNConnective n f := by
  let := hC.quasicategory
  cases n with
  | bot => trivial
  | coe n =>
    refine ⟨isEffectiveEpimorphism_of_isIso f inferInstance, fun k _ ↦ ?_⟩
    let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    let : D.Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y (∂Δ[k + 1] : SSet.{u})
      (SSet.const (overcategoryVertex f))
    obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
    rw [hC.hasTrivialHomotopyGroup_iff hκ hlim]
    have hvFinal : IsFinal D (overcategoryVertex f) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1
        ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) f).1
          ((isTruncatedMorphism_neg_two_iff_isIso f).2 inferInstance))
    have hApexFinal : IsFinal D (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) _ ≫ q)) := by
      rw [← isTruncatedObject_neg_two_iff_isFinal]
      refine hlim.isTruncatedObject (k := -2) fun s ↦ ?_
      have hs : (simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[k + 1] : SSet.{u}) ≫ q).app (op ⦋0⦌) s =
          overcategoryVertex f := by
        rw [hq, const_app_zero]
      rw [hs]
      exact (isTruncatedObject_neg_two_iff_isFinal _).2 hvFinal
    obtain ⟨h1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hvFinal).isTerminal_homotopyCategory
    obtain ⟨h2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hApexFinal).isTerminal_homotopyCategory
    have hiso : IsIso (homMk hκ.apexEdge) := by
      have heq : homMk hκ.apexEdge = (h1.uniqueUpToIso h2).hom := h2.hom_ext _ _
      rw [heq]; infer_instance
    have hisoMap : IsIso (homMk (hκ.apexEdge.map (simplicialOvercategoryProjection _))) := by
      have h := Functor.map_isIso (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _))
        (homMk hκ.apexEdge)
      rwa [mapHomotopyCategory_map_homMk] at h
    exact isEffectiveEpimorphism_of_isIso _ hisoMap

/-- Every final object is `n`-connective for all `n`. -/
theorem ConnectivityAmbient.isNConnectiveObject_of_isFinal {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t : C _⦋0⦌} (ht : IsFinal C t) (n : WithBot (WithTop ℕ)) :
    IsNConnectiveObject n t := by
  let := hC.quasicategory
  refine ⟨t, ht, Edge.id t, ?_⟩
  have : IsIso (homMk (Edge.id t)) := by rw [HomotopyCategory.homMk_id]; infer_instance
  exact hC.isNConnective_of_isIso (Edge.id t) n

/-- Connectivity of objects is monotone downward in the degree. -/
theorem IsNConnectiveObject.mono {C : SSet.{u}} {m n : WithBot (WithTop ℕ)} (hmn : m ≤ n)
    {x : C _⦋0⦌} (hx : IsNConnectiveObject n x) : IsNConnectiveObject m x := by
  obtain ⟨t, ht, f, hf⟩ := hx
  refine ⟨t, ht, f, ?_⟩
  cases m with
  | bot => trivial
  | coe m =>
    cases n with
    | bot => exact absurd hmn (by simp)
    | coe n =>
      exact ⟨hf.1, fun k hk ↦ hf.2 k (lt_of_lt_of_le hk (WithBot.coe_le_coe.1 hmn))⟩

/-- A `1`-connective object is called **connected** (HTT Definition 6.5.1.10). -/
@[expose] def IsConnectedObject {C : SSet.{u}} (x : C _⦋0⦌) : Prop :=
  IsNConnectiveObject (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x

/-- The object property on `h(Fun(Δ¹, C))` selecting connected pointed objects `1 → X`
(HTT Lemma 7.2.2.11(1)). -/
@[expose] def connectedPointedObjectProperty (C : SSet.{u}) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory := fun v ↦
  IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv v)) ∧
    IsConnectedObject ((arrowEndpoint C 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv v))

/-- The full subcategory `X₀ ⊆ Fun(Δ¹, X)` spanned by the connected pointed objects of `X`
(HTT Lemma 7.2.2.11(1)). -/
@[expose] def connectedPointedObjects (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (connectedPointedObjectProperty C)

/-- Effective epimorphisms are closed under composition in a `ConnectivityAmbient` quasicategory. -/
theorem ConnectivityAmbient.isEffectiveEpimorphism_comp {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (hf : IsEffectiveEpimorphism f) (hg : IsEffectiveEpimorphism g)
    (hcomp : homMk f ≫ homMk g = homMk h) :
    IsEffectiveEpimorphism h := by
  let := hC.quasicategory
  refine hC.isEffectiveEpimorphism_of_injective h fun T hT φ ψ hφψ ↦ ?_
  dsimp only at hφψ
  rw [← hcomp, Category.assoc, Category.assoc] at hφψ
  exact hg.injective_homMk_comp hT (hf.injective_homMk_comp hT hφψ)

/-- A split epimorphism in a `ConnectivityAmbient` quasicategory is an effective epimorphism. -/
theorem ConnectivityAmbient.isEffectiveEpimorphism_of_split {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {x y : C _⦋0⦌} {s : Edge y x} {p : Edge x y}
    (hsp : homMk s ≫ homMk p = 𝟙 (HomotopyCategory.mk y)) :
    IsEffectiveEpimorphism p := by
  let := hC.quasicategory
  refine hC.isEffectiveEpimorphism_of_injective p fun T _ φ ψ hφψ ↦ ?_
  dsimp only at hφψ
  have h := congrArg (homMk s ≫ ·) hφψ
  simpa only [← Category.assoc, hsp, Category.id_comp] using h

/-- Existence of a morphism to a final object in a quasicategory. -/
theorem exists_edge_to_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) (x : C _⦋0⦌) : Nonempty (Edge x t) := by
  obtain ⟨e, h0, h1⟩ := ht.exists_hom x
  exact ⟨Edge.mk e h0 h1⟩

/-- Every morphism `t ⟶ t` on a final object is the identity in the homotopy category. -/
theorem homMk_eq_id_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) (e : Edge t t) : homMk e = 𝟙 (HomotopyCategory.mk t) := by
  obtain ⟨h⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  exact h.hom_ext _ _

/-! ### Section 2: `twoPoints ⋆ Δ⁰ ≅ Λ[2, 2]` and the unified diagonal -/

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinAssociator_inv_naturality_lf {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (g ×ₘ h)) ≫
        (simplicialJoinAssociator X' Y' Z').inv =
      (simplicialJoinAssociator X Y Z).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f g h).symm

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinAssociator_inv_inr_lf (X Y Z : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr X (LeanFormalizations.Quasicategories.simplicialJoin Y Z) ≫ (simplicialJoinAssociator X Y Z).inv =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr X Y ×ₘ 𝟙 Z) := by
  rw [Iso.comp_inv_eq]
  exact (LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z).symm

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinAssociator_inv_inl_lf (X Y Z : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInl X (LeanFormalizations.Quasicategories.simplicialJoin Y Z) ≫ (simplicialJoinAssociator X Y Z).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl X Y ≫ LeanFormalizations.Quasicategories.simplicialJoinInl (LeanFormalizations.Quasicategories.simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq]
  have h1 := LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z
  have h2 := LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 X)
    (LeanFormalizations.Quasicategories.simplicialJoinInl Y Z)
  rw [Category.id_comp] at h2
  have h3 : LeanFormalizations.Quasicategories.simplicialJoinInl X Y ≫
      LeanFormalizations.Quasicategories.simplicialJoinInl _ Z ≫
        (simplicialJoinAssociator X Y Z).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInl X _ := by rw [h1, h2]
  exact h3.symm

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinAssociator_inv_mid_lf (X Y Z : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInl Y Z ≫ LeanFormalizations.Quasicategories.simplicialJoinInr X (LeanFormalizations.Quasicategories.simplicialJoin Y Z) ≫
        (simplicialJoinAssociator X Y Z).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr X Y ≫ LeanFormalizations.Quasicategories.simplicialJoinInl (LeanFormalizations.Quasicategories.simplicialJoin X Y) Z := by
  rw [simplicialJoinAssociator_inv_inr_lf, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinAssociator_inv_inr_inr_lf (X Y Z : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr Y Z ≫ LeanFormalizations.Quasicategories.simplicialJoinInr X (LeanFormalizations.Quasicategories.simplicialJoin Y Z) ≫
        (simplicialJoinAssociator X Y Z).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (LeanFormalizations.Quasicategories.simplicialJoin X Y) Z := by
  rw [simplicialJoinAssociator_inv_inr_lf, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem terminalAugmentation_boundary_mem_range_iff {n : ℕ}
    (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (LeanFormalizations.Quasicategories.terminalAugmentation.{u}.obj (Δ[n + 1] : SSet.{u})).obj K) :
    z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map
        (SSet.boundary.{u} (n + 1)).ι).app K) ↔
      ∃ j : Fin (n + 2),
        z ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map
          (stdSimplex.δ j)).app K) := by
  rcases K with ⟨K⟩
  cases K with
  | star =>
    constructor
    · intro _; exact ⟨0, PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
    · intro _; exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | of K =>
    let z' : (Δ[n + 1] : SSet.{u}).obj (op K) := z
    change z' ∈ (SSet.Subcomplex.range (SSet.boundary.{u} (n + 1)).ι).obj (op K) ↔
      ∃ j : Fin (n + 2), z' ∈ (SSet.Subcomplex.range (stdSimplex.δ j)).obj (op K)
    simp only [Subfunctor.range_ι, SSet.boundary_eq_iSup, stdSimplex.range_δ, Subfunctor.iSup_obj,
      Set.mem_iUnion]

private theorem boundaryOne_join_point_range :
    SSet.Subcomplex.range
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom) = SSet.horn 2 (2 : Fin 3) := by
  have hrange : SSet.Subcomplex.range
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) =
      ⨆ j : Fin 2, SSet.Subcomplex.range
        (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
    ext d z
    obtain ⟨⟨c, p⟩, rfl⟩ := (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv
      (Δ[1] : SSet.{u}) Δ[0] d).surjective z
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
      LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff]
    constructor
    · rintro ⟨h, hp⟩
      rcases (terminalAugmentation_boundary_mem_range_iff (n := 0) _ p.1).1 h with ⟨j, hmem⟩
      exact ⟨j, hmem, hp⟩
    · rintro ⟨j, hmem, hp⟩
      exact ⟨(terminalAugmentation_boundary_mem_range_iff (n := 0) _ p.1).2 ⟨j, hmem⟩, hp⟩
  rw [SSet.Subcomplex.range_comp, hrange, SSet.Subcomplex.image_iSup]
  have hface (j : Fin 2) :
      SSet.Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom) = stdSimplex.face {j.castSucc}ᶜ := by
    rw [LeanFormalizations.Quasicategories.suffixPointJoinStdIso_map_delta (n := 0) j,
      SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top,
      stdSimplex.range_δ]
  simp only [← SSet.Subcomplex.range_comp, hface]
  apply le_antisymm
  · refine iSup_le fun j ↦ SSet.face_le_horn j.castSucc (2 : Fin 3) ?_
    fin_cases j <;> decide
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    fin_cases j
    · exact le_iSup (fun t : Fin 2 ↦ stdSimplex.face.{u} {t.castSucc}ᶜ) 0
    · exact le_iSup (fun t : Fin 2 ↦ stdSimplex.face.{u} {t.castSucc}ᶜ) 1
    · exact (hj rfl).elim

/-- The right cone on `twoPoints` is isomorphic to the cospan horn `Λ[2, 2]`. -/
def twoPointsRightConeIsoHorn22 :
    simplicialJoin (twoPoints : SSet.{u}) (Δ[0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) := by
  let f : simplicialJoin (∂Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[2] :=
    simplicialJoinBifunctor.map ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom
  have : Mono (simplicialJoinBifunctor.map ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  have : Mono f := mono_comp _ _
  let e1 : simplicialJoin (twoPoints : SSet.{u}) (Δ[0] : SSet.{u}) ≅
      simplicialJoin (∂Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.mapIso (twoPointsBoundaryIso.prod (Iso.refl (Δ[0] : SSet.{u})))
  let e2 : simplicialJoin (∂Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≅ (SSet.Subcomplex.range f : SSet.{u}) :=
    asIso (SSet.Subcomplex.toRange f)
  let e3 : (SSet.Subcomplex.range f : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
    SSet.Subcomplex.eqToIso boundaryOne_join_point_range
  exact e1 ≪≫ e2 ≪≫ e3

/-- The two points of `twoPoints` indexed by the cofaces `δ j : Δ⁰ ⟶ ∂Δ¹`. -/
private def twoPointsFacePoint (j : Fin 2) : (Δ[0] : SSet.{u}) ⟶ twoPoints :=
  SSet.Subcomplex.lift (stdSimplex.δ j) (by
    rw [stdSimplex.range_δ]; exact SSet.face_singleton_compl_le_boundary j) ≫
    twoPointsBoundaryIso.inv

private theorem twoPointsFacePoint_comp (j : Fin 2) :
    twoPointsFacePoint.{u} j ≫ twoPointsBoundaryIso.hom ≫ (SSet.boundary.{u} 1).ι =
      stdSimplex.δ j := by
  dsimp only [twoPointsFacePoint]
  rw [Category.assoc, Iso.inv_hom_id_assoc, SSet.Subcomplex.lift_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem twoPointsFacePoint_join_horn22 (j : Fin 2) :
    simplicialJoinBifunctor.map (twoPointsFacePoint.{u} j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        twoPointsRightConeIsoHorn22.hom =
      (simplicialJoinStdIso 0 0).hom ≫
        (if j = 1 then SSet.horn₂₂.ι₀₂ else SSet.horn₂₂.ι₁₂) := by
  let f : simplicialJoin (∂Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[2] :=
    simplicialJoinBifunctor.map ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom
  have hcomp_ι : twoPointsRightConeIsoHorn22.{u}.hom ≫ (SSet.horn 2 (2 : Fin 3)).ι =
      simplicialJoinBifunctor.map (twoPointsBoundaryIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f := by
    dsimp only [twoPointsRightConeIsoHorn22, Iso.trans_hom]
    erw [Category.assoc, Category.assoc]
  apply (cancel_mono (SSet.horn 2 (2 : Fin 3)).ι).1
  erw [Category.assoc, hcomp_ι, ← Category.assoc, ← Functor.map_comp]
  dsimp only [f]
  erw [← Category.assoc, ← Functor.map_comp]
  have hm : ((twoPointsFacePoint.{u} j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (twoPointsBoundaryIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u}) := by
    apply Prod.hom_ext <;> simp [Category.assoc, twoPointsFacePoint_comp]
  change simplicialJoinBifunctor.map
    (((twoPointsFacePoint.{u} j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (twoPointsBoundaryIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      ((SSet.boundary.{u} 1).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (simplicialJoinStdIso 1 0).hom = _
  erw [hm, LeanFormalizations.Quasicategories.suffixPointJoinStdIso_map_delta (n := 0) j, Category.assoc]
  congr 1
  fin_cases j
  · simp
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem twoPointsRightConeIsoHorn22_comp_cospanDiag {C : SSet.{u}}
    {x y : C _⦋0⦌} (p : Edge x y) :
    twoPointsRightConeIsoHorn22.hom ≫ cospanDiag p =
      overcategoryJoinDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
        (SSet.const (overcategoryVertex p) : twoPoints ⟶ _) := by
  apply (cancel_epi twoPointsRightConeIsoHorn22.inv).1
  erw [Iso.inv_hom_id_assoc]
  have hbase (j : Fin 2) :
      (if j = 1 then SSet.horn₂₂.ι₀₂ else SSet.horn₂₂.ι₁₂) ≫
          twoPointsRightConeIsoHorn22.{u}.inv ≫
          overcategoryJoinDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
            (SSet.const (overcategoryVertex p) : twoPoints ⟶ _) =
        SSet.yonedaEquiv.symm p.edge := by
    have h1 : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (twoPointsFacePoint.{u} j ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        (if j = 1 then SSet.horn₂₂.ι₀₂ else SSet.horn₂₂.ι₁₂) ≫
          twoPointsRightConeIsoHorn22.{u}.inv := by
      erw [Iso.eq_comp_inv, Category.assoc, twoPointsFacePoint_join_horn22 j, Iso.inv_hom_id_assoc]
    erw [← Category.assoc, ← h1, Category.assoc, ← overcategoryJoinDiagram_comp, SSet.comp_const]
    have hv : overcategoryJoinDiagram (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
        (SSet.const (overcategoryVertex p) : (Δ[0] : SSet.{u}) ⟶ _) =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm p.edge := by
      have h0 : (SSet.const (overcategoryVertex p) : (Δ[0] : SSet.{u}) ⟶ _) =
          SSet.yonedaEquiv.symm (overcategoryVertex p) := by
        apply SSet.yonedaEquiv.injective; erw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rw [h0, ← simplicialOvercategoryVertexEquiv_overcategoryVertex p,
        simplicialOvercategoryVertexEquiv_apply_val]
      rfl
    erw [hv, Iso.inv_hom_id_assoc]
  apply SSet.horn₂₂.isPushout.hom_ext
  · erw [horn₂₂_ι₀₂_comp_cospanDiag]
    simpa using (hbase 1).symm
  · erw [horn₂₂_ι₁₂_comp_cospanDiag]
    simpa using (hbase 0).symm

private theorem stdSimplex_hom_ext_of_vertices {B : SSet.{u}} {m : ℕ}
    {f g : B ⟶ Δ[m]} (h : ∀ a : B _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply stdSimplex.ext
  intro i
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  have h' := (NatTrans.naturality_apply f v a).symm.trans
    ((h (B.map v a)).trans (NatTrans.naturality_apply g v a))
  exact congrArg (fun z : (Δ[m] : SSet.{u}) _⦋0⦌ ↦ z 0) h'

set_option linter.unusedSimpArgs false in
set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoin_collapse_eq_σ0_lf :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = stdSimplex.σ (0 : Fin 2) := by
  have hcomp_v (v : (Δ[0] : SSet.{u}) ⟶ Δ[2]) :
      v ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      v ≫ stdSimplex.σ (0 : Fin 2) := by
    have hcases : v = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ∨
        v = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ∨
        v = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv v)
      fin_cases k
      · left; apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
        rw [← hk, Equiv.apply_symm_apply]; rfl
      · right; left; apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
        rw [← hk, Equiv.apply_symm_apply]; rfl
      · right; right; apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
        rw [← hk, Equiv.apply_symm_apply]; rfl
    rcases hcases with rfl | rfl | rfl
    · have hv0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv = LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
          CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
        congr 1; ext a : 3; fin_cases a; rfl
      have htl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have htr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simp only [Category.assoc, reassoc_of% hv0, 
        reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
        reassoc_of% simplicialJoinAssociator_inv_inl_lf, reassoc_of% simplicialJoinAssociator_inv_mid_lf,
        reassoc_of% simplicialJoinAssociator_inv_inr_inr_lf, reassoc_of% htl, reassoc_of% htr,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      rw [CosimplicialObject.δ, CosimplicialObject.δ, CosimplicialObject.σ,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext a : 3; fin_cases a; rfl
    · have hv1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
          stdSimplex.δ (1 : Fin 2) ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
          CosimplicialObject.δ, CosimplicialObject.δ, CosimplicialObject.δ,
          ← Functor.map_comp, ← Functor.map_comp]
        congr 1; ext a : 3; fin_cases a; rfl
      have hv1' : stdSimplex.δ (1 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, CosimplicialObject.δ]
        congr 1; ext a : 3; fin_cases a; rfl
      have htl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have htr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simp only [Category.assoc, reassoc_of% hv1, reassoc_of% hv1',
        reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
        reassoc_of% simplicialJoinAssociator_inv_inl_lf, reassoc_of% simplicialJoinAssociator_inv_mid_lf,
        reassoc_of% simplicialJoinAssociator_inv_inr_inr_lf, reassoc_of% htl, reassoc_of% htr,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      rw [CosimplicialObject.δ, CosimplicialObject.δ, CosimplicialObject.σ,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext a : 3; fin_cases a; rfl
    · have hv2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
          stdSimplex.δ (0 : Fin 2) ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
          CosimplicialObject.δ, CosimplicialObject.δ,
          ← Functor.map_comp, ← Functor.map_comp]
        congr 1; ext a : 3; fin_cases a; rfl
      have hv2' : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, CosimplicialObject.δ]
        congr 1; ext a : 3; fin_cases a; rfl
      have htl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
          stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have htr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          stdSimplex.isTerminalObj₀.from (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simp only [Category.assoc, reassoc_of% hv2, reassoc_of% hv2',
        reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
        reassoc_of% LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
        reassoc_of% simplicialJoinAssociator_inv_inl_lf, reassoc_of% simplicialJoinAssociator_inv_mid_lf,
        reassoc_of% simplicialJoinAssociator_inv_inr_inr_lf, reassoc_of% htl, reassoc_of% htr,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      rw [CosimplicialObject.δ, CosimplicialObject.δ, CosimplicialObject.σ,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext a : 3; fin_cases a; rfl
  apply stdSimplex_hom_ext_of_vertices
  intro a
  have h := congrArg SSet.yonedaEquiv (hcomp_v (SSet.yonedaEquiv.symm a))
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h



/-! Book-join forms of the associator identities, typed with the Book join `simplicialJoin`
and the Book associator `joinAssoc`. -/

private theorem joinAssoc_inv_naturality₃ {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) ≫
        (joinAssoc X' Y' Z').inv =
      (joinAssoc X Y Z).inv ≫ simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) :=
  simplicialJoinAssociator_inv_naturality_lf f g h

private theorem joinAssoc_inv_inl (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z :=
  simplicialJoinAssociator_inv_inl_lf X Y Z

private theorem joinAssoc_inv_inr (X Y Z : SSet.{u}) :
    simplicialJoinInr X (simplicialJoin Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) :=
  simplicialJoinAssociator_inv_inr_lf X Y Z

private theorem simplicialJoin_collapse_eq_σ0 :
    (simplicialJoinStdIso.{u} 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      (joinAssoc (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.σ (0 : Fin 2) :=
  simplicialJoin_collapse_eq_σ0_lf

/-- Maps `Δ[1] ⟶ Δ[1] ⊗ Δ[1]` agree once they agree on both vertices. -/
private theorem square_edge_hom_ext {f g : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (h0 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g)
    (h1 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g) : f = g := by
  have hv : ∀ a : (Δ[1] : SSet.{u}) _⦋0⦌,
      SSet.yonedaEquiv.symm a = stdSimplex.δ (0 : Fin 2) ∨
        SSet.yonedaEquiv.symm a = stdSimplex.δ (1 : Fin 2) := by
    intro a
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases k
    · right; apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]; rfl
    · left; apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]; rfl
  have key : ∀ (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1]), f ≫ q = g ≫ q := by
    intro q
    apply stdSimplex_hom_ext_of_vertices
    intro a
    have hfa : (f ≫ q).app (op ⦋0⦌) a = SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ f ≫ q) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hga : (g ≫ q).app (op ⦋0⦌) a = SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ g ≫ q) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hfa, hga]
    rcases hv a with h | h
    · rw [h, reassoc_of% h0]
    · rw [h, reassoc_of% h1]
  exact CartesianMonoidalCategory.hom_ext _ _ (key _) (key _)

private theorem stdIso00_inv_inl :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl, CosimplicialObject.δ]
  congr 1; ext a : 3; fin_cases a; rfl

private theorem stdIso00_inv_inr :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr, CosimplicialObject.δ]
  congr 1; ext a : 3; fin_cases a; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_inv_bot :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        horn22LeftConeIsoSquare.{u}.inv =
      SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  exact bookCospanInSquare_first.symm

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_inv_right :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        horn22LeftConeIsoSquare.{u}.inv =
      SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  exact bookCospanInSquare_second.symm

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_hom_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom =
      stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [show simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom =
    SSet.yonedaEquiv.symm leafComparisonApex from bookCospanApexInSquare]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> (fin_cases k; rfl)

set_option linter.unusedSimpArgs false in
set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_inv_left :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        horn22LeftConeIsoSquare.{u}.inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) := by
  rw [Iso.comp_inv_eq]
  apply square_edge_hom_ext
  · have hb := horn22LeftConeIsoSquare_inv_bot.{u}
    rw [Iso.comp_inv_eq] at hb
    simp only [Category.assoc] at hb ⊢
    rw [reassoc_of% stdIso00_inv_inr, reassoc_of% simplicialJoinInr_naturality, Category.assoc, ← hb]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  · simp only [Category.assoc]
    rw [reassoc_of% stdIso00_inv_inl, reassoc_of% simplicialJoinInl_naturality, Category.id_comp,
      horn22LeftConeIsoSquare_hom_inl]

set_option linter.unusedSimpArgs false in
set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_inv_top :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
        horn22LeftConeIsoSquare.{u}.inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) := by
  rw [Iso.comp_inv_eq]
  apply square_edge_hom_ext
  · have hb := horn22LeftConeIsoSquare_inv_right.{u}
    rw [Iso.comp_inv_eq] at hb
    simp only [Category.assoc] at hb ⊢
    rw [reassoc_of% stdIso00_inv_inr, reassoc_of% simplicialJoinInr_naturality, Category.assoc, ← hb]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
  · simp only [Category.assoc]
    rw [reassoc_of% stdIso00_inv_inl, reassoc_of% simplicialJoinInl_naturality, Category.id_comp,
      horn22LeftConeIsoSquare_hom_inl]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Unified diagonal for a morphism.** In a `ConnectivityAmbient` quasicategory `C`, every edge
`p : x ⟶ y` admits a self-pullback square `R` with projections `π₁, π₂ : x₂ ⟶ x` and a diagonal
edge `δ : x ⟶ x₂` such that:
1. `homMk δ ≫ homMk π₁ = 𝟙` and `homMk δ ≫ homMk π₂ = 𝟙`;
2. `IsTruncatedMorphism k p ↔ IsTruncatedMorphism (k - 1) δ` for all `-1 ≤ k`;
3. `IsNConnective (m + 1) p ↔ IsEffectiveEpimorphism p ∧ IsNConnective m δ` for all `m : ℕ`. -/
theorem ConnectivityAmbient.exists_unified_diagonal {C : SSet.{u}} (hC : ConnectivityAmbient C)
    {x y : C _⦋0⦌} (p : Edge x y) :
    letI := hC.quasicategory
    ∃ (x2 : C _⦋0⦌) (R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (π₁ π₂ : Edge x2 x) (δ : Edge x x2),
      IsPullbackSquare R ∧
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R =
        SSet.yonedaEquiv.symm π₁.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ R =
        SSet.yonedaEquiv.symm π₂.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ R =
        SSet.yonedaEquiv.symm p.edge ∧
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ R =
        SSet.yonedaEquiv.symm p.edge ∧
      homMk δ ≫ homMk π₁ = 𝟙 (HomotopyCategory.mk x) ∧
      homMk δ ≫ homMk π₂ = 𝟙 (HomotopyCategory.mk x) ∧
      (∀ k : ℤ, -1 ≤ k → (IsTruncatedMorphism k p ↔ IsTruncatedMorphism (k - 1) δ)) ∧
      (∀ m : ℕ,
        IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p ↔
          IsEffectiveEpimorphism p ∧ IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) δ) := by
  let := hC.quasicategory
  let D := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints
    (SSet.const (overcategoryVertex p))
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  -- Transport `q` and `κ` across `twoPointsRightConeIsoHorn22` to `Λ[2, 2]`.
  let r0 : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin twoPoints Δ[0]) ⟶ C :=
    overcategoryAmbientCone (SSet.const y) q
  have hr0_lim : IsLimitDiagram r0 := (isLimitDiagram_overcategory_iff _ q).1 hlim
  have hr0_inr : simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ r0 =
      twoPointsRightConeIsoHorn22.hom ≫ cospanDiag p := by
    rw [simplicialJoinInr_overcategoryAmbientCone, hq, twoPointsRightConeIsoHorn22_comp_cospanDiag]
  let eIso := twoPointsRightConeIsoHorn22.{u}
  let r' : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) ≫ r0
  have hr'_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ r' = cospanDiag p := by
    dsimp only [r']
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hr0_inr,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hr'_lim : IsLimitDiagram r' :=
    (isLimitDiagram_iff_of_iso eIso.symm r0).1 hr0_lim
  let vQ : (simplicialOvercategory (cospanDiag p)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (cospanDiag p)).symm ⟨r', hr'_inr⟩
  have hvQ : IsInfinityLimit (cospanDiag p) vQ := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    simpa [vQ] using hr'_lim
  -- Build the edge `eDiag : selfPullbackVertex p ⟶ vQ` from `κ`.
  let κ' : simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ eIso.inv) ≫
      (joinAssoc (Δ[1] : SSet.{u}) twoPoints Δ[0]).inv ≫
      overcategoryJoinDiagram (SSet.const y) κ
  have hκ'_inr : simplicialJoinInr (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ κ' = cospanDiag p := by
    dsimp only [κ']
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      reassoc_of% joinAssoc_inv_inr, ← overcategoryJoinDiagram_comp]
    have hκ_inr : simplicialJoinInr (Δ[1] : SSet.{u}) twoPoints ≫ κ =
        SSet.const (overcategoryVertex p) := by
      have := congrArg (simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints ≫ ·) hκ.source
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, SSet.comp_const] at this
      exact this
    rw [hκ_inr, ← twoPointsRightConeIsoHorn22_comp_cospanDiag, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  let eDiagHom : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (cospanDiag p) :=
    (simplicialOvercategoryHomEquiv (cospanDiag p) Δ[1]).symm ⟨κ', hκ'_inr⟩
  have hκ'_δ0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
      κ' = r' := by
    dsimp only [κ', r', r0, overcategoryAmbientCone]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    have hnat := joinAssoc_inv_naturality₃
      (stdSimplex.δ (0 : Fin 2)) (𝟙 (twoPoints : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
    have hfact : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ eIso.inv) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
            simplicialJoinBifunctor.map (𝟙 (twoPoints : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp,
        show simplicialJoinBifunctor.map (𝟙 (twoPoints : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          𝟙 _ from simplicialJoinBifunctor.map_id _, Category.comp_id]
    rw [hfact, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ _)),
      hnat]
    simp only [Category.assoc]
    rw [← overcategoryJoinDiagram_comp, hκ.target]
  have hκ'_δ1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
      κ' = selfPullbackCone p := by
    have hlhs : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
        κ' = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) ≫
          (joinAssoc (Δ[0] : SSet.{u}) twoPoints Δ[0]).inv ≫
          overcategoryJoinDiagram (SSet.const y)
            (SSet.const (overcategoryVertex p) : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D) := by
      dsimp only [κ']
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
      have hnat := joinAssoc_inv_naturality₃
        (stdSimplex.δ (1 : Fin 2)) (𝟙 (twoPoints : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
      have hfact : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ eIso.inv) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
              simplicialJoinBifunctor.map (𝟙 (twoPoints : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp,
          show simplicialJoinBifunctor.map (𝟙 (twoPoints : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
            𝟙 _ from simplicialJoinBifunctor.map_id _, Category.comp_id]
      rw [hfact, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ _)),
        hnat]
      simp only [Category.assoc]
      rw [← overcategoryJoinDiagram_comp, hκ.source]
    rw [hlhs]
    have htri (j : Fin 2) :
        LeanFormalizations.Quasicategories.cospanConeTriangle
          (if j = 1 then SSet.horn₂₂.ι₀₂ else SSet.horn₂₂.ι₁₂) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) ≫
        (joinAssoc (Δ[0] : SSet.{u}) twoPoints Δ[0]).inv ≫
        overcategoryJoinDiagram (SSet.const y)
          (SSet.const (overcategoryVertex p) : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D) =
        stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge := by
      let ιj : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}) :=
        if j = 1 then SSet.horn₂₂.ι₀₂ else SSet.horn₂₂.ι₁₂
      have hιj : ιj ≫ eIso.inv = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (twoPointsFacePoint.{u} j ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, twoPointsFacePoint_join_horn22 j, Iso.inv_hom_id_assoc]
      have hstep : LeanFormalizations.Quasicategories.cospanConeTriangle ιj ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) =
          (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
              simplicialJoinBifunctor.map (twoPointsFacePoint.{u} j ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
        change ((simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ιj)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv) = _
        rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hιj,
          ← Functor.map_comp, prod_comp, Category.id_comp]
      rw [← Category.assoc]
      change (LeanFormalizations.Quasicategories.cospanConeTriangle ιj ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eIso.inv)) ≫ _ = _
      rw [hstep]
      have hnatA := joinAssoc_inv_naturality₃
        (𝟙 (Δ[0] : SSet.{u})) (twoPointsFacePoint.{u} j) (𝟙 (Δ[0] : SSet.{u}))
      simp only [Category.assoc]
      rw [reassoc_of% hnatA, ← overcategoryJoinDiagram_comp, SSet.comp_const]
      have hconst0 : overcategoryJoinDiagram (SSet.const y)
          (SSet.const (overcategoryVertex p) : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) =
          simplicialJoinBifunctor.map
            (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm p.edge := by
        have hc : (SSet.const (overcategoryVertex p) :
            simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) =
            stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (overcategoryVertex p) :=
          (SSet.comp_const _ _).symm
        rw [hc, overcategoryJoinDiagram_comp]
        congr 1
        have h0 : (SSet.const (overcategoryVertex p) : (Δ[0] : SSet.{u}) ⟶ _) =
            SSet.yonedaEquiv.symm (overcategoryVertex p) := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        rw [h0, ← simplicialOvercategoryVertexEquiv_overcategoryVertex p,
          simplicialOvercategoryVertexEquiv_apply_val]
        rfl
      rw [hconst0]
      have hσ0 := simplicialJoin_collapse_eq_σ0.{u}
      rw [reassoc_of% hσ0]
    apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
    · dsimp only [selfPullbackCone]
      rw [LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc]
      simpa using htri 1
    · dsimp only [selfPullbackCone]
      rw [LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc]
      simpa using htri 0
  have heDiag_val : (simplicialOvercategoryHomEquiv (cospanDiag p) Δ[1] eDiagHom).val = κ' :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv (cospanDiag p) Δ[1]).apply_symm_apply _)
  have heDiag_src : stdSimplex.δ (1 : Fin 2) ≫ eDiagHom =
      SSet.yonedaEquiv.symm (selfPullbackVertex p) := by
    apply (simplicialOvercategoryHomEquiv (cospanDiag p) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, heDiag_val, hκ'_δ1,
      ← simplicialOvercategoryVertexEquiv_apply_val]
    exact (congrArg Subtype.val
      ((simplicialOvercategoryVertexEquiv (cospanDiag p)).apply_symm_apply
        ⟨selfPullbackCone p, simplicialJoinInr_selfPullbackCone p⟩)).symm
  have heDiag_tgt : stdSimplex.δ (0 : Fin 2) ≫ eDiagHom = SSet.yonedaEquiv.symm vQ := by
    apply (simplicialOvercategoryHomEquiv (cospanDiag p) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, heDiag_val, hκ'_δ0,
      ← simplicialOvercategoryVertexEquiv_apply_val]
    exact (congrArg Subtype.val
      ((simplicialOvercategoryVertexEquiv (cospanDiag p)).apply_symm_apply ⟨r', hr'_inr⟩)).symm
  let eDiag : Edge (selfPullbackVertex p) vQ := Edge.mk (SSet.yonedaEquiv eDiagHom)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, heDiag_src, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, heDiag_tgt, Equiv.apply_symm_apply])
  have hδ_eq : (eDiag.map (simplicialOvercategoryProjection (cospanDiag p))).edge =
      (hκ.apexEdge.map π).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      hκ.yonedaEquiv_symm_apexEdge_edge]
    have hlhs : SSet.yonedaEquiv.symm eDiag.edge ≫ simplicialOvercategoryProjection (cospanDiag p) =
        simplicialJoinInl (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ κ' := by
      have h := simplicialOvercategoryProjection_homEquiv (cospanDiag p) eDiagHom
      rw [heDiag_val] at h
      simpa [eDiag] using h
    rw [hlhs]
    dsimp only [κ']
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      joinAssoc_inv_inl, Category.assoc,
      simplicialJoinInl_overcategoryJoinDiagram, ← Category.assoc]
  let R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn22LeftConeIsoSquare.inv ≫ r'
  have hR_pb : IsPullbackSquare R := by
    rw [IsPullbackSquare]
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv ≫ r')
    rw [Iso.hom_inv_id_assoc]
    exact hr'_lim
  have hSq_bot := horn22LeftConeIsoSquare_inv_bot.{u}
  have hSq_right := horn22LeftConeIsoSquare_inv_right.{u}
  have hSq_left := horn22LeftConeIsoSquare_inv_left.{u}
  have hSq_top := horn22LeftConeIsoSquare_inv_top.{u}
  have hR_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ R =
      SSet.yonedaEquiv.symm p.edge := by
    dsimp only [R]; rw [← Category.assoc, hSq_bot, Category.assoc, hr'_inr, horn₂₂_ι₀₂_comp_cospanDiag]
  have hR_right : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ R =
      SSet.yonedaEquiv.symm p.edge := by
    dsimp only [R]; rw [← Category.assoc, hSq_right, Category.assoc, hr'_inr, horn₂₂_ι₁₂_comp_cospanDiag]
  let x2 : C _⦋0⦌ := (simplicialOvercategoryProjection (cospanDiag p)).app (op ⦋0⦌) vQ
  have hx2_eq : SSet.yonedaEquiv.symm x2 = simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ r' := by
    have h := simplicialOvercategoryProjection_homEquiv (cospanDiag p) (SSet.yonedaEquiv.symm vQ)
    have hv : (simplicialOvercategoryHomEquiv (cospanDiag p) Δ[0] (SSet.yonedaEquiv.symm vQ)).val = r' := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val
        ((simplicialOvercategoryVertexEquiv (cospanDiag p)).apply_symm_apply _)
    rw [hv, SSet.yonedaEquiv_symm_zero, SSet.const_comp] at h
    exact (SSet.yonedaEquiv_symm_zero x2).trans h
  have hδ_src : (simplicialOvercategoryProjection (cospanDiag p)).app (op ⦋0⦌)
      (selfPullbackVertex p) = x :=
    selfPullbackVertex_projection p
  let δ : Edge x x2 := (eDiag.map (simplicialOvercategoryProjection (cospanDiag p))).ofEq hδ_src rfl
  let π₁_raw := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R
  let π₂_raw := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ R
  have hπ_src (m : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u})) :
      stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫ r' = SSet.yonedaEquiv.symm x2 := by
    have h1 := stdIso00_inv_inl.{u}
    rw [← Category.assoc, h1, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hx2_eq]
  have hπ_tgt (m : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}))
      (hm : m ≫ cospanDiag p = SSet.yonedaEquiv.symm x) :
      stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫ r' = SSet.yonedaEquiv.symm x := by
    have h0 := stdIso00_inv_inr.{u}
    rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      hr'_inr, hm]
  have hπ₁_eq : π₁_raw = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) ≫ r' := by
    dsimp only [π₁_raw, R]; rw [← Category.assoc, hSq_left, Category.assoc]
  have hπ₂_eq : π₂_raw = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫ r' := by
    dsimp only [π₂_raw, R]; rw [← Category.assoc, hSq_top, Category.assoc]
  let π₁ : Edge x2 x := Edge.mk (SSet.yonedaEquiv π₁_raw)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hπ₁_eq, hπ_src, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hπ₁_eq, hπ_tgt, Equiv.apply_symm_apply]
      rw [Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, p.δ_one_yonedaEquiv_symm])
  let π₂ : Edge x2 x := Edge.mk (SSet.yonedaEquiv π₂_raw)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hπ₂_eq, hπ_src, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hπ₂_eq, hπ_tgt, Equiv.apply_symm_apply]
      rw [Category.assoc, horn₂₂_ι₁₂_comp_cospanDiag, p.δ_one_yonedaEquiv_symm])
  -- Prove `homMk δ ≫ homMk π₁ = 𝟙` and `homMk δ ≫ homMk π₂ = 𝟙` from 2-simplices in `κ'`.
  have hcomp_proj (m : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}))
      (hm : m ≫ cospanDiag p = SSet.yonedaEquiv.symm x)
      (hm_self : (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫ selfPullbackCone p =
        SSet.yonedaEquiv.symm (Edge.id x).edge)
      (πi : Edge x2 x)
      (hπi : SSet.yonedaEquiv.symm πi.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫ r') :
      homMk δ ≫ homMk πi = 𝟙 (HomotopyCategory.mk x) := by
    let τ : (Δ[2] : SSet.{u}) ⟶ C :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ m) ≫ κ'
    have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm δ.edge := by
      have hd2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base 1).symm
      dsimp only [τ]
      rw [← Category.assoc, hd2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      have hlhs : SSet.yonedaEquiv.symm δ.edge =
          simplicialJoinInl (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ κ' := by
        change SSet.yonedaEquiv.symm ((eDiag.map (simplicialOvercategoryProjection (cospanDiag p))).edge) = _
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        have h := simplicialOvercategoryProjection_homEquiv (cospanDiag p) eDiagHom
        rw [heDiag_val] at h
        simpa [eDiag] using h
      exact hlhs.symm
    have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm πi.edge := by
      have hd0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hsuf : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialJoinStdIso.{u} 1 0).hom =
            (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 2).castSucc :=
          LeanFormalizations.Quasicategories.suffixPointJoinStdIso_map_delta.{u} (n := 0) (0 : Fin 2)
        rw [hsuf, Iso.inv_hom_id_assoc]
        rfl
      dsimp only [τ]
      rw [← Category.assoc, hd0, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
      have hcomm : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ m) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      rw [hcomm, Category.assoc, hκ'_δ0, ← hπi]
    have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (Edge.id x).edge := by
      have hd1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hsuf : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialJoinStdIso.{u} 1 0).hom =
            (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 2).castSucc :=
          LeanFormalizations.Quasicategories.suffixPointJoinStdIso_map_delta.{u} (n := 0) (1 : Fin 2)
        rw [hsuf, Iso.inv_hom_id_assoc]
        rfl
      dsimp only [τ]
      rw [← Category.assoc, hd1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
      have hcomm : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ m) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ m) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      rw [hcomm, Category.assoc, hκ'_δ1, hm_self]
    have hcs := HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv τ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ2, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ0, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ1, Equiv.apply_symm_apply]))
    simpa [HomotopyCategory.homMk_id] using hcs
  have hself_leg (ι : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}))
      (hι : LeanFormalizations.Quasicategories.cospanConeTriangle ι ≫ selfPullbackCone p =
        stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm p.edge) :
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ ι)) ≫
        selfPullbackCone p = SSet.yonedaEquiv.symm (Edge.id x).edge := by
    have h1 : (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ ι)) =
        stdSimplex.δ (2 : Fin 3) ≫ LeanFormalizations.Quasicategories.cospanConeTriangle ι := by
      have hct : LeanFormalizations.Quasicategories.cospanConeTriangle ι =
          (simplicialJoinStdIso.{u} 0 1).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι) :=
        rfl
      rw [hct]
      have hd2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        have hn := simplicialJoinStdIso_naturality
          (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
        have hid : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.map_id _
        rw [hid] at hn
        rw [show stdSimplex.δ (1 : Fin 2) = stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) from rfl,
          hn, Iso.inv_hom_id_assoc, CosimplicialObject.δ]
        congr 1; ext a : 3; fin_cases a <;> rfl
      rw [← Category.assoc, hd2, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
    rw [← Category.assoc, h1, Category.assoc, hι, ← Category.assoc]
    have hδ2σ0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [CosimplicialObject.δ, CosimplicialObject.δ, CosimplicialObject.σ, CosimplicialObject.σ,
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext a : 3; fin_cases a <;> rfl
    rw [hδ2σ0, Category.assoc, p.δ_one_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨x2, R, π₁, π₂, δ, hR_pb, ?_, ?_, hR_bot, hR_right, ?_, ?_, ?_, ?_⟩
  · exact (Equiv.symm_apply_apply _ _).symm
  · exact (Equiv.symm_apply_apply _ _).symm
  · exact hcomp_proj (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)
      (by rw [Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, p.δ_one_yonedaEquiv_symm])
      (hself_leg SSet.horn₂₂.ι₀₂ (by
        dsimp only [selfPullbackCone]; exact LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc _ _ _))
      π₁ (by rw [← hπ₁_eq]; exact Equiv.symm_apply_apply _ _)
  · exact hcomp_proj (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)
      (by rw [Category.assoc, horn₂₂_ι₁₂_comp_cospanDiag, p.δ_one_yonedaEquiv_symm])
      (hself_leg SSet.horn₂₂.ι₁₂ (by
        dsimp only [selfPullbackCone]; exact LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc _ _ _))
      π₂ (by rw [← hπ₂_eq]; exact Equiv.symm_apply_apply _ _)
  · intro k hk
    rw [isTruncatedMorphism_iff_diagonal hk p hvQ eDiag]
    exact isTruncatedMorphism_iff_of_edge_eq rfl
  · intro m
    rw [hC.isNConnective_succ_iff hκ hlim m]
    exact and_congr_right fun _ ↦ (isNConnective_iff_of_edge_eq hδ_eq _).symm

/-! ### Section 3: Elementary diagonal pullback square for pointed objects -/

/-- A trivial pullback square with vertical sides `g` and horizontal sides `id`. -/
private theorem isPullbackSquare_const_right {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (g : Edge a b) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm g.edge) :=
  SlicePullback.isPullbackSquare_fst (SSet.yonedaEquiv.symm g.edge)

set_option maxHeartbeats 1600000 in
/-- **Elementary diagonal pullback square for a pointed object.**
Let `g : t ⟶ x` be a pointed object (`t` final) in a `ConnectivityAmbient` quasicategory `C`,
and let `(x₂, R, π₁, π₂, δ)` be a unified diagonal for `p : x ⟶ t`. Then there exist an edge
`i : x ⟶ x₂`, an edge `g' : t ⟶ x` with `homMk g' = homMk g`, and two pullback squares:
1. `S_bot`, exhibiting `i : x ⟶ x₂` as a pullback of `g : t ⟶ x` along `π₁ : x₂ ⟶ x`;
2. `S_top`, exhibiting `g' : t ⟶ x` as a pullback of `δ : x ⟶ x₂` along `i : x ⟶ x₂`. -/
theorem ConnectivityAmbient.exists_pointed_diagonal_pullbackSquare {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x x2 : C _⦋0⦌} (ht : IsFinal C t)
    (g : Edge t x) (p : Edge x t)
    {R : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {π₁ π₂ : Edge x2 x} {δ : Edge x x2}
    (hR : IsPullbackSquare R)
    (hR_π₁ : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R =
      SSet.yonedaEquiv.symm π₁.edge)
    (hR_π₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ R =
      SSet.yonedaEquiv.symm π₂.edge)
    (hR_p1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ R =
      SSet.yonedaEquiv.symm p.edge)
    (hR_p2 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ R =
      SSet.yonedaEquiv.symm p.edge)
    (hδπ₁ : homMk δ ≫ homMk π₁ = 𝟙 (HomotopyCategory.mk x))
    (hδπ₂ : homMk δ ≫ homMk π₂ = 𝟙 (HomotopyCategory.mk x)) :
    ∃ (i : Edge x x2) (g' : Edge t x)
      (S_bot S_top : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      homMk g' = homMk g ∧
      IsPullbackSquare S_bot ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S_bot = SSet.yonedaEquiv.symm i.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S_bot = SSet.yonedaEquiv.symm p.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_bot = SSet.yonedaEquiv.symm π₁.edge ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S_bot = SSet.yonedaEquiv.symm g.edge ∧
      IsPullbackSquare S_top ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S_top = SSet.yonedaEquiv.symm g'.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S_top = SSet.yonedaEquiv.symm g.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_top = SSet.yonedaEquiv.symm i.edge ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S_top = SSet.yonedaEquiv.symm δ.edge := by
  let := hC.quasicategory
  have hconst_id (z : C _⦋0⦌) : (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C) =
      SSet.yonedaEquiv.symm (Edge.id z).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hc : (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.const z := (SSet.comp_const _ _).symm
    rw [hc, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl
  -- Step 1: Paste `O_id := snd ≫ p` (outer) and `R_sw := β ≫ R` (right) along `g ≫ p = id_t`.
  -- The resulting left face `S_bot` is a pullback of `g` along `π₁` with apex `x`!
  let O_id : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    snd (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm p.edge
  have hO_id_pb : IsPullbackSquare O_id := by
    have : O_id = (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        (fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm p.edge) := by
      dsimp only [O_id]; rw [← Category.assoc, braiding_hom_fst]
    rw [this]
    exact (isPullbackSquare_swap _).2 (isPullbackSquare_const_right p)
  let R_sw := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ R
  have hR_sw_pb : IsPullbackSquare R_sw := (isPullbackSquare_swap R).2 hR
  obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨cs2⟩ := compStruct_of_homMk_comp_eq (hTerm.hom_ext (homMk g ≫ homMk p) (homMk (Edge.id t)))
  let T2 : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm cs2.simplex
  have hCol2 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ O_id =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ R_sw := by
    dsimp only [O_id, R_sw]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      snd (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm p.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ R
    rw [← Category.assoc, lift_snd, Category.id_comp, ← Category.assoc, lift_braiding_hom, hR_p2]
  have hT2_0 : stdSimplex.δ (0 : Fin 3) ≫ T2 = SSet.ι₁ ≫ R_sw := by
    dsimp only [T2, R_sw]
    rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, ← Category.assoc,
      LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint]
    exact hR_p1.symm
  have hT2_1 : stdSimplex.δ (1 : Fin 3) ≫ T2 = SSet.ι₁ ≫ O_id := by
    dsimp only [T2, O_id]
    rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, ← Category.assoc, SSet.ι₁_snd, SSet.const_comp]
    have hpt : (SSet.yonedaEquiv.symm p.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
      have h := congrArg SSet.yonedaEquiv p.δ_zero_yonedaEquiv_symm
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h
      exact h
    rw [hpt, hconst_id]
  obtain ⟨Pprism2, hPR2, hPO2, hPT2, hPL2⟩ :=
    exists_pullbackPrism_of_triangle O_id R_sw T2 hR_sw_pb hCol2 hT2_0 hT2_1
  let S_bot : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := leftSquareInclusion ≫ Pprism2
  have hS_bot_pb : IsPullbackSquare S_bot := hPL2.2 hO_id_pb
  have hS_bot_g : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S_bot =
      SSet.yonedaEquiv.symm g.edge := by
    have : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S_bot =
        stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ ≫ Pprism2 := by
      dsimp only [S_bot, leftSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [this, hPT2]; dsimp only [T2]; exact Edge.CompStruct.δ_two_yonedaEquiv_symm cs2
  have hS_bot_π₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_bot =
      SSet.yonedaEquiv.symm π₁.edge := by
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_bot =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ R_sw := by
      rw [← hPR2]; dsimp only [S_bot, leftSquareInclusion, rightSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [this]; dsimp only [R_sw]; rw [← Category.assoc, lift_braiding_hom, hR_π₁]
  have hS_bot_p : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S_bot =
      SSet.yonedaEquiv.symm p.edge := by
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S_bot =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ O_id := by
      rw [← hPO2]; dsimp only [S_bot, leftSquareInclusion, outerSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [this]; dsimp only [O_id]; rw [← Category.assoc, lift_snd, Category.id_comp]
  let i_raw : (Δ[1] : SSet.{u}) ⟶ C :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S_bot
  have hi_src : stdSimplex.δ (1 : Fin 2) ≫ i_raw = SSet.yonedaEquiv.symm x := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    dsimp only [i_raw]; rw [← Category.assoc, h1, Category.assoc, hS_bot_p, p.δ_one_yonedaEquiv_symm]
  have hi_tgt : stdSimplex.δ (0 : Fin 2) ≫ i_raw = SSet.yonedaEquiv.symm x2 := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
    dsimp only [i_raw]; rw [← Category.assoc, h0, Category.assoc, hS_bot_π₁, π₁.δ_one_yonedaEquiv_symm]
  let i : Edge x x2 := Edge.mk (SSet.yonedaEquiv i_raw)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hi_src, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hi_tgt, Equiv.apply_symm_apply])
  have hS_bot_i : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S_bot =
      SSet.yonedaEquiv.symm i.edge := (Equiv.symm_apply_apply _ _).symm
  -- From the top face `SSet.ι₀ ≫ Pprism2`, read off `homMk i ≫ homMk π₂ = 𝟙 (mk x)`!
  have hiπ₂ : homMk i ≫ homMk π₂ = 𝟙 (HomotopyCategory.mk x) := by
    let τ0 : (Δ[2] : SSet.{u}) ⟶ C := SSet.ι₀ ≫ Pprism2
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ τ0 = SSet.yonedaEquiv.symm i.edge := by
      rw [← hS_bot_i]; dsimp only [τ0, S_bot, leftSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ τ0 = SSet.yonedaEquiv.symm π₂.edge := by
      have : stdSimplex.δ (0 : Fin 3) ≫ τ0 =
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R_sw := by
        rw [← hPR2]; dsimp only [τ0, rightSquareInclusion]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      rw [this]; dsimp only [R_sw]; rw [← Category.assoc, lift_braiding_hom, hR_π₂]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ τ0 = SSet.yonedaEquiv.symm (Edge.id x).edge := by
      have : stdSimplex.δ (1 : Fin 3) ≫ τ0 =
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ O_id := by
        rw [← hPO2]; dsimp only [τ0, outerSquareInclusion]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
      rw [this]; dsimp only [O_id]; rw [← Category.assoc, lift_snd, SSet.const_comp]
      have hpx : (SSet.yonedaEquiv.symm p.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
        have h := congrArg SSet.yonedaEquiv p.δ_one_yonedaEquiv_symm
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply] at h
        exact h
      rw [hpx, hconst_id]
    have hcs := HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv τ0)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h2, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply]))
    simpa [HomotopyCategory.homMk_id] using hcs
  -- Step 2: Paste `O' := β ≫ (fst ≫ g)` (outer) and `R' := β ≫ S_bot` (right) along `δ ≫ π₁ = id_x`.
  let O : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm g.edge
  let O' := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ O
  let R' := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ S_bot
  have hO'_pb : IsPullbackSquare O' := (isPullbackSquare_swap O).2 (isPullbackSquare_const_right g)
  have hR'_pb : IsPullbackSquare R' := (isPullbackSquare_swap S_bot).2 hS_bot_pb
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq (hδπ₁.trans (HomotopyCategory.homMk_id x).symm)
  let T : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm cs.simplex
  have hCol' : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ O' =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ R' := by
    have hswap : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    dsimp only [O', R', O]
    rw [reassoc_of% hswap, reassoc_of% hswap, hS_bot_g, lift_fst_assoc, Category.id_comp]
  have hT0' : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ R' := by
    dsimp only [T, R']
    rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, ← Category.assoc,
      LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint]
    exact hS_bot_π₁.symm
  have hT1' : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O' := by
    dsimp only [T, O']
    rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, ← Category.assoc,
      LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint]
    dsimp only [O]
    change SSet.yonedaEquiv.symm (Edge.id x).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm g.edge
    rw [← Category.assoc, lift_fst, SSet.const_comp]
    have hgx : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x := by
      have h := congrArg SSet.yonedaEquiv g.δ_zero_yonedaEquiv_symm
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h
      exact h
    rw [hgx, hconst_id]
  obtain ⟨Pprism, hPR', hPO', hPT', hPL'⟩ :=
    exists_pullbackPrism_of_triangle O' R' T hR'_pb hCol' hT0' hT1'
  let S_top : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := leftSquareInclusion ≫ Pprism
  have hS_top_pb : IsPullbackSquare S_top := hPL'.2 hO'_pb
  have hS_top_δ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S_top =
      SSet.yonedaEquiv.symm δ.edge := by
    have : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S_top =
        stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ ≫ Pprism := by
      dsimp only [S_top, leftSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [this, hPT']; dsimp only [T]; exact Edge.CompStruct.δ_two_yonedaEquiv_symm cs
  have hS_top_i : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_top =
      SSet.yonedaEquiv.symm i.edge := by
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S_top =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ R' := by
      rw [← hPR']; dsimp only [S_top, leftSquareInclusion, rightSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [this]; dsimp only [R']; rw [← Category.assoc, lift_braiding_hom, hS_bot_i]
  have hS_top_g : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S_top =
      SSet.yonedaEquiv.symm g.edge := by
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S_top =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ O' := by
      rw [← hPO']; dsimp only [S_top, leftSquareInclusion, outerSquareInclusion]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    rw [this]; dsimp only [O', O]
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, lift_fst, Category.id_comp]
  let g'_raw : (Δ[1] : SSet.{u}) ⟶ C :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S_top
  have hg'_src : stdSimplex.δ (1 : Fin 2) ≫ g'_raw = SSet.yonedaEquiv.symm t := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    dsimp only [g'_raw]; rw [← Category.assoc, h1, Category.assoc, hS_top_g, g.δ_one_yonedaEquiv_symm]
  have hg'_tgt : stdSimplex.δ (0 : Fin 2) ≫ g'_raw = SSet.yonedaEquiv.symm x := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const]
    dsimp only [g'_raw]; rw [← Category.assoc, h0, Category.assoc, hS_top_i, i.δ_one_yonedaEquiv_symm]
  let g' : Edge t x := Edge.mk (SSet.yonedaEquiv g'_raw)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hg'_src, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hg'_tgt, Equiv.apply_symm_apply])
  have hS_top_g' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S_top =
      SSet.yonedaEquiv.symm g'.edge := (Equiv.symm_apply_apply _ _).symm
  have hg'_eq : homMk g' = homMk g := by
    have hsq : homMk g' ≫ homMk i = homMk g ≫ homMk δ :=
      homMk_comp_eq_of_square hS_top_g'.symm hS_top_g.symm hS_top_i.symm hS_top_δ.symm
    have h := congrArg (· ≫ homMk π₂) hsq
    simpa only [Category.assoc, hiπ₂, hδπ₂, Category.comp_id] using h
  exact ⟨i, g', S_bot, S_top, hg'_eq, hS_bot_pb, hS_bot_i, hS_bot_p, hS_bot_π₁, hS_bot_g,
    hS_top_pb, hS_top_g', hS_top_g, hS_top_i, hS_top_δ⟩

/-- **Pointed effective epimorphisms are connected pointed objects** (key step of HTT Lemma
7.2.2.11(1)). For any pointed object `g : t ⟶ x` (`t` final) in a `ConnectivityAmbient`
quasicategory, `g` is an effective epimorphism if and only if `x` is connected. -/
theorem ConnectivityAmbient.isEffectiveEpimorphism_pointed_iff_isConnectedObject
    {C : SSet.{u}} (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t)
    (g : Edge t x) :
    IsEffectiveEpimorphism g ↔ IsConnectedObject x := by
  let := hC.quasicategory
  obtain ⟨p⟩ := exists_edge_to_isFinal ht x
  obtain ⟨x2, R, π₁, π₂, δ, hR, hR_π₁, hR_π₂, hR_p1, hR_p2, hδπ₁, hδπ₂, -, hConn⟩ :=
    hC.exists_unified_diagonal p
  obtain ⟨i, g', S_bot, S_top, hg'_eq, hS_bot_pb, hS_bot_i, -, -, hS_bot_g,
    hS_top_pb, hS_top_g', hS_top_g, hS_top_i, hS_top_δ⟩ :=
    hC.exists_pointed_diagonal_pullbackSquare ht g p hR hR_π₁ hR_π₂ hR_p1 hR_p2 hδπ₁ hδπ₂
  have hp_eff : IsEffectiveEpimorphism p := by
    obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
    exact hC.isEffectiveEpimorphism_of_split (s := g) (hTerm.hom_ext _ _)
  have hg'_iff : IsEffectiveEpimorphism g' ↔ IsEffectiveEpimorphism g :=
    isEffectiveEpimorphism_iff_of_homMk_eq hg'_eq
  rw [IsConnectedObject, isNConnectiveObject_iff_of_isFinal ht p, hConn 0]
  have h0_eq : (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) = 0 := rfl
  rw [h0_eq, isNConnective_zero_iff]
  constructor
  · intro hg
    refine ⟨hp_eff, ?_⟩
    have hi : IsEffectiveEpimorphism i :=
      IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hC.hasUniversalColimitsOfShape
        hC.exists_isInfinityColimit hS_bot_pb hS_bot_g hS_bot_i hg
    have hδ0 := (hC.isNConnective_iff_of_pullbackSquare_effectiveEpimorphism hS_top_pb
      hS_top_g' hS_top_g hS_top_i hS_top_δ hi 0).2
      ((isNConnective_zero_iff g').2 (hg'_iff.2 hg))
    exact (isNConnective_zero_iff δ).1 hδ0
  · rintro ⟨-, hδ⟩
    exact hg'_iff.1 (IsEffectiveEpimorphism.baseChange_of_isPullbackSquare
      hC.hasUniversalColimitsOfShape hC.exists_isInfinityColimit hS_top_pb hS_top_δ hS_top_g' hδ)

/-- For a pointed effective epimorphism `g : t ⟶ x` (`t` final) and `k ≥ 0`, `x` is `k`-truncated
if and only if `g` is `(k - 1)`-truncated. -/
theorem ConnectivityAmbient.isTruncatedObject_iff_pointed {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t)
    {g : Edge t x} (hg : IsEffectiveEpimorphism g) {k : ℤ} (hk : 0 ≤ k) :
    letI := hC.quasicategory
    IsTruncatedObject k x ↔ IsTruncatedMorphism (k - 1) g := by
  let := hC.quasicategory
  obtain ⟨p⟩ := exists_edge_to_isFinal ht x
  obtain ⟨x2, R, π₁, π₂, δ, hR, hR_π₁, hR_π₂, hR_p1, hR_p2, hδπ₁, hδπ₂, hTrunc, -⟩ :=
    hC.exists_unified_diagonal p
  obtain ⟨i, g', S_bot, S_top, hg'_eq, hS_bot_pb, hS_bot_i, -, -, hS_bot_g,
    hS_top_pb, hS_top_g', hS_top_g, hS_top_i, hS_top_δ⟩ :=
    hC.exists_pointed_diagonal_pullbackSquare ht g p hR hR_π₁ hR_π₂ hR_p1 hR_p2 hδπ₁ hδπ₂
  have hi : IsEffectiveEpimorphism i :=
    IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hC.hasUniversalColimitsOfShape
      hC.exists_isInfinityColimit hS_bot_pb hS_bot_g hS_bot_i hg
  have h1 : IsTruncatedObject k x ↔ IsTruncatedMorphism k p :=
    isTruncatedObject_source_iff_isTruncatedMorphism (f := p) (isTruncatedObject_of_isFinal k ht)
  have h2 : IsTruncatedMorphism k p ↔ IsTruncatedMorphism (k - 1) δ := hTrunc k (by omega)
  have h3 : IsTruncatedMorphism (k - 1) δ ↔ IsTruncatedMorphism (k - 1) g' :=
    isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism hC.hasUniversalColimitsOfShape
      hC.exists_isInfinityColimit hS_top_pb hS_top_g' hS_top_g hS_top_i hS_top_δ hi (k - 1)
  have h4 : IsTruncatedMorphism (k - 1) g' ↔ IsTruncatedMorphism (k - 1) g :=
    isTruncatedMorphism_iff_of_commSq (Iso.refl _) (Iso.refl _) (by simpa using hg'_eq) (k - 1)
  exact h1.trans (h2.trans (h3.trans h4))

/-- For a pointed effective epimorphism `g : t ⟶ x` (`t` final) and `m : ℕ`, `x` is
`(m + 1)`-connective if and only if `g` is `m`-connective. -/
theorem ConnectivityAmbient.isNConnectiveObject_succ_iff_pointed {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t)
    {g : Edge t x} (hg : IsEffectiveEpimorphism g) (m : ℕ) :
    IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x ↔
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g := by
  let := hC.quasicategory
  obtain ⟨p⟩ := exists_edge_to_isFinal ht x
  obtain ⟨x2, R, π₁, π₂, δ, hR, hR_π₁, hR_π₂, hR_p1, hR_p2, hδπ₁, hδπ₂, -, hConn⟩ :=
    hC.exists_unified_diagonal p
  obtain ⟨i, g', S_bot, S_top, hg'_eq, hS_bot_pb, hS_bot_i, -, -, hS_bot_g,
    hS_top_pb, hS_top_g', hS_top_g, hS_top_i, hS_top_δ⟩ :=
    hC.exists_pointed_diagonal_pullbackSquare ht g p hR hR_π₁ hR_π₂ hR_p1 hR_p2 hδπ₁ hδπ₂
  have hp_eff : IsEffectiveEpimorphism p := by
    obtain ⟨hTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
    exact hC.isEffectiveEpimorphism_of_split (s := g) (hTerm.hom_ext _ _)
  have hi : IsEffectiveEpimorphism i :=
    IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hC.hasUniversalColimitsOfShape
      hC.exists_isInfinityColimit hS_bot_pb hS_bot_g hS_bot_i hg
  have h1 : IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x ↔
      IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p :=
    isNConnectiveObject_iff_of_isFinal ht p _
  have h2 : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p ↔
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) δ := by
    rw [hConn m]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp_eff, h⟩⟩
  have h3 : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) δ ↔
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g' :=
    hC.isNConnective_iff_of_pullbackSquare_effectiveEpimorphism hS_top_pb
      hS_top_g' hS_top_g hS_top_i hS_top_δ hi _
  have h4 : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g' ↔
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g :=
    isNConnective_iff_of_commSq (Iso.refl _) (Iso.refl _) (by simpa using hg'_eq) _
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### Section 5: HTT Lemma 7.2.2.11(1) -/

/-- Every `ConnectivityAmbient` quasicategory admits the degree-zero Čech limits needed for the
Čech nerve functor. -/
theorem ConnectivityAmbient.hasZeroTruncationLimits {C : SSet.{u}} (hC : ConnectivityAmbient C) :
    GroupoidResolution.HasZeroTruncationLimits C :=
  hasZeroTruncationLimits_of_finiteLimits fun K _ d ↦ hC.exists_isLimitDiagram K d

/-- Every `ConnectivityAmbient` quasicategory admits geometric realizations of simplicial objects. -/
theorem ConnectivityAmbient.hasSimplicialRealizations {C : SSet.{u}} (hC : ConnectivityAmbient C) :
    GroupoidResolution.HasSimplicialRealizations C :=
  fun U ↦ (exists_isGeometricRealization_iff_exists_isInfinityColimit U).2
    (hC.exists_isInfinityColimit U)

/-- Every connected pointed object `v : t ⟶ x` is an effective epimorphism, and its Čech nerve
has an effective group object as its underlying simplicial object. -/
theorem ConnectivityAmbient.isEffectiveGroupObject_cechUnderlyingGroupoid {C : SSet.{u}}
    (hC : ConnectivityAmbient C) (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hv : connectedPointedObjectProperty C (SSet.HomotopyCategory.mk v)) :
    letI := hC.quasicategory
    effectiveGroupObjectProperty C
      (SSet.HomotopyCategory.mk
        ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)) := by
  let := hC.quasicategory
  have hv_eff : IsEffectiveEpimorphism (arrowVertexEdge v) :=
    (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hv.1 (arrowVertexEdge v)).2 hv.2
  let V : AugmentedSimplicialObjectIn C :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
      ((cechNerveFunctor C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)
  have hV := isCechNerveOf_cechNerveFunctor C hC.hasZeroTruncationLimits v
  have hres := hv_eff.isSimplicialResolution hV
  have hU_eq : simplicialObjectVertexEquiv C
      ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v) = V.forget :=
    cechUnderlyingGroupoid_vertex_eq C hC.hasZeroTruncationLimits v
  change IsEffectiveGroupoid (simplicialObjectVertexEquiv C
      ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)) ∧
    IsFinal C (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
      ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)).degree 0))
  rw [hU_eq]
  refine ⟨⟨V, ⟨rfl, hres⟩, hV.1⟩, ?_⟩
  rw [hV.degree_zero]
  exact hv.1

/-- Restriction of `cechUnderlyingGroupoid` from connected pointed objects to effective group
objects. -/
@[expose] def cechUnderlyingGroupoidConnectedPointed {C : SSet.{u}}
    (hC : ConnectivityAmbient C) :
    (connectedPointedObjects C : SSet.{u}) ⟶ (effectiveGroupObjects C : SSet.{u}) :=
  letI := hC.quasicategory
  cechUnderlyingGroupoidSubcomplex hC.hasZeroTruncationLimits
    (connectedPointedObjectProperty C) (effectiveGroupObjectProperty C)
    (hC.isEffectiveGroupObject_cechUnderlyingGroupoid)

/-- **HTT Lemma 7.2.2.11(1) (unconditional form on effective group objects).**
In any `ConnectivityAmbient` quasicategory `C` (in particular, any ∞-topos), the restriction of
`cechUnderlyingGroupoid : Fun(Δ¹, C) ⟶ C^{Δᵒᵖ}` induces a categorical equivalence from the full
subcategory `connectedPointedObjects C` of connected pointed objects to the full subcategory
`effectiveGroupObjects C` of effective group objects. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_effectiveGroupObjects
    {C : SSet.{u}} (hC : ConnectivityAmbient C) :
    SimplicialMap.IsCategoricalEquivalence (cechUnderlyingGroupoidConnectedPointed hC) := by
  let := hC.quasicategory
  refine isCategoricalEquivalence_cechUnderlyingGroupoid_subcomplex
    hC.hasZeroTruncationLimits hC.hasSimplicialRealizations
    (connectedPointedObjectProperty C) (effectiveGroupObjectProperty C)
    (fun v hv ↦ (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hv.1 _).2 hv.2)
    (fun _ hu ↦ hu.1)
    (fun V hVcech hVres ↦ ?_) _
  have h1 : IsCechNerveOf V (arrowVertexEdge ((cechAugmentationRestriction C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ C V))) := by
    refine ⟨hVcech, ?_⟩
    have hpre := functionSpaceVertexEquiv_pre augmentationEdgeMap V
    change (cechAugmentationRestriction C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) = _ at hpre
    have hy := congrArg (SSet.yonedaEquiv ∘ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm) hpre
    dsimp only [Function.comp_apply] at hy
    rw [Equiv.symm_apply_apply, augmentationEdgeMap_comp, Equiv.apply_symm_apply] at hy
    exact hy.symm
  have h2 : simplicialObjectVertexEquiv C
      ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) = V.forget :=
    simplicialObjectVertexEquiv_forgetMap V
  let v0 := (cechAugmentationRestriction C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)
  change (IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) v0) ∧
      IsConnectedObject ((arrowEndpoint C 1).app (op ⦋0⦌) v0)) ↔
    (IsEffectiveGroupoid (simplicialObjectVertexEquiv C
        ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V))) ∧
      IsFinal C (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
        ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V))).degree 0)))
  rw [h2, h1.degree_zero]
  constructor
  · rintro ⟨hfin, _⟩
    exact ⟨⟨V, ⟨rfl, hVres⟩, hVcech⟩, hfin⟩
  · rintro ⟨-, hfin⟩
    refine ⟨hfin, (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hfin (arrowVertexEdge v0)).1 ?_⟩
    exact ⟨V, h1, hVres⟩

/-- Restriction of `cechUnderlyingGroupoid` from connected pointed objects to `groupObjects C`. -/
@[expose] def cechUnderlyingGroupoidConnectedPointedToGroupObjects {C : SSet.{u}}
    (hC : ConnectivityAmbient C) :
    (connectedPointedObjects C : SSet.{u}) ⟶ (groupObjects C : SSet.{u}) :=
  letI := hC.quasicategory
  cechUnderlyingGroupoidSubcomplex hC.hasZeroTruncationLimits
    (connectedPointedObjectProperty C) (groupObjectProperty C)
    (fun v hv ↦ by
      have h := hC.isEffectiveGroupObject_cechUnderlyingGroupoid v hv
      exact ⟨h.1.isGroupoidObject, h.2⟩)

/-- **HTT Lemma 7.2.2.11(1).** In any `ConnectivityAmbient` quasicategory `C` in which every
groupoid object is effective, the restriction of `cechUnderlyingGroupoid` induces a categorical
equivalence from `connectedPointedObjects C` to `groupObjects C` (`Grp(C)`). -/
theorem ConnectivityAmbient.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_groupObjects
    {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidConnectedPointedToGroupObjects hC) := by
  let := hC.quasicategory
  refine isCategoricalEquivalence_cechUnderlyingGroupoid_subcomplex
    hC.hasZeroTruncationLimits hC.hasSimplicialRealizations
    (connectedPointedObjectProperty C) (groupObjectProperty C)
    (fun v hv ↦ (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hv.1 _).2 hv.2)
    (fun _ hu ↦ hEffective _ hu.1)
    (fun V hVcech hVres ↦ ?_) _
  have h1 : IsCechNerveOf V (arrowVertexEdge ((cechAugmentationRestriction C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ C V))) := by
    refine ⟨hVcech, ?_⟩
    have hpre := functionSpaceVertexEquiv_pre augmentationEdgeMap V
    change (cechAugmentationRestriction C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) = _ at hpre
    have hy := congrArg (SSet.yonedaEquiv ∘ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm) hpre
    dsimp only [Function.comp_apply] at hy
    rw [Equiv.symm_apply_apply, augmentationEdgeMap_comp, Equiv.apply_symm_apply] at hy
    exact hy.symm
  have h2 : simplicialObjectVertexEquiv C
      ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) = V.forget :=
    simplicialObjectVertexEquiv_forgetMap V
  let v0 := (cechAugmentationRestriction C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)
  change (IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) v0) ∧
      IsConnectedObject ((arrowEndpoint C 1).app (op ⦋0⦌) v0)) ↔
    (IsGroupoidObject (simplicialObjectVertexEquiv C
        ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V))) ∧
      IsFinal C (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
        ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V))).degree 0)))
  rw [h2, h1.degree_zero]
  constructor
  · rintro ⟨hfin, _⟩
    exact ⟨((isCechNerve_iff V).1 hVcech).1, hfin⟩
  · rintro ⟨-, hfin⟩
    refine ⟨hfin, (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hfin (arrowVertexEdge v0)).1 ?_⟩
    exact ⟨V, h1, hVres⟩

/-- **HTT Lemma 7.2.2.11(1) for an ∞-topos (unconditional on effective group objects).** -/
theorem IsInfinityTopos.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_effectiveGroupObjects
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidConnectedPointed hX.connectivityAmbient) :=
  hX.connectivityAmbient.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_effectiveGroupObjects

/-- **HTT Lemma 7.2.2.11(1) for an ∞-topos** (parameterized by effectiveness of groupoid objects
in `X`, HTT Theorem 6.1.0.6 / Corollary 6.1.3.20). -/
theorem IsInfinityTopos.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_groupObjects
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidConnectedPointedToGroupObjects hX.connectivityAmbient) :=
  hX.connectivityAmbient.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_groupObjects
    hEffective

end

end HigherToposTheory


