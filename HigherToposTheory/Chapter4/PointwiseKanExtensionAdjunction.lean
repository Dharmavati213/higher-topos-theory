module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
public import HigherToposTheory.Chapter4.CategoricalIntervals
public import HigherToposTheory.Chapter1.GeometricKanComparison

import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.CategoricalIntervals
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Mapping spaces of pointwise relative left Kan extensions

The proof of [HTT Proposition 4.3.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=303)
(printed pp. 284–285) uses the actual right mapping-space map of the
fixed-base restriction. A lifting square for that map becomes a positive
boundary square by adjoining the target vertex and the constant source
face. The first vertex of the assembled boundary represents the given
pointwise extension.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (boundaryFirstVertex boundaryOneOfVertices boundaryOneOfVertices_face
    isIso_simplicialJoinInr_boundary_zero suffixPointJoinBoundaryToBoundary
    suffixPointJoinBaseToBoundary suffixPointJoinBoundaryToBoundary_ι
    suffixPointJoinBaseToBoundary_ι suffixPointJoinBoundary_isPushout
    suffixPointJoinStdIso_base simplicialJoinStdIso_zero_zero_inr)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

private instance : IsIso (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[0]) :=
  isIso_simplicialJoinInr_boundary_zero _

private theorem rightMappingBoundaryZero_isPushout :
    IsPushout (simplicialJoinInl (∂Δ[0] : SSet.{u}) Δ[0]) (boundary 0).ι
      (inv (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[0]) ≫ boundary.ι 0) (boundary.ι 1) := by
  refine IsPushout.mk' boundary.hom_ext₀ (fun T f g hf hg ↦ ?_) (fun T f g _ ↦ ?_)
  · apply boundary.hom_ext
    intro i
    fin_cases i
    · simpa using congrArg (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[0] ≫ ·) hf
    · exact hg
  · refine ⟨boundaryOneOfVertices (yonedaEquiv g)
      (yonedaEquiv (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[0] ≫ f)), ?_, ?_⟩
    · simp only [Category.assoc, boundaryOneOfVertices_face, ↓reduceIte, IsIso.inv_hom_id_assoc]
    · rw [boundaryOneOfVertices_face]
      exact ite_eq_right (by decide)

private theorem firstVertex_delta_last (n : ℕ) :
    firstVertex.{u} n ≫ stdSimplex.δ (Fin.last (n + 1)) = firstVertex (n + 1) := by
  rw [CosimplicialObject.δ, ← stdSimplex.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  change (Fin.last (n + 1)).succAbove (0 : Fin (n + 1)) = 0
  rw [Fin.succAbove_last]
  rfl

/-- The actual boundary of the appended-point simplex is the pushout of
the joined boundary and the original simplex. The original simplex
contains the first vertex of the resulting boundary. -/
theorem exists_rightMappingBoundaryPushout (n : ℕ) :
    ∃ (a : simplicialJoin (∂Δ[n] : SSet.{u}) Δ[0] ⟶ ∂Δ[n + 1])
      (b : (Δ[n] : SSet.{u}) ⟶ ∂Δ[n + 1]),
      IsPushout (simplicialJoinInl (∂Δ[n] : SSet.{u}) Δ[0]) (boundary n).ι a b ∧
      a ≫ (boundary (n + 1)).ι =
        simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso n 0).hom ∧
      b ≫ (boundary (n + 1)).ι =
        simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom ∧
      firstVertex n ≫ b = boundaryFirstVertexMap n := by
  have first (b : (Δ[n] : SSet.{u}) ⟶ ∂Δ[n + 1])
      (hb : b ≫ (boundary (n + 1)).ι = stdSimplex.δ (Fin.last (n + 1))) :
      firstVertex n ≫ b = boundaryFirstVertexMap n := by
    apply (cancel_mono (boundary (n + 1)).ι).1
    rw [Category.assoc, hb, boundaryFirstVertexMap_ι, firstVertex_delta_last]
  cases n with
  | zero =>
    refine ⟨_, boundary.ι 1, rightMappingBoundaryZero_isPushout, ?_, ?_, first _ (boundary.ι_ι _)⟩
    · let k := simplicialJoinInr (∂Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})
      apply (cancel_epi k).1
      change k ≫ inv k ≫ boundary.ι 0 ≫ (boundary 1).ι = _
      rw [IsIso.hom_inv_id_assoc, boundary.ι_ι, ← Category.assoc k]
      change stdSimplex.δ (0 : Fin 2) =
        (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map ((boundary 0).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _
      rw [simplicialJoinInr_naturality, Category.id_comp]
      exact (simplicialJoinStdIso_zero_zero_inr.{u}).symm
    · rw [boundary.ι_ι]
      exact (suffixPointJoinStdIso_base.{u} 0).symm
  | succ n =>
    refine ⟨suffixPointJoinBoundaryToBoundary n, suffixPointJoinBaseToBoundary n,
      suffixPointJoinBoundary_isPushout n, ?_, ?_, first _ (suffixPointJoinBaseToBoundary_ι n)⟩
    · exact suffixPointJoinBoundaryToBoundary_ι n
    · exact (suffixPointJoinBaseToBoundary_ι n).trans (suffixPointJoinStdIso_base (n + 1)).symm

open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)

variable {B D E : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)

local notation "𝒱" => sectionSpace p G
local notation "res" => sectionSpaceRestriction (SSet.Subcomplex.ι (fullSubcategory B P)) p G

/-- Restriction on a right mapping space out of a pointwise relative left
Kan extension lifts against every standard boundary. -/
theorem trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory] (hp : SSet.categoricalFibrations p)
    (x y : 𝒱 _⦋0⦌)
    (hx : IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ (strictSectionVertexEquiv p G x).val)
      p G (strictSectionVertexEquiv p G x).val) :
    trivialKanFibrations (rightMappingSpaceMap res x y) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  constructor
  intro f g sq
  let j := (boundary n).ι
  let X := (res).app (op ⦋0⦌) x
  let Y := (res).app (op ⦋0⦌) y
  let F := rightMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) x y f
  let H := rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) X Y g
  let e := simplicialJoinStdIso.{u} n 0
  obtain ⟨a, b, pb, ha, hb, hfirst⟩ := exists_rightMappingBoundaryPushout.{u} n
  have hfg : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ H.val = F.val ≫ res := by
    have h := congrArg (fun q ↦ (rightMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) X Y q).val) sq.w
    rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_naturality] at h
    exact h.symm
  let f' : (∂Δ[n + 1] : SSet.{u}) ⟶ 𝒱 := pb.desc F.val (SSet.const x)
    (F.property.1.trans (SSet.comp_const _ _).symm)
  let g' : (Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p ((fullSubcategory B P).ι ≫ G) := e.inv ≫ H.val
  have hfa : a ≫ f' = F.val := pb.inl_desc _ _ _
  have hfb : b ≫ f' = SSet.const x := pb.inr_desc _ _ _
  let sq' : CommSq f' (boundary (n + 1)).ι res g' := ⟨by
    apply pb.hom_ext
    · rw [← Category.assoc, hfa, ← Category.assoc, ha]
      change F.val ≫ res = (_ ≫ e.hom) ≫ e.inv ≫ H.val
      rw [Category.assoc, Iso.hom_inv_id_assoc, hfg]
    · rw [← Category.assoc, hfb, SSet.const_comp, ← Category.assoc, hb]
      change SSet.const X = (_ ≫ e.hom) ≫ e.inv ≫ H.val
      rw [Category.assoc, Iso.hom_inv_id_assoc, H.property.1]⟩
  have hfirstVal : f'.app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
    have hconst : boundaryFirstVertexMap n ≫ f' = SSet.const x := by
      rw [← hfirst, Category.assoc, hfb, SSet.comp_const]
    have h := congrArg SSet.yonedaEquiv hconst
    simpa only [boundaryFirstVertexMap, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] using h
  have hfamily :
      boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f') =
        (strictSectionVertexEquiv p G x).val := by
    have h := strictSectionVertexEquiv_parameter p G f' (boundaryFirstVertex n)
    rw [hfirstVal, ← boundaryFamilyFirstVertex_eq] at h
    exact h.symm
  have hKan : IsPointwiseRelativeLeftKanExtension P
      ((fullSubcategory B P).ι ≫ boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f')) p G
      (boundaryFamilyFirstVertex n (sectionSpaceParameterFamily p G f')) := by
    rwa [hfamily]
  obtain ⟨l⟩ := (hasLift_sectionSpaceRestriction P n p G hp sq' hKan).exists_lift
  let L := e.hom ≫ l.l
  have hLf : simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ L = F.val := by
    rw [← Category.assoc, ← ha, Category.assoc, l.fac_left, hfa]
  have hLx : simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ L = SSet.const x := by
    rw [← Category.assoc, ← hb, Category.assoc, l.fac_left, hfb]
  have hLy : simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ L = SSet.const y := by
    rw [← Category.id_comp (simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0]),
      ← simplicialJoinInr_naturality j, Category.assoc, hLf, F.property.2]
  let lift := (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y).symm ⟨L, hLx, hLy⟩
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · apply (rightMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) x y).injective
    apply Subtype.ext
    rw [rightMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hLf
  · apply (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) X Y).injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply]
    change (e.hom ≫ l.l) ≫ res = H.val
    rw [Category.assoc, l.fac_right]
    exact e.hom_inv_id_assoc H.val

local notation "𝒲" => sectionSpace p (SSet.Subcomplex.ι (fullSubcategory B P) ≫ G)

private theorem strictSection_restriction_vertex (s : 𝒲 ⟶ 𝒱) (hs : s ≫ res = 𝟙 𝒲)
    (F : 𝒲 _⦋0⦌) : (res).app (op ⦋0⦌) (s.app (op ⦋0⦌) F) = F :=
  ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) F

/-- The right mapping-space map of restriction from the value of a strict
section, with the source identified by the strict section equation. -/
def pointwiseSectionRightMappingSpaceMap (s : 𝒲 ⟶ 𝒱) (hs : s ≫ res = 𝟙 𝒲)
    (F : 𝒲 _⦋0⦌) (H : 𝒱 _⦋0⦌) :
    rightMappingSpace (s.app (op ⦋0⦌) F) H ⟶ rightMappingSpace F ((res).app (op ⦋0⦌) H) :=
  rightMappingSpaceMapOfEq res (strictSection_restriction_vertex P p G s hs F) rfl

/-- Restriction on right mapping spaces uses the source identification
given by evaluating the strict section equation at the chosen vertex. -/
theorem pointwiseSectionRightMappingSpaceMap_eq (s : 𝒲 ⟶ 𝒱) (hs : s ≫ res = 𝟙 𝒲)
    (F : 𝒲 _⦋0⦌) (H : 𝒱 _⦋0⦌) :
    pointwiseSectionRightMappingSpaceMap P p G s hs F H =
      rightMappingSpaceMapOfEq res (ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) F) rfl := by
  rw [pointwiseSectionRightMappingSpaceMap]

/-- Every strict left Kan extension section of Corollary 4.3.2.16 has the
trivial Kan fibration on right mapping spaces used to test its identity unit. -/
theorem trivialKanFibrations_pointwiseSectionRightMappingSpaceMap
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory] (hp : SSet.categoricalFibrations p)
    (s : 𝒲 ⟶ 𝒱) (hs : s ≫ res = 𝟙 𝒲)
    (hsImage : (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G)
    (F : 𝒲 _⦋0⦌) (H : 𝒱 _⦋0⦌) :
    trivialKanFibrations (pointwiseSectionRightMappingSpaceMap P p G s hs F H) := by
  let x := s.app (op ⦋0⦌) F
  have hx : pointwiseExtensionObjects P p G (SSet.HomotopyCategory.mk x) := by
    rw [← hsImage]
    exact (SSet.mapHomotopyCategory s).obj_mem_essImage (SSet.HomotopyCategory.mk F)
  have hPointwise := (mem_pointwiseExtensions_vertex P p G x).1
    ((mem_fullSubcategory_obj_zero (pointwiseExtensionObjects P p G) x).2 hx)
  have hTriv := trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise P p G hp x H hPointwise
  unfold pointwiseSectionRightMappingSpaceMap rightMappingSpaceMapOfEq
  exact trivialKanFibrations.comp_mem _ _ hTriv (trivialKanFibrations.of_isIso _)

/-- In the homotopy category of spaces, the restriction map represents the
isomorphism required for the identity unit in HTT Definition 5.2.2.7. -/
theorem isIso_toKanHomotopyCategory_map_pointwiseSectionRightMappingSpaceMap
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory] (hp : SSet.categoricalFibrations p)
    (s : 𝒲 ⟶ 𝒱) (hs : s ≫ res = 𝟙 𝒲)
    (hsImage : (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G)
    (F : 𝒲 _⦋0⦌) (H : 𝒱 _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (pointwiseSectionRightMappingSpaceMap P p G s hs F H)) := by
  have ht := trivialKanFibrations_pointwiseSectionRightMappingSpaceMap P p G hp s hs hsImage F H
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rwa [SSet.rlp_monomorphisms]

/-- The section from Corollary 4.3.2.16 can be taken with its strict identity
unit and with all the right mapping-space comparisons in the proof of
HTT Proposition 4.3.2.17. -/
theorem exists_pointwiseKanExtensionSection_with_trivialRightMappingSpaces
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) (h : HasPointwiseExtensions P p G) :
    ∃ (s : 𝒲 ⟶ 𝒱) (hs : s ≫ res = 𝟙 𝒲),
      (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G ∧
      ∀ (F : 𝒲 _⦋0⦌) (H : 𝒱 _⦋0⦌),
        trivialKanFibrations (pointwiseSectionRightMappingSpaceMap P p G s hs F H) := by
  obtain ⟨s, hs, hsImage⟩ := exists_pointwiseKanExtensionSection P p G hp h
  exact ⟨s, hs, hsImage, trivialKanFibrations_pointwiseSectionRightMappingSpaceMap P p G hp s hs hsImage⟩

end

end HigherToposTheory.PointwiseKanExtension
