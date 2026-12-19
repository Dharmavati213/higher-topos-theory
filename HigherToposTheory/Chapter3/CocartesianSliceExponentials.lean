/-
Copyright (c) 2026 Higher Topos Theory contributors. All rights reserved.
The degreewise pushout calculation adapts
https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/CovariantMappingSimplexGluing.lean
Copyright (c) 2026 The lean-formalizations contributors.
Released under Apache-2.0 (see LICENSES/lean-formalizations-Apache-2.0.txt).
-/
module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
public import LeanFormalizations.Quasicategories.SimplicialSliceExponentials
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.CartesianInverseTargetEdge
import HigherToposTheory.Chapter3.CartesianInverseComparisonTriangles
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.Bifibrations
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# CoCartesian postcomposition on slice exponentials

HTT Corollary 3.2.2.12 uses the simplicial slice exponential and its
pullback evaluation. We first transpose lifting squares. The native
Cartesian mapping simplex reduces the horn problem to a product with
its final fiber. The degreewise pushout proof adapts the first-face
calculation in the shared library's `CovariantMappingSimplexGluing`.
A coherent homotopy transfers the special lifts from this model and
compares them with any coCartesian lift of the same base edge.
-/

@[expose] public section

universe u

namespace HigherToposTheory.CocartesianSliceExponentials

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
  simplicialSliceMonoidalClosed

variable {S X Y Z : SSet.{u}}

/-- The object over `S` representing maps from `X ×[S] K` into `Y`. -/
noncomputable abbrev exponential (p : X ⟶ S) (Y : SSet.{u}) : Over S :=
  (ihom (Over.mk p)).obj ((Over.star S).obj Y)

/-- Postcomposition in the simplicial slice. -/
noncomputable def postcomposeOver (p : X ⟶ S) (q : Y ⟶ Z) :
    exponential p Y ⟶ exponential p Z :=
  (ihom (Over.mk p)).map ((Over.star S).map q)

/-- The underlying map in HTT Corollary 3.2.2.12. -/
noncomputable def postcompose (p : X ⟶ S) (q : Y ⟶ Z) :
    (exponential p Y).left ⟶ (exponential p Z).left :=
  (postcomposeOver p q).left

@[reassoc]
theorem postcompose_hom (p : X ⟶ S) (q : Y ⟶ Z) :
    postcompose p q ≫ (exponential p Z).hom = (exponential p Y).hom :=
  Over.w (postcomposeOver p q)

/-- The literal adjunction bijection for the actual slice pullback. -/
noncomputable def transposeEquiv (p : X ⟶ S) {K : SSet.{u}} (k : K ⟶ S)
    (Y : SSet.{u}) : (Over.mk k ⟶ exponential p Y) ≃ (pullback p k ⟶ Y) :=
  ((ihom.adjunction (Over.mk p)).homEquiv _ _).symm.trans
    ((Over.forgetAdjStar S).homEquiv ((Over.mk p) ⊗ (Over.mk k)) Y).symm

theorem transposeEquiv_eq (p : X ⟶ S) {K : SSet.{u}} (k : K ⟶ S)
    (g : Over.mk k ⟶ exponential p Y) :
    transposeEquiv p k Y g =
      ((Over.mk p) ◁ g).left ≫ ((ihom.ev (Over.mk p)).app ((Over.star S).obj Y)).left ≫
        Limits.prod.snd := by
  change ((Over.forgetAdjStar S).homEquiv _ _).symm (uncurry g) = _
  rw [Adjunction.homEquiv_counit, uncurry_eq, Functor.map_comp]
  rfl

theorem transposeEquiv_postcompose (p : X ⟶ S) {K : SSet.{u}} (k : K ⟶ S)
    (g : Over.mk k ⟶ exponential p Y) (q : Y ⟶ Z) :
    transposeEquiv p k Z (g ≫ postcomposeOver p q) =
      transposeEquiv p k Y g ≫ q := by
  change ((Over.forgetAdjStar S).homEquiv _ _).symm
    (uncurry (g ≫ (ihom (Over.mk p)).map ((Over.star S).map q))) = _
  rw [uncurry_natural_right, Adjunction.homEquiv_naturality_right_symm]
  rfl

theorem transposeEquiv_precompose (p : X ⟶ S) {K L : SSet.{u}}
    {k : K ⟶ S} {l : L ⟶ S} (f : Over.mk k ⟶ Over.mk l)
    (g : Over.mk l ⟶ exponential p Y) :
    transposeEquiv p k Y (f ≫ g) =
      ((Over.mk p) ◁ f).left ≫ transposeEquiv p l Y g := by
  change ((Over.forgetAdjStar S).homEquiv _ _).symm (uncurry (f ≫ g)) = _
  rw [uncurry_natural_left, Adjunction.homEquiv_naturality_left_symm]
  rfl

/-- The map from the actual pullback over a simplex classified by that simplex. -/
noncomputable def simplexTranspose (p : X ⟶ S) {K : SSet.{u}}
    (e : K ⟶ (exponential p Y).left) :
    pullback p (e ≫ (exponential p Y).hom) ⟶ Y :=
  transposeEquiv p _ Y (Over.homMk e)

/-- The edge predicate in HTT Corollary 3.2.2.12. -/
def IsSpecialEdge (p : X ⟶ S) (q : Y ⟶ Z) (e : Δ[1] ⟶ (exponential p Y).left) : Prop :=
  ∀ a : Δ[1] ⟶ pullback p (e ≫ (exponential p Y).hom),
    IsCartesianEdge p (a ≫ pullback.fst _ _) →
      IsCocartesianEdge q (a ≫ simplexTranspose p e)

/-- The actual map between the two pullbacks obtained by restricting the base. -/
noncomputable def pullbackRestriction (p : X ⟶ S) {K L : SSet.{u}}
    (i : K ⟶ L) (k : L ⟶ S) : pullback p (i ≫ k) ⟶ pullback p k :=
  ((Over.mk p) ◁ (Over.homMk i rfl : Over.mk (i ≫ k) ⟶ Over.mk k)).left

@[reassoc (attr := simp)]
theorem pullbackRestriction_fst (p : X ⟶ S) {K L : SSet.{u}}
    (i : K ⟶ L) (k : L ⟶ S) :
    pullbackRestriction p i k ≫ pullback.fst p k = pullback.fst p (i ≫ k) := by
  exact Over.whiskerLeft_left_fst (R := Over.mk p)
    (Over.homMk i rfl : Over.mk (i ≫ k) ⟶ Over.mk k)

@[reassoc (attr := simp)]
theorem pullbackRestriction_snd (p : X ⟶ S) {K L : SSet.{u}}
    (i : K ⟶ L) (k : L ⟶ S) :
    pullbackRestriction p i k ≫ pullback.snd p k = pullback.snd p (i ≫ k) ≫ i := by
  exact Over.whiskerLeft_left_snd (R := Over.mk p)
    (Over.homMk i rfl : Over.mk (i ≫ k) ⟶ Over.mk k)

theorem square_overBase {p : X ⟶ S} {K L : SSet.{u}} {i : K ⟶ L}
    {a : K ⟶ (exponential p Y).left} {b : L ⟶ (exponential p Z).left}
    {q : Y ⟶ Z} (sq : CommSq a i (postcompose p q) b) :
    a ≫ (exponential p Y).hom = i ≫ b ≫ (exponential p Z).hom := by
  rw [← postcompose_hom p q, ← Category.assoc, sq.w, Category.assoc]

/-- Transpose an actual lifting square for postcomposition to the square
formed by restricting the base pullback and applying the original map. -/
theorem transposeSquare {p : X ⟶ S} {K L : SSet.{u}} {i : K ⟶ L}
    {q : Y ⟶ Z} {a : K ⟶ (exponential p Y).left} {b : L ⟶ (exponential p Z).left}
    (sq : CommSq a i (postcompose p q) b) :
    let k := b ≫ (exponential p Z).hom
    CommSq (transposeEquiv p (i ≫ k) Y (Over.homMk a (square_overBase sq)))
      (pullbackRestriction p i k) q (simplexTranspose p b) := by
  let k := b ≫ (exponential p Z).hom
  let i' : Over.mk (i ≫ k) ⟶ Over.mk k := Over.homMk i rfl
  let a' : Over.mk (i ≫ k) ⟶ exponential p Y := Over.homMk a (square_overBase sq)
  let b' : Over.mk k ⟶ exponential p Z := Over.homMk b rfl
  have h : a' ≫ postcomposeOver p q = i' ≫ b' := Over.OverMorphism.ext sq.w
  refine ⟨?_⟩
  change transposeEquiv p (i ≫ k) Y a' ≫ q =
    ((Over.mk p) ◁ i').left ≫ transposeEquiv p k Z b'
  rw [← transposeEquiv_precompose, ← transposeEquiv_postcompose, h]

/-- The transpose preserves and reflects solutions to the lifting square. -/
theorem hasLift_iff_transposeSquare {p : X ⟶ S} {K L : SSet.{u}} {i : K ⟶ L}
    {q : Y ⟶ Z} {a : K ⟶ (exponential p Y).left} {b : L ⟶ (exponential p Z).left}
    (sq : CommSq a i (postcompose p q) b) :
    sq.HasLift ↔ (transposeSquare sq).HasLift := by
  let k := b ≫ (exponential p Z).hom
  let i' : Over.mk (i ≫ k) ⟶ Over.mk k := Over.homMk i rfl
  let a' : Over.mk (i ≫ k) ⟶ exponential p Y := Over.homMk a (square_overBase sq)
  let b' : Over.mk k ⟶ exponential p Z := Over.homMk b rfl
  constructor
  · intro h
    let l : Over.mk k ⟶ exponential p Y := Over.homMk sq.lift (by
      change sq.lift ≫ (exponential p Y).hom = b ≫ (exponential p Z).hom
      rw [← postcompose_hom p q, ← Category.assoc, sq.fac_right])
    have hl : i' ≫ l = a' := Over.OverMorphism.ext sq.fac_left
    have hr : l ≫ postcomposeOver p q = b' := Over.OverMorphism.ext sq.fac_right
    refine ⟨⟨⟨transposeEquiv p k Y l, ?_, ?_⟩⟩⟩
    · change ((Over.mk p) ◁ i').left ≫ transposeEquiv p k Y l = transposeEquiv p (i ≫ k) Y a'
      rw [← transposeEquiv_precompose, hl]
    · change transposeEquiv p k Y l ≫ q = transposeEquiv p k Z b'
      rw [← transposeEquiv_postcompose, hr]
  · intro h
    let t := transposeSquare sq
    let l : Over.mk k ⟶ exponential p Y := (transposeEquiv p k Y).symm t.lift
    have hl : transposeEquiv p k Y l = t.lift := Equiv.apply_symm_apply _ _
    have hLeft : i' ≫ l = a' := (transposeEquiv p (i ≫ k) Y).injective (by
      rw [transposeEquiv_precompose, hl]
      exact t.fac_left)
    have hRight : l ≫ postcomposeOver p q = b' := (transposeEquiv p k Z).injective (by
      rw [transposeEquiv_postcompose, hl]
      exact t.fac_right)
    exact ⟨⟨⟨l.left, congrArg (fun f ↦ f.left) hLeft, congrArg (fun f ↦ f.left) hRight⟩⟩⟩

/-! The product with the final fiber is needed on the complement of a horn. -/

open Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)

private theorem lastVertex_eq_last_of_outside_range {n m : ℕ} {K : SSet.{u}}
    {j : K ⟶ Δ[n]} (hface : stdSimplex.face {Fin.last n}ᶜ ≤ Subcomplex.range j)
    (z : (Δ[n] : SSet.{u}) _⦋m⦌)
    (hz : z ∉ (Subcomplex.range j).obj (op ⦋m⦌)) :
    mappingSimplexLastVertex (stdSimplex.objEquiv z) = Fin.last n := by
  have h : Fin.last n ∈ Set.range ⇑z := by
    by_contra h
    apply hz
    apply hface _
    rw [stdSimplex.mem_face_iff]
    intro k
    exact Finset.mem_compl.2 (Finset.notMem_singleton.2 (fun hk ↦ h ⟨k, hk⟩))
  obtain ⟨k, hk⟩ := h
  exact le_antisymm (Fin.le_last _)
    (hk ▸ stdSimplex.monotone_apply z (Fin.le_last k))

private theorem isPullback_tensor_snd (A : SSet.{u}) {K L : SSet.{u}} (j : K ⟶ L) :
    IsPullback (snd A K) (A ◁ j) j (snd A L) := by
  apply IsPullback.mk' (CartesianMonoidalCategory.whiskerLeft_snd A j).symm
  · intro U f g h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa [Category.assoc] using congrArg (· ≫ fst A L) h₂
    · exact h₁
  · intro U f g w
    refine ⟨lift (g ≫ fst A L) f, by simp, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa [Category.assoc] using w

/-- The final-fiber product map restricted over the given inclusion. -/
noncomputable def finalProductRestriction {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) :
    D.obj (op (Fin.last n)) ⊗ K ⟶ pullback (cartesianMappingSimplexProjection D) j :=
  pullback.lift ((D.obj (op (Fin.last n)) ◁ j) ≫ cartesianMappingSimplexFinalProductMap D)
    (snd _ K) (by
      rw [Category.assoc, cartesianMappingSimplexFinalProductMap_projection]
      exact CartesianMonoidalCategory.whiskerLeft_snd _ _)

@[reassoc (attr := simp)]
theorem finalProductRestriction_fst {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) :
    finalProductRestriction D j ≫ pullback.fst (cartesianMappingSimplexProjection D) j =
      (D.obj (op (Fin.last n)) ◁ j) ≫ cartesianMappingSimplexFinalProductMap D :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem finalProductRestriction_snd {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) :
    finalProductRestriction D j ≫ pullback.snd (cartesianMappingSimplexProjection D) j =
      snd _ K :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Over a subcomplex containing the face opposite the last vertex, the literal
Cartesian mapping simplex is glued from its restriction and the final-fiber product. -/
theorem isPushout_finalProductRestriction {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (hface : stdSimplex.face {Fin.last n}ᶜ ≤ Subcomplex.range j) :
    IsPushout (finalProductRestriction D j) (D.obj (op (Fin.last n)) ◁ j)
      (pullback.fst (cartesianMappingSimplexProjection D) j)
      (cartesianMappingSimplexFinalProductMap D) := by
  let p := cartesianMappingSimplexProjection D
  let b := cartesianMappingSimplexFinalProductMap D
  let l := D.obj (op (Fin.last n)) ◁ j
  let t := finalProductRestriction D j
  let r := pullback.fst p j
  have square : IsPullback t l r b := by
    apply IsPullback.of_right _ (finalProductRestriction_fst D j)
      (IsPullback.of_hasPullback p j).flip
    simpa [t, l, b, p, cartesianMappingSimplexFinalProductMap_projection] using
      isPullback_tensor_snd (D.obj (op (Fin.last n))) j
  have transition_isIso {i : Fin (n + 1)} (hi : i = Fin.last n) :
      IsIso (D.map (homOfLE (Fin.le_last i)).op) := by
    subst i
    rw [show (homOfLE (Fin.le_last (Fin.last n))).op = 𝟙 _ from Subsingleton.elim _ _,
      D.map_id]
    infer_instance
  change IsPushout t l r b
  apply IsPushout.of_forall_isPushout_app
  rintro ⟨⟨m⟩⟩
  let d := op ⦋m⦌
  let : Mono r := (IsPullback.of_hasPullback p j).mono_fst_of_mono
  let : Mono (r.app d) := (NatTrans.mono_iff_mono_app r).1 inferInstance d
  refine Types.isPushout_of_isPullback_of_mono' (square.app d) ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨f, x⟩
    let z := stdSimplex.objEquiv.{u}.symm f
    by_cases h : z ∈ (Subcomplex.range j).obj d
    · obtain ⟨w, hw⟩ := h
      left
      obtain ⟨y, hy, _⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback p j).app d)
        ⟨f, x⟩ w hw.symm
      exact ⟨y, hy⟩
    · right
      have hlast : mappingSimplexLastVertex f = Fin.last n := by
        simpa only [z, Equiv.apply_symm_apply] using lastVertex_eq_last_of_outside_range hface z h
      let e := (D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex f))).op).app d
      let := transition_isIso hlast
      refine ⟨⟨inv e x, z⟩, ?_⟩
      change (cartesianMappingSimplexFinalProductMap D).app d (inv e x, z) = ⟨f, x⟩
      rw [cartesianMappingSimplexFinalProductMap_app]
      dsimp only [z, Equiv.apply_symm_apply]
      change (⟨f, e (inv e x)⟩ : (cartesianMappingSimplex D).obj d) = ⟨f, x⟩
      exact congrArg (Sigma.mk f) (ConcreteCategory.congr_hom (IsIso.inv_hom_id e) x)
  · rintro ⟨x, v⟩ ⟨y, w⟩ hv _ h
    change (cartesianMappingSimplexFinalProductMap D).app d (x, v) =
      (cartesianMappingSimplexFinalProductMap D).app d (y, w) at h
    rw [cartesianMappingSimplexFinalProductMap_app, cartesianMappingSimplexFinalProductMap_app] at h
    have hbase : v = w := stdSimplex.objEquiv.injective (congrArg Sigma.fst h)
    subst w
    have houtside : v ∉ (Subcomplex.range j).obj d := by
      rintro ⟨w, hw⟩
      exact hv ⟨⟨x, w⟩, Prod.ext rfl hw⟩
    have hlast := lastVertex_eq_last_of_outside_range hface v houtside
    let f := stdSimplex.objEquiv v
    let e := (D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex f))).op).app d
    let := transition_isIso hlast
    change (⟨f, e x⟩ : (cartesianMappingSimplex D).obj d) = ⟨f, e y⟩ at h
    have same : e x = e y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Prod.ext ((mono_iff_injective e).1 inferInstance same) rfl

theorem isPullback_pullbackRestriction (p : X ⟶ S) {K L : SSet.{u}} (i : K ⟶ L)
    (k : L ⟶ S) :
    IsPullback (pullback.snd p (i ≫ k)) (pullbackRestriction p i k) i (pullback.snd p k) := by
  apply IsPullback.of_bot _ (pullbackRestriction_snd p i k).symm
    (IsPullback.of_hasPullback p k).flip
  rw [pullbackRestriction_fst]
  exact (IsPullback.of_hasPullback p (i ≫ k)).flip

/-- The pullback of a base inner horn through a Cartesian fibration is
categorical anodyne, in its actual iterated-pullback coordinates. -/
theorem categoricalAnodyneExtensions_pullbackRestriction_innerHorn {n : ℕ}
    (p : X ⟶ S) (hp : IsCartesianFibration p) (k : (Δ[n + 2] : SSet.{u}) ⟶ S)
    (i : Fin (n + 3)) (hi : 0 < i) (hiLast : i < Fin.last (n + 2)) :
    categoricalAnodyneExtensions (pullbackRestriction p (horn (n + 2) i).ι k) := by
  let j := (horn.{u} (n + 2) i).ι
  let P := pullback.snd p k
  let pb := (isPullback_pullbackRestriction p j k).flip
  let F := pullback.fst P j
  let : Mono (pullbackRestriction p j k) := pb.mono_fst_of_mono
  refine ⟨inferInstance, ?_⟩
  have hP : IsCartesianFibration P := HigherToposTheory.isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p k) hp
  obtain ⟨D, f, h⟩ := exists_cartesianMappingSimplexQuasiEquivalence hP
  have hface : stdSimplex.face {Fin.last (n + 2)}ᶜ ≤ Subcomplex.range j := by
    intro d z hz
    exact ⟨⟨z, face_le_horn _ i (Ne.symm hiLast.ne) d hz⟩, rfl⟩
  have hM : innerAnodyneExtensions (pullback.fst (cartesianMappingSimplexProjection D) j) :=
    innerAnodyneExtensions.of_isPushout (isPushout_finalProductRestriction D j hface)
      ((innerAnodyneExtensions.horn_ι hi hiLast).whiskerLeft _)
  have hF : categoricalEquivalences F := by
    apply categoricalEquivalences.of_precomp _ _ (h.categoricalEquivalences_baseChangeMap j)
    rw [baseChangeMap_fst]
    exact categoricalEquivalences.comp_mem _ _ hM.categoricalEquivalence
      (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence h)
  have he : pb.isoPullback.hom ≫ F = pullbackRestriction p j k := pb.isoPullback_hom_fst
  rw [← he]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hF

private theorem categoricalFibrations_of_cocartesian {A B : SSet.{u}} [B.Quasicategory]
    {q : A ⟶ B} (hq : IsCocartesianFibration q) : categoricalFibrations q := by
  let : B.op.Quasicategory := quasicategory_op
  have hOp : categoricalFibrations (SSet.opFunctor.map q) :=
    IsCartesianFibration.categoricalFibrations hq
  intro C D i hi
  let : Mono i := hi.1
  apply (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i q).1
  exact hOp _ ⟨inferInstanceAs (Mono (SSet.opEquivalence.functor.map i)),
    (categoricalEquivalences_op_iff i).2 hi.2⟩

/-- Solve a categorical-anodyne square against an arbitrary coCartesian
fibration when the test target is a quasicategory. -/
private theorem hasLift_of_cocartesian {A B : SSet.{u}} [B.Quasicategory]
    {i : A ⟶ B} {q : Y ⟶ Z} {a : A ⟶ Y} {b : B ⟶ Z}
    (sq : CommSq a i q b) (hi : categoricalAnodyneExtensions i)
    (hq : IsCocartesianFibration q) : sq.HasLift := by
  let P := pullback q b
  let p : P ⟶ B := pullback.snd q b
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
    (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback q b)
      ((isCocartesianFibration_iff_shared q).1 hq))
  let a' : A ⟶ P := pullback.lift a i sq.w
  let sq' : CommSq a' i p (𝟙 B) := ⟨by simp [a', p]⟩
  let : HasLiftingProperty i p := categoricalFibrations_of_cocartesian hp i hi
  exact ⟨⟨⟨sq'.lift ≫ pullback.fst q b, by simp [a'], by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    rw [show sq'.lift ≫ pullback.snd q b = 𝟙 B from sq'.fac_right, Category.id_comp]⟩⟩⟩

private theorem yonedaEquiv_opEdgeMap {A : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ A) :
    SSet.yonedaEquiv (opEdgeMap e) = opObjEquiv.symm (SSet.yonedaEquiv e) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_symm_app]
  have h : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

private theorem opEdgeMap_const {A : SSet.{u}} (x : A _⦋0⦌) :
    opEdgeMap (SSet.const x : (Δ[1] : SSet.{u}) ⟶ A) = SSet.const (opObjEquiv.symm x) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_opEdgeMap]
  rfl

private theorem opEdgeMap_lift_const {A K : SSet.{u}} (x : A _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ K) :
    opEdgeMap (lift (SSet.const x) e) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A K =
    lift (SSet.const (opObjEquiv.symm x)) (opEdgeMap e) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst]
    rw [← opEdgeMap_comp, lift_fst, lift_fst, opEdgeMap_const]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd]
    rw [← opEdgeMap_comp, lift_snd, lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem hasLift_product_lastOuterHorn {A : SSet.{u}} {q : Y ⟶ Z}
    (hq : IsCartesianFibration q) (n : ℕ)
    {a : A ⊗ (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ Y}
    {b : A ⊗ (Δ[0 + n + 2] : SSet.{u}) ⟶ Z}
    (sq : CommSq a (A ◁ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι) q b)
    (h : ∀ x : A _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) (lastOuterHornFinalEdge n) ≫ a)) :
    sq.HasLift := by
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let q' := (ihom A).map q
  let sq' : CommSq (curry a) j q' (curry b) := ⟨by
    rw [← curry_natural_right, ← curry_natural_left, sq.w]⟩
  have he : IsCartesianEdge q' (lastOuterHornFinalEdge n ≫ curry a) := by
    apply (isCartesianEdge_ihom_map_iff hq A _).2
    intro x
    rw [comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
    have hEq : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ A ◁ lastOuterHornFinalEdge n =
        lift (SSet.const x) (lastOuterHornFinalEdge n) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hEq]
    exact h x
  obtain ⟨l⟩ := ((HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn q' _).1
    he n sq' rfl).exists_lift
  refine ⟨⟨⟨uncurry l.l, ?_, ?_⟩⟩⟩
  · rw [← uncurry_natural_left, l.fac_left, uncurry_curry]
  · rw [← uncurry_natural_right, l.fac_right, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
private theorem hasLift_product_firstOuterHorn {A : SSet.{u}} {q : Y ⟶ Z}
    (hq : IsCocartesianFibration q) (n : ℕ)
    {a : A ⊗ (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ Y}
    {b : A ⊗ (Δ[0 + n + 2] : SSet.{u}) ⟶ Z}
    (sq : CommSq a (A ◁ (horn (0 + n + 2) 0).ι) q b)
    (h : ∀ x : A _⦋0⦌,
      IsCocartesianEdge q (lift (SSet.const x) (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) ≫ a)) :
    sq.HasLift := by
  let F := SSet.opFunctor.{u}
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let k := (horn.{u} (0 + n + 2) 0).ι
  let ff := SSet.opEquivalence.{u}.fullyFaithfulFunctor
  let : F.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have rev : (0 : Fin (0 + n + 3)).rev = Fin.last (0 + n + 2) := Fin.rev_zero _
  obtain ⟨e, he⟩ : ∃ e : Arrow.mk (F.map k) ≅ Arrow.mk j,
      e.inv.right = (stdSimplex.opIso ⦋0 + n + 2⦌).inv := by
    dsimp only [j, k, F]
    rw [← rev]
    exact ⟨opHornIso _ _, opHornIso_inv_right _ _⟩
  let c := CartesianMonoidalCategory.prodComparison F
  let eL : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶
      F.obj (Λ[0 + n + 2, 0] : SSet.{u}) := e.inv.left
  let α := (F.obj A ◁ eL) ≫ inv (c A _)
  let β := (F.obj A ◁ e.inv.right) ≫ inv (c A _)
  have hα : (F.obj A ◁ j) ≫ β = α ≫ F.map (A ◁ k) := by
    dsimp only [α, β, eL]
    have hnat : inv (c A _) ≫ F.map (A ◁ k) = (F.obj A ◁ F.map k) ≫ inv (c A _) :=
      CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft (F := F) (A := A) k
    have hw : e.inv.left ≫ F.map k = j ≫ e.inv.right := Arrow.w e.inv
    rw [Category.assoc, hnat, ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hw]
  let aa := α ≫ F.map a
  let bb := β ≫ F.map b
  let sq' : CommSq aa (F.obj A ◁ j) (F.map q) bb := ⟨by
    dsimp only [aa, bb]
    rw [Category.assoc, ← F.map_comp, sq.w, F.map_comp, ← Category.assoc,
      ← hα, Category.assoc]⟩
  have hEdge : lastOuterHornFinalEdge n ≫ eL = opEdgeMap (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) := by
    let : Mono (F.map k) := inferInstanceAs (Mono (SSet.opEquivalence.functor.map k))
    apply (cancel_mono (F.map k)).1
    have hw : eL ≫ F.map k = j ≫ e.inv.right := Arrow.w e.inv
    rw [Category.assoc, hw, ← Category.assoc, he]
    change _ = opEdgeMap (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) ≫ SSet.opFunctor.map k
    rw [← opEdgeMap_comp]
    change (lastOuterHornFinalEdge n ≫ (horn _ _).ι) ≫ _ =
      opEdgeMap (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (horn _ _).ι)
    rw [lastOuterHornFinalEdge_comp_inclusion, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
    rw [stdSimplex_opIso_inv_naturality, opEdgeMap]
    congr 3
    apply SimplexCategory.Hom.ext_one_left
    · rw [SimplexCategory.rev_map_apply]
      change (Fin.last (0 + n + 2)).rev = 0
      exact Fin.rev_last _
    · rw [SimplexCategory.rev_map_apply]
      change ((Fin.last (0 + n + 1)).castSucc).rev = 1
      apply Fin.ext
      simp [Fin.val_rev]
  have hPoint (x : A _⦋0⦌) :
      (lift (SSet.const (opObjEquiv.symm x)) (lastOuterHornFinalEdge n) ≫ α) =
      opEdgeMap (lift (SSet.const x) (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n)) := by
    apply (cancel_mono (c A _)).1
    rw [Category.assoc]
    dsimp only [α]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    change _ = opEdgeMap (lift (SSet.const x) (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n)) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A _
    rw [opEdgeMap_lift_const]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        lift_snd, lift_snd, hEdge]
  obtain ⟨l⟩ := (hasLift_product_lastOuterHorn hq n sq' (fun x ↦ by
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
    dsimp only [aa]
    rw [← Category.assoc, hPoint]
    change IsCartesianEdge (SSet.opFunctor.map q)
      (opEdgeMap (lift (SSet.const x) (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n)) ≫ SSet.opFunctor.map a)
    rw [← opEdgeMap_comp]
    exact h x)).exists_lift
  let : IsIso eL := inferInstanceAs (IsIso (Arrow.leftFunc.map e.inv))
  let : IsIso α := by dsimp only [α]; infer_instance
  let : IsIso β := by dsimp only [β]; infer_instance
  let m := ff.preimage (inv β ≫ l.l)
  have hm : F.map m = inv β ≫ l.l := ff.map_preimage _
  refine ⟨⟨⟨m, ?_, ?_⟩⟩⟩
  · apply ff.map_injective
    change F.map ((A ◁ k) ≫ m) = F.map a
    rw [F.map_comp, hm, ← Category.assoc]
    have hβ : F.map (A ◁ k) ≫ inv β = inv α ≫ (F.obj A ◁ j) := by
      exact (IsIso.comp_inv_eq β).2 ((IsIso.inv_comp_eq α).2 hα).symm
    rw [hβ, Category.assoc, l.fac_left, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · apply ff.map_injective
    change F.map (m ≫ q) = F.map b
    rw [F.map_comp, hm, Category.assoc, l.fac_right]
    exact IsIso.inv_hom_id_assoc β (F.map b)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_product_cocartesianLift {A : SSet.{u}} {q : Y ⟶ Z}
    (hq : IsCocartesianFibration q) {a : A ⊗ (Δ[0] : SSet.{u}) ⟶ Y}
    {b : A ⊗ (Δ[1] : SSet.{u}) ⟶ Z}
    (sq : CommSq a (A ◁ stdSimplex.δ (1 : Fin 2)) q b) :
    ∃ l : A ⊗ (Δ[1] : SSet.{u}) ⟶ Y, (A ◁ stdSimplex.δ (1 : Fin 2)) ≫ l = a ∧
      l ≫ q = b ∧ ∀ x : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ l) := by
  let F := SSet.opFunctor.{u}
  let ff := SSet.opEquivalence.{u}.fullyFaithfulFunctor
  let : F.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let c := CartesianMonoidalCategory.prodComparison F A
  let δ₀ := stdSimplex.δ.{u} (0 : Fin 2)
  let δ₁ := stdSimplex.δ.{u} (1 : Fin 2)
  let e₀ := (stdSimplex.opIso.{u} ⦋0⦌).inv
  let e₁ := (stdSimplex.opIso.{u} ⦋1⦌).inv
  let α := (F.obj A ◁ e₀) ≫ inv (c Δ[0])
  let β := (F.obj A ◁ e₁) ≫ inv (c Δ[1])
  let : IsIso α := by dsimp only [α, e₀]; infer_instance
  let : IsIso β := by dsimp only [β, e₁]; infer_instance
  have hδ : δ₀ ≫ e₁ = e₀ ≫ F.map δ₁ := by
    have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
    rwa [SimplexCategory.rev_map_δ, show (0 : Fin 2).rev = 1 by decide] at h
  have hα : (F.obj A ◁ δ₀) ≫ β = α ≫ F.map (A ◁ δ₁) := by
    dsimp only [α, β]
    have hnat : inv (c Δ[0]) ≫ F.map (A ◁ δ₁) =
        (F.obj A ◁ F.map δ₁) ≫ inv (c Δ[1]) :=
      CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft (F := F) (A := A) δ₁
    rw [Category.assoc, hnat, ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hδ]
  let aa := α ≫ F.map a
  let bb := β ≫ F.map b
  let q' := (ihom (F.obj A)).map (F.map q)
  have hcurry : curry aa ≫ q' = δ₀ ≫ curry bb := by
    rw [← curry_natural_right, ← curry_natural_left]
    dsimp only [aa, bb]
    rw [Category.assoc, ← F.map_comp, sq.w, F.map_comp, ← Category.assoc, ← hα, Category.assoc]
  obtain ⟨l, hl, hr, hCart⟩ := (isCartesianFibration_ihom_map hq (F.obj A)).2
    (curry bb) (curry aa) hcurry
  let m := ff.preimage (inv β ≫ uncurry l)
  have hm : F.map m = inv β ≫ uncurry l := ff.map_preimage _
  have hml : (A ◁ δ₁) ≫ m = a := by
    apply ff.map_injective
    change F.map ((A ◁ δ₁) ≫ m) = F.map a
    rw [F.map_comp, hm, ← Category.assoc]
    have hβ : F.map (A ◁ δ₁) ≫ inv β = inv α ≫ F.obj A ◁ δ₀ :=
      (IsIso.comp_inv_eq β).2 ((IsIso.inv_comp_eq α).2 hα).symm
    rw [hβ, Category.assoc, ← uncurry_natural_left, hl, uncurry_curry]
    exact IsIso.inv_hom_id_assoc α (F.map a)
  have hmr : m ≫ q = b := by
    apply ff.map_injective
    change F.map (m ≫ q) = F.map b
    rw [F.map_comp, hm, Category.assoc, ← uncurry_natural_right, hr, uncurry_curry]
    exact IsIso.inv_hom_id_assoc β (F.map b)
  refine ⟨m, hml, hmr, fun x ↦ ?_⟩
  have hPoint : lift (SSet.const (opObjEquiv.symm x)) (𝟙 (Δ[1] : SSet.{u})) ≫ β =
      opEdgeMap (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))) := by
    have hProj : opEdgeMap (𝟙 (Δ[1] : SSet.{u})) = e₁ := by simp [opEdgeMap, e₁]
    apply (cancel_mono (c Δ[1])).1
    rw [Category.assoc]
    dsimp only [β]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    change _ = opEdgeMap (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A _
    rw [opEdgeMap_lift_const, hProj]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        lift_snd, lift_snd, Category.id_comp]
  change IsCartesianEdge (F.map q) (opEdgeMap (lift (SSet.const x) (𝟙 _) ≫ m))
  rw [opEdgeMap_comp, hm]
  have hmEval : opEdgeMap (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))) ≫ inv β ≫ uncurry l =
      lift (SSet.const (opObjEquiv.symm x)) (𝟙 _) ≫ uncurry l := by
    rw [← Category.assoc]
    exact congrArg (· ≫ uncurry l) ((IsIso.eq_comp_inv β).2 hPoint).symm
  rw [hmEval, ← comp_evalAtVertex]
  exact (isCartesianEdge_ihom_map_iff hq (F.obj A) l).1 hCart _

set_option backward.isDefEq.respectTransparency false in
/-- Transfer a solution between the two monomorphisms in a categorical
equivalence of arrows, keeping the originally prescribed top map. -/
private theorem exists_lift_and_coherentHomotopy_of_categoricalComparison {A₀ B₀ A B : SSet.{u}}
    [B.Quasicategory] {i₀ : A₀ ⟶ B₀} [Mono i₀] {i : A ⟶ B} [Mono i]
    {v : A₀ ⟶ A} {w : B₀ ⟶ B} (hvw : i₀ ≫ w = v ≫ i)
    (hv : categoricalEquivalences v) (hw : categoricalEquivalences w)
    {q : Y ⟶ Z} (hq : IsCocartesianFibration q) {a : A ⟶ Y} {b : B ⟶ Z}
    (sq : CommSq a i q b) (l₀ : B₀ ⟶ Y)
    (hl₁ : i₀ ≫ l₀ = v ≫ a) (hl₂ : l₀ ≫ q = w ≫ b) :
    ∃ (l : sq.LiftStruct) (H : B₀ ⊗ coherentIso.{u} ⟶ Y),
      lift (𝟙 B₀) (SSet.const coherentIso.x₀) ≫ H = l₀ ∧
      lift (𝟙 B₀) (SSet.const coherentIso.x₁) ≫ H = w ≫ l.l ∧
      H ≫ q = fst B₀ coherentIso ≫ w ≫ b := by
  let P := pushout i₀ v
  let r : P ⟶ B := pushout.desc w i hvw
  let f : P ⟶ Y := pushout.desc l₀ a hl₁
  have hr : categoricalEquivalences r := by
    have hi₀ : categoricalEquivalences (pushout.inl i₀ v) :=
      categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout i₀ v).flip hv
    exact categoricalEquivalences.of_precomp _ _ hi₀ (by simpa [r] using hw)
  let D := MorphismProperty.factorizationData (MorphismProperty.monomorphisms SSet.{u})
    (MorphismProperty.monomorphisms SSet.{u}).rlp r
  have hdp : categoricalEquivalences D.p := categoricalEquivalence_of_rlp_monomorphisms D.hp
  have hdi : categoricalAnodyneExtensions D.i := ⟨D.hi,
    categoricalEquivalences.of_postcomp _ _ hdp (by rw [D.fac]; exact hr)⟩
  let s : CommSq f D.i q (D.p ≫ b) := ⟨by
    rw [← Category.assoc, D.fac]
    apply pushout.hom_ext
    · simpa [f, r] using hl₂
    · simpa [f, r] using sq.w⟩
  let : HasLiftingProperty i D.p := D.hp i inferInstance
  let t : CommSq (pushout.inr i₀ v ≫ D.i) i D.p (𝟙 B) := ⟨by simp [D.fac, r]⟩
  let : s.HasLift := by
    let : InnerFibration D.p := (innerFibration_iff _).2 fun _ _ j hj ↦
      D.hp j (by rcases hj with ⟨j, h₀, hn⟩; infer_instance)
    let : D.Z.Quasicategory := quasicategory_of_innerFibration D.p
    exact hasLift_of_cocartesian s hdi hq
  let l : sq.LiftStruct := ⟨t.lift ≫ s.lift, by
    rw [← Category.assoc, t.fac_left, Category.assoc, s.fac_left]
    simp [f], by
    rw [Category.assoc, s.fac_right, ← Category.assoc, t.fac_right, Category.id_comp]⟩
  have hf₀ : (pushout.inl i₀ v ≫ D.i) ≫ D.p = w := by simp [D.fac, r]
  have hf₁ : (w ≫ t.lift) ≫ D.p = w := by simp
  obtain ⟨H, h₀, h₁, hH⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms D.hp hf₀ hf₁
  refine ⟨l, H ≫ s.lift, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc, s.fac_left]
    simp [f]
  · rw [← Category.assoc, h₁, Category.assoc]
  · rw [Category.assoc, s.fac_right, ← Category.assoc, hH, Category.assoc]

/-- The actual postcomposition map is an inner fibration. -/
theorem innerFibration_postcompose (p : X ⟶ S) (q : Y ⟶ Z)
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q) :
    InnerFibration (postcompose p q) := by
  apply (innerFibration_iff _).2
  intro _ _ _ ⟨i, hi, hiLast⟩
  constructor
  intro a b sq
  let k := b ≫ (exponential p Z).hom
  have hP : IsCartesianFibration (pullback.snd p k) :=
    HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p k) hp
  let : InnerFibration (pullback.snd p k) := hP.innerFibration
  let : (pullback p k).Quasicategory := quasicategory_of_innerFibration (pullback.snd p k)
  exact (hasLift_iff_transposeSquare sq).2
    (hasLift_of_cocartesian (transposeSquare sq)
      (categoricalAnodyneExtensions_pullbackRestriction_innerHorn p hp k i hi hiLast) hq)

private theorem comp_transposeEquiv_eq {p : X ⟶ S} {K L T : SSet.{u}}
    {k : K ⟶ S} {l : L ⟶ S} (a : Over.mk k ⟶ exponential p Y)
    (b : Over.mk l ⟶ exponential p Y)
    (r : T ⟶ pullback p k) (s : T ⟶ pullback p l)
    (h₁ : r ≫ pullback.fst p k = s ≫ pullback.fst p l)
    (h₂ : r ≫ pullback.snd p k ≫ a.left = s ≫ pullback.snd p l ≫ b.left) :
    r ≫ transposeEquiv p k Y a = s ≫ transposeEquiv p l Y b := by
  rw [transposeEquiv_eq, transposeEquiv_eq, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.whiskerLeft_left_fst]
    exact h₁
  · simp only [Category.assoc, Over.whiskerLeft_left_snd]
    exact h₂

/-- Transport the transpose of a slice arrow along the structural equality of its underlying map. -/
theorem simplexTranspose_comp_eq {p : X ⟶ S} {K T : SSet.{u}} {k : K ⟶ S}
    (b : Over.mk k ⟶ exponential p Y)
    (r : T ⟶ pullback p (b.left ≫ (exponential p Y).hom))
    (s : T ⟶ pullback p k)
    (h₁ : r ≫ pullback.fst _ _ = s ≫ pullback.fst _ _)
    (h₂ : r ≫ pullback.snd _ _ = s ≫ pullback.snd _ _) :
    r ≫ simplexTranspose p b.left = s ≫ transposeEquiv p k Y b := by
  let k' := b.left ≫ (exponential p Y).hom
  let b' : Over.mk k' ⟶ exponential p Y := Over.homMk b.left rfl
  change r ≫ transposeEquiv p k' Y b' = s ≫ transposeEquiv p k Y b
  apply comp_transposeEquiv_eq b' b r s h₁
  change r ≫ pullback.snd p k' ≫ b.left = s ≫ pullback.snd p k ≫ b.left
  rw [← Category.assoc, ← Category.assoc, h₂]

set_option backward.isDefEq.respectTransparency false in
theorem hasLift_firstOuterHorn_of_isSpecialEdge {p : X ⟶ S} {q : Y ⟶ Z}
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q) (n : ℕ)
    {a : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ (exponential p Y).left}
    {b : (Δ[0 + n + 2] : SSet.{u}) ⟶ (exponential p Z).left}
    (sq : CommSq a (horn (0 + n + 2) 0).ι (postcompose p q) b)
    (ha : IsSpecialEdge p q (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ a)) : sq.HasLift := by
  let j := (horn.{u} (0 + n + 2) 0).ι
  let k := b ≫ (exponential p Z).hom
  let P := pullback.snd p k
  let pb := (isPullback_pullbackRestriction p j k).flip
  let : Mono (pullbackRestriction p j k) := pb.mono_fst_of_mono
  have hP : IsCartesianFibration P :=
    HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p k) hp
  let : InnerFibration P := hP.innerFibration
  let : (pullback p k).Quasicategory := quasicategory_of_innerFibration P
  obtain ⟨D, f, hf⟩ := exists_cartesianMappingSimplexQuasiEquivalence hP
  let proj := cartesianMappingSimplexProjection D
  let i₀ := pullback.fst proj j
  let : Mono i₀ := (IsPullback.of_hasPullback proj j).mono_fst_of_mono
  let v := baseChangeMap hf.overBase j ≫ pb.isoPullback.inv
  have hvw : i₀ ≫ f = v ≫ pullbackRestriction p j k := by
    change pullback.fst proj j ≫ f = (baseChangeMap hf.overBase j ≫ pb.isoPullback.inv) ≫ _
    rw [Category.assoc, pb.isoPullback_inv_fst, baseChangeMap_fst]
  have hv : categoricalEquivalences v := categoricalEquivalences.comp_mem _ _
    (hf.categoricalEquivalences_baseChangeMap j) (categoricalEquivalences.of_isIso _)
  let aa : Over.mk (j ≫ k) ⟶ exponential p Y := Over.homMk a (square_overBase sq)
  let aT := transposeEquiv p (j ≫ k) Y aa
  let bT := simplexTranspose p b
  let sqT := transposeSquare sq
  let u := finalProductRestriction D j
  let d := cartesianMappingSimplexFinalProductMap D
  let A := D.obj (op (Fin.last (0 + n + 2)))
  have hface : stdSimplex.face {Fin.last (0 + n + 2)}ᶜ ≤ Subcomplex.range j := by
    intro m z hz
    exact ⟨⟨z, face_le_horn _ 0 (by simp) m hz⟩, rfl⟩
  let po := isPushout_finalProductRestriction D j hface
  let sqProduct : CommSq (u ≫ v ≫ aT) (A ◁ j) q (d ≫ f ≫ bT) := ⟨by
    rw [Category.assoc, Category.assoc, sqT.w, ← Category.assoc v,
      ← hvw, ← Category.assoc u, ← Category.assoc u, po.w]
    simp only [Category.assoc]
    rfl⟩
  have hPoint (x : A _⦋0⦌) : IsCocartesianEdge q
      (lift (SSet.const x) (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) ≫ u ≫ v ≫ aT) := by
    let m := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n
    let t : (Δ[1] : SSet.{u}) ⟶ A ⊗ (Λ[0 + n + 2, 0] : SSet.{u}) :=
      lift (SSet.const x) m
    let e := m ≫ a
    let s := t ≫ u ≫ v
    have hProjection : s ≫ pullback.snd p (j ≫ k) = m := by
      change t ≫ u ≫ (baseChangeMap hf.overBase j ≫ pb.isoPullback.inv) ≫
        pullback.snd p (j ≫ k) = m
      simp only [Category.assoc, pb.isoPullback_inv_snd]
      have hv₂ : baseChangeMap hf.overBase j ≫ pullback.snd (pullback.snd p k) j =
          pullback.snd proj j := baseChangeMap_snd _ _
      rw [hv₂]
      change t ≫ finalProductRestriction D j ≫ pullback.snd proj j = m
      exact (congrArg (t ≫ ·) (finalProductRestriction_snd D j)).trans (lift_snd _ _)
    have hMark : t ≫ u ≫ i₀ ∈ cartesianMappingSimplexMarkedEdges D := by
      change t ≫ (u ≫ pullback.fst proj j) ∈ cartesianMappingSimplexMarkedEdges D
      rw [po.w, ← Category.assoc]
      apply (MarkedSSet.markedCartesianMappingSimplexFinalProductMap D).map_mem
      exact ⟨⟨x, by dsimp only [t]; simp⟩, trivial⟩
    have hCartP : IsCartesianEdge P (s ≫ pullbackRestriction p j k) := by
      change IsCartesianEdge P ((t ≫ u ≫ v) ≫ pullbackRestriction p j k)
      rw [Category.assoc, Category.assoc, ← hvw]
      simpa only [Category.assoc] using hf.carriesMarked _ hMark
    have hCart : IsCartesianEdge p (s ≫ pullback.fst p (j ≫ k)) := by
      simpa only [Category.assoc, pullbackRestriction_fst] using
        (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p k) _).1 hCartP
    let s' : (Δ[1] : SSet.{u}) ⟶ pullback p (e ≫ (exponential p Y).hom) :=
      pullback.lift (s ≫ pullback.fst p (j ≫ k)) (𝟙 _) (by
        rw [Category.id_comp, Category.assoc, pullback.condition, ← Category.assoc, hProjection]
        change m ≫ j ≫ k = (m ≫ a) ≫ (exponential p Y).hom
        rw [Category.assoc, square_overBase sq])
    have hs' : s' ≫ pullback.fst p (e ≫ (exponential p Y).hom) =
        s ≫ pullback.fst p (j ≫ k) := pullback.lift_fst _ _ _
    have ht' : s' ≫ pullback.snd p (e ≫ (exponential p Y).hom) ≫ e =
        s ≫ pullback.snd p (j ≫ k) ≫ a := by
      rw [← Category.assoc, ← Category.assoc, pullback.lift_snd, Category.id_comp]
      exact (congrArg (· ≫ a) hProjection).symm
    have hLift := ha s' (hs'.symm ▸ hCart)
    have hTranspose := comp_transposeEquiv_eq (Over.homMk e rfl) aa s' s hs' ht'
    change IsCocartesianEdge q (t ≫ u ≫ v ≫ aT)
    rw [← Category.assoc t, ← Category.assoc]
    change IsCocartesianEdge q (s ≫ transposeEquiv p (j ≫ k) Y aa)
    rw [← hTranspose]
    exact hLift
  obtain ⟨l⟩ := (hasLift_product_firstOuterHorn hq n sqProduct hPoint).exists_lift
  let l₀ := po.desc (v ≫ aT) l.l (by simpa only [Category.assoc] using l.fac_left.symm)
  have hl₁ : i₀ ≫ l₀ = v ≫ aT := po.inl_desc _ _ _
  have hl₂ : l₀ ≫ q = f ≫ bT := by
    apply po.hom_ext
    · rw [← Category.assoc, hl₁, Category.assoc, sqT.w]
      change v ≫ pullbackRestriction p j k ≫ bT = i₀ ≫ f ≫ bT
      rw [← Category.assoc, ← hvw, Category.assoc]
    · rw [← Category.assoc, po.inr_desc, l.fac_right]
  apply (hasLift_iff_transposeSquare sq).2
  obtain ⟨l', _⟩ := exists_lift_and_coherentHomotopy_of_categoricalComparison hvw hv
    (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence hf) hq sqT l₀ hl₁ hl₂
  exact ⟨⟨l'⟩⟩

/-- Sending each Cartesian edge in the literal source pullback to a
coCartesian edge suffices for coCartesian postcomposition. -/
theorem isCocartesianEdge_of_isSpecialEdge {p : X ⟶ S} {q : Y ⟶ Z}
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q)
    {e : (Δ[1] : SSet.{u}) ⟶ (exponential p Y).left} (he : IsSpecialEdge p q e) :
    IsCocartesianEdge (postcompose p q) e := by
  apply (isCocartesianEdge_iff_shared _ _).2
  apply (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n a b sq h
  apply hasLift_firstOuterHorn_of_isSpecialEdge hp hq n sq
  rw [h]
  exact he

/-- CoCartesian edges of a coCartesian fibration are preserved and reflected by base change. -/
theorem isCocartesianEdge_iff_of_isPullback
    {A B C D : SSet.{u}} {r : A ⟶ B} {p : A ⟶ C} {q : B ⟶ D} {t : C ⟶ D}
    (hq : IsCocartesianFibration q) (pb : IsPullback r p q t) (e : (Δ[1] : SSet.{u}) ⟶ A) :
    IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ r) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  change IsCartesianEdge (SSet.opFunctor.map p) (opEdgeMap e) ↔
    IsCartesianEdge (SSet.opFunctor.map q) (opEdgeMap (e ≫ r))
  rw [opEdgeMap_comp]
  exact IsCartesianFibration.isCartesianEdge_iff_of_isPullback hq (pb.map _) _

private theorem isCocartesianFibration_pullback_snd {K : SSet.{u}} (q : Y ⟶ Z)
    (hq : IsCocartesianFibration q) (k : K ⟶ Z) : IsCocartesianFibration (pullback.snd q k) :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback q k)
      ((isCocartesianFibration_iff_shared q).1 hq))

private theorem isCocartesianEdge_comp_of_invStruct {A : SSet.{u}} [A.Quasicategory]
    {q : Y ⟶ Z} (hq : IsCocartesianFibration q) (l : A ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ A)
    (h : Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct) : IsCocartesianEdge q (e ≫ l) := by
  let k := l ≫ q
  let l' := pullback.lift l (𝟙 A) (Category.id_comp k).symm
  let Q := pullback.snd q k
  let : InnerFibration Q := (innerFibration_iff _).2
    (((isCocartesianFibration_iff_shared Q).1 (isCocartesianFibration_pullback_snd q hq k)).1)
  have he : IsCocartesianEdge Q (e ≫ l') := (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct Q _
      ⟨(h.some.map l').ofEq (yonedaEquiv_comp e l').symm⟩)
  simpa [l'] using (isCocartesianEdge_iff_of_isPullback hq
    (IsPullback.of_hasPullback q k) _).1 he

private theorem isCocartesianEdge_last_iff_long {q : Y ⟶ Z} (hq : IsCocartesianFibration q)
    (σ : (Δ[2] : SSet.{u}) ⟶ Y) (h : IsCocartesianEdge q (stdSimplex.δ 2 ≫ σ)) :
    IsCocartesianEdge q (stdSimplex.δ 0 ≫ σ) ↔ IsCocartesianEdge q (stdSimplex.δ 1 ≫ σ) := by
  let k := σ ≫ q
  let P := IsPullback.of_hasPullback q k
  let s := pullback.lift σ (𝟙 _) (Category.id_comp k).symm
  let Q := pullback.snd q k
  let : InnerFibration Q := (innerFibration_iff _).2
    (((isCocartesianFibration_iff_shared Q).1 (isCocartesianFibration_pullback_snd q hq k)).1)
  have hFace (i : Fin 3) : IsCocartesianEdge Q (stdSimplex.δ i ≫ s) ↔
      IsCocartesianEdge q (stdSimplex.δ i ≫ σ) := by
    simpa [s] using isCocartesianEdge_iff_of_isPullback hq P (stdSimplex.δ i ≫ s)
  have hs := (isCocartesianEdge_iff_shared _ _).1 ((hFace 2).2 h)
  have hCancel := LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    Q s hs
  exact (hFace 0).symm.trans ((isCocartesianEdge_iff_shared _ _).trans
    (hCancel.trans ((isCocartesianEdge_iff_shared _ _).symm.trans (hFace 1))))

private theorem invStruct_of_isCartesianEdge_of_degenerate {A B : SSet.{u}}
    [B.Quasicategory] {p : A ⟶ B} (hp : IsCartesianFibration p)
    {e : (Δ[1] : SSet.{u}) ⟶ A} (h : IsCartesianEdge p e)
    {x : B _⦋0⦌} (hx : e ≫ p = SSet.const x) :
    Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  let : InnerFibration p := hp.innerFibration
  let w := Edge.mk' (yonedaEquiv e)
  apply LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map p w
  · rw [show yonedaEquiv.symm w.edge = e from Equiv.symm_apply_apply _ _]
    exact (isCartesianEdge_iff_shared _ _).1 h
  · refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
    change B.σ 0 x = p.app _ (yonedaEquiv e)
    rw [← yonedaEquiv_comp, hx]
    rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]

private theorem isCocartesianEdge_of_coherentHomotopy {q : Y ⟶ Z} (hq : IsCocartesianFibration q)
    (H : (Δ[1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ Y)
    (h : IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₀) ≫ H)) :
    IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₁) ≫ H) := by
  let γ : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  let a := stdSimplex.σ.{u} (0 : Fin 2)
  let b := stdSimplex.σ.{u} (1 : Fin 2)
  let t₀ := lift b (a ≫ γ)
  let t₁ := lift a (b ≫ γ)
  have hi : ∀ i : Fin 2, IsCocartesianEdge q
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) γ ≫ H) := by
    intro i
    let m : coherentIso.{u} ⟶ Y := lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H
    have hm : γ ≫ m = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) γ ≫ H := by
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    rw [← hm]
    exact isCocartesianEdge_comp_of_invStruct hq m γ
      ⟨coherentIso.invStructHom.ofEq (Equiv.apply_symm_apply _ _).symm⟩
  have hg₀ : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ t₀ =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₀) := by
    rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc]
    have hδb : stdSimplex.δ (2 : Fin 3) ≫ b = 𝟙 (Δ[1] : SSet.{u}) := by decide
    have hδa : stdSimplex.δ (2 : Fin 3) ≫ a =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by decide
    rw [hδb, hδa, SSet.const_comp]
    congr 2
  have hg₁ : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ t₁ =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₁) := by
    rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc]
    have hδa : stdSimplex.δ (0 : Fin 3) ≫ a = 𝟙 (Δ[1] : SSet.{u}) := by decide
    have hδb : stdSimplex.δ (0 : Fin 3) ≫ b =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by decide
    rw [hδa, hδb, SSet.const_comp]
    congr 2
  have hv₁ : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ t₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) γ := by
    rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc]
    congr 1
    decide
  have hv₀ : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ t₁ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) γ := by
    rw [CartesianMonoidalCategory.comp_lift, ← Category.assoc]
    congr 1
    · decide
    · rw [show stdSimplex.δ (2 : Fin 3) ≫ b = 𝟙 (Δ[1] : SSet.{u}) by decide,
        Category.id_comp]
  have hDiag : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ t₀ =
      stdSimplex.δ 1 ≫ t₁ := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
      ← Category.assoc, ← Category.assoc]
    have hd : stdSimplex.δ (1 : Fin 3) ≫ a = stdSimplex.δ (1 : Fin 3) ≫ b := by decide
    rw [hd]
  have hA : IsCocartesianEdge q (stdSimplex.δ 2 ≫ (t₀ ≫ H)) := by
    rwa [← Category.assoc, hg₀]
  have hB : IsCocartesianEdge q (stdSimplex.δ 0 ≫ (t₀ ≫ H)) := by
    rw [← Category.assoc, hv₁]
    exact hi 1
  have hC : IsCocartesianEdge q (stdSimplex.δ 2 ≫ (t₁ ≫ H)) := by
    rw [← Category.assoc, hv₀]
    exact hi 0
  have hD := (isCocartesianEdge_last_iff_long hq (t₀ ≫ H) hA).1 hB
  rw [← Category.assoc, hDiag, Category.assoc] at hD
  simpa only [← Category.assoc, hg₁] using (isCocartesianEdge_last_iff_long hq (t₁ ≫ H) hC).2 hD

private theorem stdEdge_eq_id_or_const (e : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    e = 𝟙 _ ∨ ∃ x : (Δ[1] : SSet.{u}) _⦋0⦌, e = SSet.const x := by
  obtain ⟨f, rfl⟩ := stdSimplex.map_surjective e
  have hFin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have he₀ := hFin (f.toOrderHom 0)
  have he₁ := hFin (f.toOrderHom 1)
  rcases he₀ with h₀ | h₀ <;> rcases he₁ with h₁ | h₁
  · right
    refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
    rw [show f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 from SimplexCategory.Hom.ext_one_left _ _ h₀ h₁]
    rfl
  · left
    rw [show f = 𝟙 _ from SimplexCategory.Hom.ext_one_left _ _ h₀ h₁]
    exact stdSimplex.map_id _
  · have hle := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [h₀, h₁] at hle
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle |>.elim
  · right
    refine ⟨stdSimplex.obj₀Equiv.symm 1, ?_⟩
    rw [show f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 from SimplexCategory.Hom.ext_one_left _ _ h₀ h₁]
    rfl

private theorem essSurj_of_categoricalEquivalences_to_quasicategory {A B : SSet.{u}}
    [B.Quasicategory] {f : A ⟶ B} (hf : categoricalEquivalences f) :
    (mapHomotopyCategory f).EssSurj := by
  let F := MorphismProperty.factorizationData innerAnodyneExtensions innerFibrations f
  let : InnerFibration F.p := (innerFibration_iff _).2 F.hp
  let : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  have hF : categoricalEquivalences F.p :=
    categoricalEquivalences.of_precomp _ _ F.hi.categoricalEquivalence (by rw [F.fac]; exact hf)
  let : (mapHomotopyCategory F.p).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hF
  let : (mapHomotopyCategory F.i).EssSurj := ⟨fun y ↦ by
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨x, hx⟩ := F.hi.bijective_app_zero.2 y
    refine ⟨HomotopyCategory.mk x, ⟨eqToIso ?_⟩⟩
    exact congrArg HomotopyCategory.mk hx⟩
  rw [← F.fac]
  change ((hoFunctor.map (F.i ≫ F.p)).toFunctor).EssSurj
  rw [hoFunctor.map_comp]
  exact inferInstanceAs ((mapHomotopyCategory F.i ⋙ mapHomotopyCategory F.p).EssSurj)

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianEdge_all_of_markedMappingSimplex {B : SSet.{u}}
    {P : B ⟶ Δ[1]} {q : Y ⟶ Z} (hq : IsCocartesianFibration q)
    (l : B ⟶ Y) {D : (Fin 2)ᵒᵖ ⥤ SSet.{u}} {f : cartesianMappingSimplex D ⟶ B}
    (hf : IsCartesianMappingSimplexQuasiEquivalence D P f)
    (h : ∀ x : (D.obj (op (Fin.last 1))) _⦋0⦌, IsCocartesianEdge q
      (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ cartesianMappingSimplexFinalProductMap D ≫ f ≫ l))
    (e : (Δ[1] : SSet.{u}) ⟶ B) (he : IsCartesianEdge P e) :
    IsCocartesianEdge q (e ≫ l) := by
  have hP : IsCartesianFibration P := (isCartesianFibration_iff_shared P).2 hf.cartesian
  let : InnerFibration P := hP.innerFibration
  let : B.Quasicategory := quasicategory_of_innerFibration P
  rcases stdEdge_eq_id_or_const (e ≫ P) with hBase | ⟨z, hz⟩
  · let s := stdSimplex.δ.{u} (0 : Fin 2)
    have hs : s = cartesianMappingSimplexVertexMap (1 : Fin 2) := by
      exact congrArg stdSimplex.map (by decide)
    have hFiber : categoricalEquivalences (baseChangeMap hf.overBase s) := by
      rw [hs]
      have hCmp : (cartesianMappingSimplexVertexFiberIso D (1 : Fin 2)).inv ≫
          baseChangeMap hf.overBase (cartesianMappingSimplexVertexMap 1) =
          cartesianMappingSimplexFiberComparison D P f hf.overBase 1 := by
        apply pullback.hom_ext <;> simp
      exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _)
        (hCmp.symm ▸ hf.fiberwise 1)
    let : (pullback P s).Quasicategory := quasicategory_of_innerFibration (pullback.snd P s)
    let : (mapHomotopyCategory (baseChangeMap hf.overBase s)).EssSurj :=
      essSurj_of_categoricalEquivalences_to_quasicategory hFiber
    obtain ⟨x, ε, hx, hε, hsrc, hεtgt, hεbase⟩ :=
      hP.exists_vertical_cartesian_edge_of_fiber_essSurj hf.overBase
        (s := s) (y := s ≫ e) (by simp [s, Category.assoc, hBase]) inferInstance
    obtain ⟨⟨g, z⟩, hxY⟩ := SSet.yonedaEquiv.symm.surjective x
    let m := cartesianMappingSimplexFinalProductMap D
    have hg : g = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      have hx' := congrArg SSet.yonedaEquiv hx
      rw [← hxY, SSet.yonedaEquiv_comp] at hx'
      simp only [Equiv.apply_symm_apply] at hx'
      change stdSimplex.objEquiv.symm g = SSet.yonedaEquiv s at hx'
      rw [hs, SSet.yonedaEquiv_map] at hx'
      exact stdSimplex.objEquiv.symm.injective hx'
    subst g
    let z' : (D.obj (op (Fin.last 1))) _⦋0⦌ := z
    let t : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D :=
      lift (SSet.const z') (𝟙 _) ≫ m
    have ht : t ∈ cartesianMappingSimplexMarkedEdges D :=
      (MarkedSSet.markedCartesianMappingSimplexFinalProductMap D).map_mem
        ⟨⟨_, (lift_fst _ _).symm⟩, trivial⟩
    have htBase : t ≫ f ≫ P = 𝟙 _ := by
      dsimp only [t, m]
      rw [Category.assoc, hf.overBase]
      exact (congrArg (lift (SSet.const z') (𝟙 (Δ[1] : SSet.{u})) ≫ ·)
        (cartesianMappingSimplexFinalProductMap_projection D)).trans (lift_snd _ _)
    have htgt : s ≫ t = x := by
      apply SSet.yonedaEquiv.injective
      dsimp only [t]
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
        SSet.yonedaEquiv_comp, ← hxY]
      simp only [Equiv.apply_symm_apply]
      have hpair : SSet.yonedaEquiv (lift (SSet.const z') s) = (z', SSet.yonedaEquiv s) := by
        apply Prod.ext
        · calc
            _ = SSet.yonedaEquiv (lift (SSet.const z') s ≫ fst _ _) :=
              (SSet.yonedaEquiv_comp _ _).symm
            _ = _ := by rw [lift_fst, SSet.yonedaEquiv_const]
        · calc
            _ = SSet.yonedaEquiv (lift (SSet.const z') s ≫ snd _ _) :=
              (SSet.yonedaEquiv_comp _ _).symm
            _ = _ := by rw [lift_snd]
      rw [hpair, cartesianMappingSimplexFinalProductMap_app, hs, SSet.yonedaEquiv_map,
        Equiv.apply_symm_apply]
      have hid : (homOfLE (Fin.le_last (Fin.last 1))).op = 𝟙 _ := Subsingleton.elim _ _
      have hZ : (D.map (homOfLE (Fin.le_last (Fin.last 1))).op).app (op ⦋0⦌) z' = z' := by
        rw [hid, D.map_id]
        rfl
      change (⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1,
        (D.map (homOfLE (Fin.le_last (Fin.last 1))).op).app (op ⦋0⦌) z'⟩ :
          (cartesianMappingSimplex D) _⦋0⦌) = ⟨_, z⟩
      rw [hZ]
    have hlift : ∀ w : (Δ[1] : SSet.{u}) ⟶ Δ[1], IsCartesianEdge (𝟙 _) w →
        IsCartesianEdge P (w ≫ (t ≫ f)) := by
      intro w _
      rcases stdEdge_eq_id_or_const w with rfl | ⟨z, rfl⟩
      · rw [Category.id_comp]
        exact hf.carriesMarked t ht
      · rw [SSet.const_comp]
        exact hP.isCartesianEdge_const _
    obtain ⟨u, t₁, t₂, _, _, hu, ht₁first, ht₁last, _, _, ht₂last, ht₂long, _, hv, hvBase⟩ :=
      (isCartesianFibration_of_isIso (𝟙 (Δ[1] : SSet.{u}))).exists_cartesian_comparison_triangles
        hP htBase hlift he hε (x := s)
        (by rw [hsrc, ← Category.assoc, htgt])
        hεtgt
        (by rw [hεbase, hBase, Category.comp_id])
    have huId : u = 𝟙 _ := by simpa [hBase] using hu
    have hFirst : IsCocartesianEdge q (stdSimplex.δ 2 ≫ (t₁ ≫ l)) := by
      rw [← Category.assoc, ht₁first, huId, Category.id_comp, Category.assoc]
      simpa only [t, m, Category.assoc] using h z'
    have hLast : IsCocartesianEdge q (stdSimplex.δ 0 ≫ (t₁ ≫ l)) := by
      rw [← Category.assoc, ht₁last]
      apply isCocartesianEdge_comp_of_invStruct hq
      apply invStruct_of_isCartesianEdge_of_degenerate hP hε
        (x := stdSimplex.obj₀Equiv.symm 1)
      rw [hεbase]
      change stdSimplex.σ 0 ≫ stdSimplex.δ 0 = _
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hLong := (isCocartesianEdge_last_iff_long hq (t₁ ≫ l) hFirst).1 hLast
    have hV : IsCocartesianEdge q (stdSimplex.δ 2 ≫ (t₂ ≫ l)) := by
      rw [← Category.assoc]
      apply isCocartesianEdge_comp_of_invStruct hq
      apply invStruct_of_isCartesianEdge_of_degenerate hP hv
        (x := stdSimplex.obj₀Equiv.symm 0)
      rw [hvBase, hBase, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.comp_const]
    have hLong₂ : IsCocartesianEdge q (stdSimplex.δ 1 ≫ (t₂ ≫ l)) := by
      rw [← Category.assoc, ht₂long, Category.assoc]
      exact hLong
    simpa only [← Category.assoc, ht₂last] using
      (isCocartesianEdge_last_iff_long hq (t₂ ≫ l) hV).2 hLong₂
  · exact isCocartesianEdge_comp_of_invStruct hq l e
      (invStruct_of_isCartesianEdge_of_degenerate hP he hz)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_specialLift {p : X ⟶ S} {q : Y ⟶ Z}
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q)
    (x : (Δ[0] : SSet.{u}) ⟶ (exponential p Y).left)
    (g : (Δ[1] : SSet.{u}) ⟶ (exponential p Z).left)
    (hx : x ≫ postcompose p q = stdSimplex.δ 1 ≫ g) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ (exponential p Y).left,
      stdSimplex.δ 1 ≫ e = x ∧ e ≫ postcompose p q = g ∧ IsSpecialEdge p q e := by
  let j := stdSimplex.δ.{u} (1 : Fin 2)
  let sq : CommSq x j (postcompose p q) g := ⟨hx⟩
  let k := g ≫ (exponential p Z).hom
  let P := pullback.snd p k
  let pb := (isPullback_pullbackRestriction p j k).flip
  let : Mono (pullbackRestriction p j k) := pb.mono_fst_of_mono
  have hP : IsCartesianFibration P :=
    HigherToposTheory.isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p k) hp
  let : InnerFibration P := hP.innerFibration
  let : (pullback p k).Quasicategory := quasicategory_of_innerFibration P
  obtain ⟨D, f, hf⟩ := exists_cartesianMappingSimplexQuasiEquivalence hP
  let proj := cartesianMappingSimplexProjection D
  let i₀ := pullback.fst proj j
  let : Mono i₀ := (IsPullback.of_hasPullback proj j).mono_fst_of_mono
  let v := baseChangeMap hf.overBase j ≫ pb.isoPullback.inv
  have hvw : i₀ ≫ f = v ≫ pullbackRestriction p j k := by
    change pullback.fst proj j ≫ f = (baseChangeMap hf.overBase j ≫ pb.isoPullback.inv) ≫ _
    rw [Category.assoc, pb.isoPullback_inv_fst, baseChangeMap_fst]
  have hv : categoricalEquivalences v := categoricalEquivalences.comp_mem _ _
    (hf.categoricalEquivalences_baseChangeMap j) (categoricalEquivalences.of_isIso _)
  let aa : Over.mk (j ≫ k) ⟶ exponential p Y := Over.homMk x (square_overBase sq)
  let aT := transposeEquiv p (j ≫ k) Y aa
  let bT := simplexTranspose p g
  let sqT := transposeSquare sq
  let u := finalProductRestriction D j
  let d := cartesianMappingSimplexFinalProductMap D
  let A := D.obj (op (Fin.last 1))
  have hface : stdSimplex.face {Fin.last 1}ᶜ ≤ Subcomplex.range j := by
    rw [show Fin.last 1 = (1 : Fin 2) from rfl]
    exact le_of_eq (stdSimplex.range_δ 1).symm
  let po := isPushout_finalProductRestriction D j hface
  let sqProduct : CommSq (u ≫ v ≫ aT) (A ◁ j) q (d ≫ f ≫ bT) := ⟨by
    rw [Category.assoc, Category.assoc, sqT.w, ← Category.assoc v,
      ← hvw, ← Category.assoc u, ← Category.assoc u, po.w]
    simp only [Category.assoc]
    rfl⟩
  obtain ⟨m, hmLeft, hmRight, hmCart⟩ := exists_product_cocartesianLift hq sqProduct
  let l₀ := po.desc (v ≫ aT) m (by simpa only [Category.assoc] using hmLeft.symm)
  have hl₁ : i₀ ≫ l₀ = v ≫ aT := po.inl_desc _ _ _
  have hl₂ : l₀ ≫ q = f ≫ bT := by
    apply po.hom_ext
    · rw [← Category.assoc, hl₁, Category.assoc, sqT.w]
      change v ≫ pullbackRestriction p j k ≫ bT = i₀ ≫ f ≫ bT
      rw [← Category.assoc, ← hvw, Category.assoc]
    · rw [← Category.assoc, po.inr_desc, hmRight]
  obtain ⟨l, H, hH₀, hH₁, _⟩ := exists_lift_and_coherentHomotopy_of_categoricalComparison hvw hv
    (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence hf) hq sqT l₀ hl₁ hl₂
  let E : Over.mk k ⟶ exponential p Y := (transposeEquiv p k Y).symm l.l
  let e := E.left
  have hE : transposeEquiv p k Y E = l.l := Equiv.apply_symm_apply _ _
  have hELeft : (Over.homMk j rfl : Over.mk (j ≫ k) ⟶ Over.mk k) ≫ E = aa := by
    apply (transposeEquiv p (j ≫ k) Y).injective
    rw [transposeEquiv_precompose, hE]
    exact l.fac_left
  have hERight : E ≫ postcomposeOver p q = Over.homMk g rfl := by
    apply (transposeEquiv p k Z).injective
    rw [transposeEquiv_postcompose, hE]
    exact l.fac_right
  refine ⟨e, congrArg (fun f ↦ f.left) hELeft, congrArg (fun f ↦ f.left) hERight, ?_⟩
  have hEval (x : A _⦋0⦌) :
      IsCocartesianEdge q (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ d ≫ f ≫ l.l) := by
    let t := lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ d
    let H' := (t ▷ coherentIso.{u}) ≫ H
    have hEnd (y : coherentIso.{u} _⦋0⦌) :
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H' =
          t ≫ lift (𝟙 (cartesianMappingSimplex D)) (SSet.const y) ≫ H := by
      dsimp only [H']
      rw [← Category.assoc, ← Category.assoc t]
      congr 1
    have hc : IsCocartesianEdge q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₀) ≫ H') := by
      rw [hEnd, hH₀]
      change IsCocartesianEdge q ((lift (SSet.const x) (𝟙 _) ≫ d) ≫ l₀)
      rw [Category.assoc, po.inr_desc]
      exact hmCart x
    have he := isCocartesianEdge_of_coherentHomotopy hq H' hc
    rw [hEnd, hH₁] at he
    simpa only [t, Category.assoc] using he
  intro a ha
  let a' : (Δ[1] : SSet.{u}) ⟶ pullback p k :=
    pullback.lift (a ≫ pullback.fst p (e ≫ (exponential p Y).hom))
      (a ≫ pullback.snd p (e ≫ (exponential p Y).hom)) (by
        simp only [Category.assoc, pullback.condition]
        exact congrArg (a ≫ pullback.snd p (e ≫ (exponential p Y).hom) ≫ ·) (Over.w E))
  have ha' : IsCartesianEdge P a' := (hp.isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback p k) a').2 (by simpa [a'] using ha)
  have hEval' := isCocartesianEdge_all_of_markedMappingSimplex hq l.l hf hEval a' ha'
  let aE : Over.mk (e ≫ (exponential p Y).hom) ⟶ exponential p Y := Over.homMk e rfl
  have hEq := comp_transposeEquiv_eq aE E a a'
    (pullback.lift_fst _ _ _).symm (by simp [a', aE, e])
  change IsCocartesianEdge q (a ≫ transposeEquiv p _ Y aE)
  rw [hEq, hE]
  exact hEval'

/-- HTT Corollary 3.2.2.12(1). -/
theorem isCocartesianFibration_postcompose
    (p : X ⟶ S) (q : Y ⟶ Z) (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (postcompose p q) := by
  apply (isCocartesianFibration_iff_shared _).2
  refine ⟨(innerFibration_iff _).1 (innerFibration_postcompose p q hp hq), ?_⟩
  intro x g hx
  obtain ⟨e, he₀, he₁, he⟩ := exists_specialLift hp hq x g hx
  exact ⟨e, he₀, he₁, (isCocartesianEdge_iff_shared _ _).1
    (isCocartesianEdge_of_isSpecialEdge hp hq he)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherentHomotopy_of_cocartesian {r : Y ⟶ Z}
    (hr : IsCocartesianFibration r) {g : (Δ[1] : SSet.{u}) ⟶ Z}
    {e₀ e₁ : (Δ[1] : SSet.{u}) ⟶ Y} (h₀ : e₀ ≫ r = g) (h₁ : e₁ ≫ r = g)
    (hs : stdSimplex.δ 1 ≫ e₀ = stdSimplex.δ 1 ≫ e₁)
    (he₀ : IsCocartesianEdge r e₀) (he₁ : IsCocartesianEdge r e₁) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ Y,
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = e₀ ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = e₁ ∧
      H ≫ r = fst _ _ ≫ g := by
  let I : SSet.{u} := Δ[1]
  let J : SSet.{u} := coherentIso
  let O : SSet.{u} := Δ[0]
  let C := cocartesianEdgeSections r g
  let E := cocartesianEdgeSectionSource r g
  let v := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have vertex (e : I ⟶ Y) (hb : e ≫ r = g) (he : IsCocartesianEdge r e) :
      ∃ d : O ⟶ C, d ≫ E ≫ pullback.fst r (stdSimplex.δ 1 ≫ g) = stdSimplex.δ 1 ≫ e ∧
        (sectionSpaceHomEquiv r g O (d ≫ C.ι)).val = fst I O ≫ e := by
    let eqv := sectionSpaceHomEquiv r g O
    let k := eqv.symm ⟨fst I O ≫ e, by rw [Category.assoc, hb]⟩
    let z := SSet.yonedaEquiv k
    have hk : (eqv k).val = fst I O ≫ e :=
      congrArg Subtype.val (Equiv.apply_symm_apply eqv _)
    have hz : z ∈ C.obj (op ⦋0⦌) := by
      apply (mem_cocartesianEdgeSections_obj_zero r g z).2
      rw [LeanFormalizations.Quasicategories.sectionEdge.eq_def]
      change LeanFormalizations.Quasicategories.IsCocartesianEdge r
        (lift (𝟙 I) (SSet.const v) ≫ (eqv (SSet.yonedaEquiv.symm z)).val)
      rw [show SSet.yonedaEquiv.symm z = k from Equiv.symm_apply_apply _ _, hk,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      exact (isCocartesianEdge_iff_shared _ _).1 he
    let d : O ⟶ (C : SSet.{u}) := SSet.yonedaEquiv.symm
      (⟨z, hz⟩ : (C : SSet.{u}) _⦋0⦌)
    have hd : d ≫ C.ι = k := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv d = ⟨z, hz⟩ from
        Equiv.apply_symm_apply _ _]
      rfl
    refine ⟨d, ?_, by rw [hd]; exact hk⟩
    change d ≫ cocartesianEdgeSectionSource r g ≫ _ = _
    rw [LeanFormalizations.Quasicategories.cocartesianEdgeSectionSource.eq_def]
    change d ≫ (C.ι ≫ LeanFormalizations.Quasicategories.edgeSectionEvaluation r g 1) ≫
      pullback.fst r (stdSimplex.δ 1 ≫ g) = _
    rw [Category.assoc C.ι, ← Category.assoc d, hd,
      LeanFormalizations.Quasicategories.edgeSectionEvaluation_fst_eq_family, hk]
    let δ : O ⟶ I := stdSimplex.δ 1
    let j : O ⟶ O ⊗ O := lift (SSet.const v) (𝟙 O)
    have hδ : (δ ▷ O) ≫ fst I O = fst O O ≫ δ :=
      CartesianMonoidalCategory.whiskerRight_fst δ O
    have hj : j ≫ (δ ▷ O) ≫ fst I O = δ := by
      rw [hδ, ← Category.assoc, lift_fst]
      exact (congrArg (· ≫ δ) (stdSimplex.isTerminalObj₀.hom_ext (SSet.const v) (𝟙 O))).trans
        (Category.id_comp _)
    simpa only [Category.assoc] using congrArg (· ≫ e) hj
  obtain ⟨d₀, hd₀, hd₀F⟩ := vertex e₀ h₀ he₀
  obtain ⟨d₁, hd₁, hd₁F⟩ := vertex e₁ h₁ he₁
  have hd : d₁ ≫ E = d₀ ≫ E := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, hd₀, hd₁] using hs.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨K, hK₀, hK₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_cocartesianEdgeSectionSource r ((isCocartesianFibration_iff_shared _).1 hr) g)
    (rfl : d₀ ≫ E = d₀ ≫ E) hd
  let V : J ⟶ O ⊗ J := lift (SSet.const v) (𝟙 J)
  let K' := V ≫ K ≫ C.ι
  let H := sectionSpaceHomEquiv r g J K'
  have endpoint (y : J _⦋0⦌) (d : O ⟶ C) (e : I ⟶ Y)
      (hy : lift (𝟙 O) (SSet.const y) ≫ K = d)
      (hf : (sectionSpaceHomEquiv r g O (d ≫ C.ι)).val = fst I O ≫ e) :
      lift (𝟙 I) (SSet.const y) ≫ H.val = e := by
    let y' : O ⟶ J := SSet.const y
    have hy' : y' ≫ K' = d ≫ C.ι := by
      dsimp only [K']
      rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
        Category.comp_id, SSet.comp_const]
      change lift (SSet.const v) (SSet.const y) ≫ K ≫ C.ι = _
      rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const v) (𝟙 O), ← Category.assoc, hy]
    let s : I ⟶ I ⊗ O := lift (𝟙 I) (SSet.const v)
    have hcomp : s ≫ I ◁ y' = lift (𝟙 I) (SSet.const y) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, y', SSet.comp_const]
    rw [← hcomp, Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, hy', hf,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  exact ⟨H.val, endpoint _ _ _ hK₀ hd₀F, endpoint _ _ _ hK₁ hd₁F, H.property⟩

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT Corollary 3.2.2.12(2), for the literal edge transpose. -/
theorem isCocartesianEdge_iff_isSpecialEdge {p : X ⟶ S} {q : Y ⟶ Z}
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ (exponential p Y).left) :
    IsCocartesianEdge (postcompose p q) e ↔ IsSpecialEdge p q e := by
  refine ⟨?_, isCocartesianEdge_of_isSpecialEdge hp hq⟩
  intro he a ha
  let r := postcompose p q
  let k := e ≫ (exponential p Y).hom
  obtain ⟨e₀, hSource, hBase, hSpecial⟩ := exists_specialLift hp hq
    (stdSimplex.δ 1 ≫ e) (e ≫ r) (Category.assoc _ _ _)
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_coherentHomotopy_of_cocartesian
    (isCocartesianFibration_postcompose p q hp hq) hBase rfl hSource
    (isCocartesianEdge_of_isSpecialEdge hp hq hSpecial) he
  have hBase₀ : e₀ ≫ (exponential p Y).hom = k := by
    rw [← postcompose_hom p q, ← Category.assoc, hBase, Category.assoc, postcompose_hom]
  have hBaseH : H ≫ (exponential p Y).hom = fst _ _ ≫ k := by
    rw [← postcompose_hom p q, ← Category.assoc, hH, Category.assoc, Category.assoc,
      postcompose_hom]
  let a₀ : (Δ[1] : SSet.{u}) ⟶ pullback p (e₀ ≫ (exponential p Y).hom) :=
    pullback.lift (a ≫ pullback.fst p k) (a ≫ pullback.snd p k) (by
      simp only [Category.assoc, pullback.condition]
      exact congrArg (a ≫ pullback.snd p k ≫ ·) hBase₀.symm)
  let aT := a ≫ pullback.snd p k
  let aX := a ≫ pullback.fst p k
  let T := (Δ[1] : SSet.{u}) ⊗ coherentIso.{u}
  let R : T ⟶ pullback p (H ≫ (exponential p Y).hom) :=
    pullback.lift (fst _ _ ≫ aX) (aT ▷ coherentIso.{u}) (by
      rw [hBaseH, ← Category.assoc (aT ▷ _), CartesianMonoidalCategory.whiskerRight_fst]
      dsimp only [aX, aT]
      simp only [Category.assoc, pullback.condition])
  let C := R ≫ simplexTranspose p H
  have hEval (x : coherentIso.{u} _⦋0⦌)
      (b : (Δ[1] : SSet.{u}) ⟶ (exponential p Y).left)
      (hb : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H = b)
      (c : (Δ[1] : SSet.{u}) ⟶ pullback p (b ≫ (exponential p Y).hom))
      (hc₁ : c ≫ pullback.fst p (b ≫ (exponential p Y).hom) = aX)
      (hc₂ : c ≫ pullback.snd p (b ≫ (exponential p Y).hom) = aT) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ C = c ≫ simplexTranspose p b := by
    let j := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x)
    let H' : Over.mk (H ≫ (exponential p Y).hom) ⟶ exponential p Y := Over.homMk H
    let b' : Over.mk (b ≫ (exponential p Y).hom) ⟶ exponential p Y := Over.homMk b
    change j ≫ R ≫ transposeEquiv p _ Y H' = c ≫ transposeEquiv p _ Y b'
    rw [← Category.assoc]
    apply comp_transposeEquiv_eq H' b'
    · simp only [R, Category.assoc, pullback.lift_fst]
      rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, hc₁]
    · change (j ≫ R) ≫ pullback.snd p (H ≫ (exponential p Y).hom) ≫ H =
        c ≫ pullback.snd p (b ≫ (exponential p Y).hom) ≫ b
      rw [Category.assoc j, ← Category.assoc c, hc₂, ← Category.assoc R]
      have hR : R ≫ pullback.snd p (H ≫ (exponential p Y).hom) = aT ▷ coherentIso.{u} :=
        pullback.lift_snd _ _ _
      rw [hR]
      have hJ : j ≫ aT ▷ coherentIso.{u} = aT ≫ j := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [j, SSet.comp_const]
      rw [← Category.assoc, hJ, Category.assoc, hb]
  have hc₀ := hEval coherentIso.x₀ e₀ hH₀ a₀ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hc₁ := hEval coherentIso.x₁ e hH₁ a rfl rfl
  apply hc₁ ▸ isCocartesianEdge_of_coherentHomotopy hq C ?_
  rw [hc₀]
  exact hSpecial a₀ (by simpa [a₀, aX] using ha)

end HigherToposTheory.CocartesianSliceExponentials
