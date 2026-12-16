/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The proof generalizes Keima Akasaka's vertex case
`LeanFormalizations.Quasicategories.categoricalEquivalences_pointUndercategoryToFixedSourceArrows`
in `LeanFormalizations/Quasicategories/PointUndercategoryEquivalence.lean` at revision
261fbe0d5ea05b761b6a225f94ef5c19ac00d99f from a vertex to an arbitrary diagram. Adapted pieces:
* `exists_extension_relative`, from `extends_across_categoricalEquivalence_relative`;
* `coherentEnd`, `attachEnds`, `const_coherent_ends_ne` and `mono_attachEnds`, from the private
  declarations of the same names;
* `exists_coherentCylinder_lift`, from `compare_coherent_cylinders`;
* `exists_coherentCylinder_to_comparison`, from `approximate_fat_test`;
* `mono_simplicialJoinInl`, from the private `mono_inl` of Keima Akasaka's
  `LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean` at the same revision.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter4.FatUndercategory
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# The two undercategories are equivalent

[HTT Proposition 4.2.1.5, printed p. 241](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=259):
for an ∞-category `C` and a diagram `p : K ⟶ C`, the comparison
`fatUndercategoryComparison p : C_{p/} ⟶ C^{p/}` is an equivalence of ∞-categories
(`categoricalEquivalences_fatUndercategoryComparison`, and
`isCategoricalEquivalence_fatUndercategoryComparison` in the sense of Definition 1.1.5.14).

The source derives the proposition from Proposition 4.2.1.2 without further detail. The proof
here extends Keima Akasaka's shared proof of the case where `K` is a vertex. Both sides are
quasicategories, so it suffices that for every simplicial set `T`, composing with the comparison
is a bijection on isomorphism classes of maps `T ⟶ C_{p/}` and `T ⟶ C^{p/}`
(`SSet.categoricalEquivalences_iff_postcomposition`). An isomorphism between two maps is a map
on `T ⊗ J`, where `J` is the coherent isomorphism. The universal properties turn maps into
`C_{p/}` and `C^{p/}` into maps `K ⋆ T ⟶ C` and `K ⋄ T ⟶ C` under `p`. The comparison
`K ⋄ T ⟶ K ⋆ T` is the identity on `K` and a categorical equivalence by Proposition 4.2.1.2.
* Injectivity (`exists_coherentCylinder_lift`): an isomorphism `K ⋄ (T ⊗ J) ⟶ C` between the
  images of two maps `K ⋆ T ⟶ C` is glued, along `K ⋄ (T ⨿ T)`, to the two maps joined on
  `K ⋆ (T ⨿ T)`. The gluing maps to `K ⋆ (T ⊗ J)` by a categorical equivalence, and its part
  `K ⋆ (T ⨿ T)` maps by a monomorphism. Extending relative to that part
  (`exists_extension_relative`) gives an isomorphism between the two maps into `C_{p/}`.
* Surjectivity (`exists_coherentCylinder_to_comparison`): the comparison `K ⋄ T ⟶ K ⋆ T` is
  not a monomorphism in general, so factor it as a monomorphism followed by a trivial
  fibration. Extend the given map `K ⋄ T ⟶ C` along the monomorphism, and choose a section of
  the fibration that agrees on `K`. The ends of the cylinder are glued over `K ⋄ (T ⨿ T)`
  through the fat undercategory of the middle object, and the trivial fibration lifts the
  gluing to `K ⋄ (T ⊗ J)`.

Maps out of `K ⋄ (T ⨿ T)` are determined by their two restrictions
(`fatJoin_coprod_hom_ext`): `C^{q/}` turns them into maps out of `T ⨿ T`.

## Colimits

The paragraph after the proposition reads Definition 1.2.13.4 with `C^{p/}` in place of
`C_{p/}`. A colimit of `p` in the printed sense is an initial vertex of `C_{p/}` in the sense of
the dual of Definition 1.2.12.1 (`SimplicialMap.IsHInitial`; see
`HigherToposTheory.Chapter4.InfinityColimitComparison` for the comparison with the Book's
`IsInfinityColimit`). A categorical equivalence preserves and reflects initial vertices (the
dual of Remark 1.2.12.2), so a vertex of `C_{p/}` is a colimit exactly when its image in
`C^{p/}` is initial (`isHInitial_fatUndercategoryComparison_iff`). The comparison is
essentially surjective on homotopy categories, so `p` has a colimit exactly when `C^{p/}` has an
initial vertex (`exists_isHInitial_simplicialUndercategory_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst)
open LeanFormalizations.Quasicategories (extends_of_mono_categoricalEquivalence
  exists_coherentCylinder_of_functionSpaceIsoClass_eq functionSpaceIsoClass_eq_of_coherentCylinder)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Extension along a categorical equivalence `f : A ⟶ B` relative to `l : L ⟶ A`, where `l ≫ f`
is a monomorphism: some map `B ⟶ Q` into a quasicategory agrees on `L` with a given `A ⟶ Q`. -/
private theorem exists_extension_relative {L A B Q : SSet.{u}} [Q.Quasicategory] (f : A ⟶ B)
    (l : L ⟶ A) [Mono (l ≫ f)] (hf : categoricalEquivalences f) (a : A ⟶ Q) :
    ∃ b : B ⟶ Q, (l ≫ f) ≫ b = l ≫ a := by
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f
  let : Mono d.i := d.hi
  have hi : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp _ d.p
      (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rw [d.fac]
    exact hf
  obtain ⟨c, hc⟩ := extends_of_mono_categoricalEquivalence d.i hi a
  have sq : CommSq (l ≫ d.i) (l ≫ f) d.p (𝟙 B) :=
    ⟨by rw [Category.assoc, d.fac, Category.comp_id]⟩
  let := d.hp (l ≫ f) (monomorphisms.infer_property _)
  exact ⟨sq.lift ≫ c, by rw [← Category.assoc, sq.fac_left, Category.assoc, hc]⟩

/-- The inclusion of the left factor of a join is a monomorphism. -/
private theorem mono_simplicialJoinInl (K T : SSet.{u}) : Mono (simplicialJoinInl K T) := by
  let i := initial.to T
  have : IsIso (simplicialJoinInl K (⊥_ SSet.{u})) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial K
  have : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ i)) := simplicialJoin_map_mono (𝟙 K) i
  have h := simplicialJoinInl_naturality (𝟙 K) i
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

/-- The end of the coherent cylinder at `x₀` (for `false`) or `x₁` (for `true`). -/
private abbrev coherentEnd (T : SSet.{u}) (b : Bool) : T ⟶ T ⊗ coherentIso.{u} :=
  lift (𝟙 T) (SSet.const (if b then coherentIso.x₁ else coherentIso.x₀))

/-- Both ends of the coherent cylinder. -/
private abbrev attachEnds (T : SSet.{u}) : T ⨿ T ⟶ T ⊗ coherentIso.{u} :=
  coprod.desc (coherentEnd T false) (coherentEnd T true)

/-- The two constant ends of the coherent cylinder never meet. -/
private theorem const_coherent_ends_ne {T : SSet.{u}} (d : SimplexCategoryᵒᵖ) (a b : T.obj d) :
    (SSet.const coherentIso.x₀).app d a ≠ (SSet.const coherentIso.x₁).app d b := by
  intro h
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  have h₀ := ConcreteCategory.congr_hom ((SSet.const (X := T) coherentIso.x₀).naturality v) a
  have h₁ := ConcreteCategory.congr_hom ((SSet.const (X := T) coherentIso.x₁).naturality v) b
  have hv := h₀.trans ((congrArg (coherentIso.map v) h).trans h₁.symm)
  have hvertex : coherentIso.x₀.{u} = coherentIso.x₁ := by
    simpa [SSet.const] using hv
  exact Bool.false_ne_true (congrArg (fun z : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (z.obj 0)) hvertex)

/-- The two ends of the coherent cylinder form a monomorphism out of `T ⨿ T`. -/
private theorem mono_attachEnds (T : SSet.{u}) : Mono (attachEnds T) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  let V := (evaluation _ (Type u)).obj d
  let c := mapIsColimitOfPreservesOfIsColimit V _ _ (coprodIsCoprod T T)
  obtain ⟨-, -, hc⟩ := (Types.binaryCofan_isColimit_iff _).1 ⟨c⟩
  have exhaust (x : (T ⨿ T).obj d) :
      (∃ a, (coprod.inl : T ⟶ T ⨿ T).app d a = x) ∨
        (∃ a, (coprod.inr : T ⟶ T ⨿ T).app d a = x) := by
    have hu : Set.range ((coprod.inl : T ⟶ T ⨿ T).app d) ∪
        Set.range ((coprod.inr : T ⟶ T ⨿ T).app d) = Set.univ := hc.sup_eq_top
    exact (Set.mem_union _ _ _).1 (by rw [hu]; trivial)
  have onLeft (x : T.obj d) : (attachEnds T).app d ((coprod.inl : T ⟶ T ⨿ T).app d x) =
      (x, (SSet.const coherentIso.x₀).app d x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc (coherentEnd T false) _) d) x
  have onRight (x : T.obj d) : (attachEnds T).app d ((coprod.inr : T ⟶ T ⨿ T).app d x) =
      (x, (SSet.const coherentIso.x₁).app d x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc _ (coherentEnd T true)) d) x
  intro a b h
  rcases exhaust a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases exhaust b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [onLeft, onLeft] at h
    exact congrArg ((coprod.inl : T ⟶ T ⨿ T).app d) (Prod.ext_iff.1 h).1
  · rw [onLeft, onRight] at h
    exact (const_coherent_ends_ne d x y (Prod.ext_iff.1 h).2).elim
  · rw [onRight, onLeft] at h
    exact (const_coherent_ends_ne d y x (Prod.ext_iff.1 h.symm).2).elim
  · rw [onRight, onRight] at h
    exact congrArg ((coprod.inr : T ⟶ T ⨿ T).app d) (Prod.ext_iff.1 h).1

/-- The fat join with the identity of `K` preserves composition in the free factor. -/
private theorem fatJoin_map_id_comp (K : SSet.{u}) {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    fatJoin.map (𝟙 K) (f ≫ g) = fatJoin.map (𝟙 K) f ≫ fatJoin.map (𝟙 K) g := by
  rw [← fatJoin.map_comp, Category.id_comp]

/-- The join with the identity of `K` preserves composition in the free factor. -/
private theorem simplicialJoin_map_id_comp (K : SSet.{u}) {A B D : SSet.{u}} (f : A ⟶ B)
    (g : B ⟶ D) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (f ≫ g)) =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ f) ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ g) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

/-- Two maps out of `K ⋄ (T ⨿ T)` agree once they agree on both copies of `K ⋄ T`. -/
private theorem fatJoin_coprod_hom_ext {K T X : SSet.{u}} {x y : fatJoin K (T ⨿ T) ⟶ X}
    (hl : fatJoin.map (𝟙 K) coprod.inl ≫ x = fatJoin.map (𝟙 K) coprod.inl ≫ y)
    (hr : fatJoin.map (𝟙 K) coprod.inr ≫ x = fatJoin.map (𝟙 K) coprod.inr ≫ y) : x = y := by
  have hinl : fatJoinInl K T ≫ fatJoin.map (𝟙 K) (coprod.inl : T ⟶ T ⨿ T) =
      fatJoinInl K (T ⨿ T) := by
    rw [fatJoin.inl_map, Category.id_comp]
  have hy : fatJoinInl K (T ⨿ T) ≫ y = fatJoinInl K (T ⨿ T) ≫ x := by
    rw [← hinl, Category.assoc, Category.assoc, hl]
  let E := fatUndercategoryHomEquiv (fatJoinInl K (T ⨿ T) ≫ x) (T ⨿ T)
  have h : E.symm ⟨x, rfl⟩ = E.symm ⟨y, hy⟩ := by
    apply coprod.hom_ext <;> apply (fatUndercategoryHomEquiv _ T).injective <;>
      apply Subtype.ext <;>
      rw [fatUndercategoryHomEquiv_naturality, fatUndercategoryHomEquiv_naturality,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exacts [hl, hr]
  exact congrArg Subtype.val (E.symm.injective h)

/-- Injectivity: an isomorphism between the images in `C^{p/}` of two maps into `C_{p/}` comes
from an isomorphism between the two maps. -/
private theorem exists_coherentCylinder_lift {K C T : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    {f g : T ⟶ simplicialUndercategory p} (H : T ⊗ coherentIso.{u} ⟶ fatUndercategory p)
    (h₀ : coherentEnd T false ≫ H = f ≫ fatUndercategoryComparison p)
    (h₁ : coherentEnd T true ≫ H = g ≫ fatUndercategoryComparison p) :
    ∃ H' : T ⊗ coherentIso.{u} ⟶ simplicialUndercategory p,
      coherentEnd T false ≫ H' = f ∧ coherentEnd T true ≫ H' = g := by
  let Z := T ⊗ coherentIso.{u}
  let e := attachEnds T
  let : Mono e := mono_attachEnds T
  let D := coprod.desc f g
  let D' := simplicialUndercategoryHomEquiv p (T ⨿ T) D
  have hD : e ≫ H = D ≫ fatUndercategoryComparison p := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, ← Category.assoc, coprod.inl_desc]
      exact h₀
    · rw [coprod.inr_desc_assoc, ← Category.assoc, coprod.inr_desc]
      exact h₁
  let a := fatJoin.map (𝟙 K) e
  let b := fatJoinComparison K (T ⨿ T)
  have agree : a ≫ (fatUndercategoryHomEquiv p Z H).val = b ≫ D'.val := by
    rw [← fatUndercategoryHomEquiv_naturality, hD, fatUndercategoryHomEquiv_comparison]
  let m := pushout.desc (fatJoinComparison K Z) (simplicialJoinBifunctor.map (𝟙 K ×ₘ e))
    (fatJoinComparison_naturality (𝟙 K) e)
  let l := pushout.inr a b
  have hl : l ≫ m = simplicialJoinBifunctor.map (𝟙 K ×ₘ e) := pushout.inr_desc _ _ _
  have : Mono (l ≫ m) := by
    rw [hl]
    exact simplicialJoin_map_mono (𝟙 K) e
  have hm : categoricalEquivalences m := by
    apply categoricalEquivalences.of_precomp (pushout.inl a b) m
      (categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout a b).flip
        (categoricalEquivalences_fatJoinComparison K (T ⨿ T)))
    rw [pushout.inl_desc]
    exact categoricalEquivalences_fatJoinComparison K Z
  obtain ⟨k, hk⟩ := exists_extension_relative m l hm (pushout.desc _ _ agree)
  have hv : simplicialJoinBifunctor.map (𝟙 K ×ₘ e) ≫ k = D'.val := by
    rw [← hl, hk]
    exact pushout.inr_desc _ _ _
  have hp : simplicialJoinInl K Z ≫ k = p := by
    have hinl := simplicialJoinInl_naturality (𝟙 K) e
    rw [Category.id_comp] at hinl
    rw [← hinl, Category.assoc, hv]
    exact D'.property
  let H' := (simplicialUndercategoryHomEquiv p Z).symm ⟨k, hp⟩
  have ends (i : T ⟶ T ⨿ T) (c : Bool) (hi : i ≫ e = coherentEnd T c) :
      coherentEnd T c ≫ H' = i ≫ D := by
    apply (simplicialUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply, ← hi, simplicialJoin_map_id_comp, Category.assoc, hv]
  exact ⟨H', (ends _ false (coprod.inl_desc _ _)).trans (coprod.inl_desc _ _),
    (ends _ true (coprod.inr_desc _ _)).trans (coprod.inr_desc _ _)⟩

/-- Surjectivity: every map into `C^{p/}` is isomorphic to the image of a map into `C_{p/}`. -/
private theorem exists_coherentCylinder_to_comparison {K C T : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (a : T ⟶ fatUndercategory p) :
    ∃ (b : T ⟶ simplicialUndercategory p) (H : T ⊗ coherentIso.{u} ⟶ fatUndercategory p),
      coherentEnd T false ≫ H = b ≫ fatUndercategoryComparison p ∧
      coherentEnd T true ≫ H = a := by
  let φ := fatJoinComparison K T
  let a' := fatUndercategoryHomEquiv p T a
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp φ
  let : Mono d.i := d.hi
  have hi : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp _ d.p
      (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rw [d.fac]
    exact categoricalEquivalences_fatJoinComparison K T
  obtain ⟨c, hc⟩ := extends_of_mono_categoricalEquivalence d.i hi a'.val
  let q := fatJoinInl K T ≫ d.i
  have hq : q ≫ c = p := by
    rw [Category.assoc, hc]
    exact a'.property
  have secSq : CommSq q (simplicialJoinInl K T) d.p (𝟙 _) :=
    ⟨by rw [Category.assoc, d.fac, fatJoinInl_comparison, Category.comp_id]⟩
  have : Mono (simplicialJoinInl K T) := mono_simplicialJoinInl K T
  let := d.hp _ (monomorphisms.infer_property (simplicialJoinInl K T))
  let s := secSq.lift
  let b := (simplicialUndercategoryHomEquiv p T).symm
    ⟨s ≫ c, by rw [← Category.assoc, secSq.fac_left, hq]⟩
  let x₀ := (fatUndercategoryHomEquiv q T).symm
    ⟨φ ≫ s, by rw [fatJoinInl_comparison_assoc, secSq.fac_left]⟩
  let x₁ := (fatUndercategoryHomEquiv q T).symm ⟨d.i, rfl⟩
  let ends := fatUndercategoryHomEquiv q (T ⨿ T) (coprod.desc x₀ x₁)
  have end₀ : fatJoin.map (𝟙 K) coprod.inl ≫ ends.val = φ ≫ s := by
    rw [← fatUndercategoryHomEquiv_naturality, coprod.inl_desc, Equiv.apply_symm_apply]
  have end₁ : fatJoin.map (𝟙 K) coprod.inr ≫ ends.val = d.i := by
    rw [← fatUndercategoryHomEquiv_naturality, coprod.inr_desc, Equiv.apply_symm_apply]
  let Z := T ⊗ coherentIso.{u}
  let e := attachEnds T
  let : Mono e := mono_attachEnds T
  let step := fatJoin.map (𝟙 K) e
  let proj := fatJoin.map (𝟙 K) (fst T coherentIso.{u}) ≫ φ
  have collapse (i : T ⟶ T ⨿ T) (t : Bool) (hi : i ≫ e = coherentEnd T t) :
      fatJoin.map (𝟙 K) i ≫ step ≫ proj = φ := by
    rw [← fatJoin.map_comp_assoc, ← fatJoin.map_comp_assoc, Category.comp_id, Category.comp_id,
      hi, CartesianMonoidalCategory.lift_fst, fatJoin.map_id, Category.id_comp]
  have liftSq : CommSq ends.val step d.p proj := ⟨by
    apply fatJoin_coprod_hom_ext
    · rw [reassoc_of% end₀, collapse _ false (coprod.inl_desc _ _), secSq.fac_right,
        Category.comp_id]
    · rw [reassoc_of% end₁, collapse _ true (coprod.inr_desc _ _), d.fac]⟩
  let : Mono step := mono_fatJoin_map (𝟙 K) e
  let := d.hp step (monomorphisms.infer_property step)
  let L := liftSq.lift
  have hL : fatJoinInl K Z ≫ L ≫ c = p := by
    have hinl : fatJoinInl K (T ⨿ T) ≫ step = fatJoinInl K Z := by
      rw [fatJoin.inl_map, Category.id_comp]
    rw [← hinl, Category.assoc, liftSq.fac_left_assoc, ← Category.assoc, ends.property, hq]
  let H := (fatUndercategoryHomEquiv p Z).symm ⟨L ≫ c, hL⟩
  have restrict (i : T ⟶ T ⨿ T) (t : Bool) (hi : i ≫ e = coherentEnd T t) :
      (fatUndercategoryHomEquiv p T (coherentEnd T t ≫ H)).val =
        fatJoin.map (𝟙 K) i ≫ ends.val ≫ c := by
    rw [fatUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← hi, fatJoin_map_id_comp,
      Category.assoc, liftSq.fac_left_assoc]
  refine ⟨b, H, ?_, ?_⟩
  · apply (fatUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [restrict _ false (coprod.inl_desc _ _), reassoc_of% end₀,
      fatUndercategoryHomEquiv_comparison, Equiv.apply_symm_apply]
  · apply (fatUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [restrict _ true (coprod.inr_desc _ _), reassoc_of% end₁, hc]

/-- **HTT Proposition 4.2.1.5**, for the shared test. For a quasicategory `C` and a diagram
`p : K ⟶ C`, the comparison `C_{p/} ⟶ C^{p/}` lies in `SSet.categoricalEquivalences`. -/
theorem categoricalEquivalences_fatUndercategoryComparison {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) : categoricalEquivalences (fatUndercategoryComparison p) := by
  have : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  apply (categoricalEquivalences_iff_postcomposition _).2
  intro T
  constructor
  · intro a b h
    obtain ⟨a', rfl⟩ := functionSpaceIsoClass_surjective T (simplicialUndercategory p) a
    obtain ⟨b', rfl⟩ := functionSpaceIsoClass_surjective T (simplicialUndercategory p) b
    rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass] at h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
    obtain ⟨H', h₀', h₁'⟩ := exists_coherentCylinder_lift p H h₀ h₁
    exact functionSpaceIsoClass_eq_of_coherentCylinder H' h₀' h₁'
  · intro a
    obtain ⟨a', rfl⟩ := functionSpaceIsoClass_surjective T (fatUndercategory p) a
    obtain ⟨b, H, h₀, h₁⟩ := exists_coherentCylinder_to_comparison p a'
    refine ⟨functionSpaceIsoClass b, ?_⟩
    rw [post_functionSpaceIsoClass]
    exact functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁

/-- **HTT Proposition 4.2.1.5** in the sense of HTT Definition 1.1.5.14, through the proved
direction of HTT Proposition 2.2.5.8. -/
theorem isCategoricalEquivalence_fatUndercategoryComparison {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) : SimplicialMap.IsCategoricalEquivalence (fatUndercategoryComparison p) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_fatUndercategoryComparison p)

/-- **The paragraph after HTT Proposition 4.2.1.5.** For a quasicategory `C`, a vertex of
`C_{p/}` is initial in the sense of the dual of Definition 1.2.12.1, which makes it a colimit of
`p` by Definition 1.2.13.4, exactly when its image in `C^{p/}` is initial. -/
theorem isHInitial_fatUndercategoryComparison_iff {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial ((fatUndercategoryComparison p).app (op ⦋0⦌) c) ↔
      SimplicialMap.IsHInitial c :=
  SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_fatUndercategoryComparison p) c

/-- **The paragraph after HTT Proposition 4.2.1.5**, read as a change of definition: `p` has a
colimit (Definition 1.2.13.4) exactly when `C^{p/}` has an initial vertex. Every
vertex of `C^{p/}` is isomorphic in the homotopy category to the image of a vertex of
`C_{p/}`, and initial vertices are invariant under such isomorphisms. -/
theorem exists_isHInitial_simplicialUndercategory_iff {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    (∃ c : (simplicialUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial c) ↔
      ∃ v : (fatUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial v := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isHInitial_fatUndercategoryComparison_iff p c).2 hc⟩
  · rintro ⟨v, hv⟩
    let G := mapHomotopyCategory (fatUndercategoryComparison p)
    have : G.IsEquivalence := (isCategoricalEquivalence_fatUndercategoryComparison p)
      |>.isEquivalence_mapHomotopyCategory
    let c := HomotopyCategory.objEquiv (G.objPreimage (HomotopyCategory.mk v))
    have hc : HomotopyCategory.mk c = G.objPreimage (HomotopyCategory.mk v) :=
      HomotopyCategory.objEquiv.symm_apply_apply _
    let e : HomotopyCategory.mk ((fatUndercategoryComparison p).app (op ⦋0⦌) c) ≅
        HomotopyCategory.mk v :=
      eqToIso (congrArg G.obj hc) ≪≫ G.objObjPreimageIso (HomotopyCategory.mk v)
    exact ⟨c, (isHInitial_fatUndercategoryComparison_iff p c).1
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).2 hv)⟩

end

end HigherToposTheory
