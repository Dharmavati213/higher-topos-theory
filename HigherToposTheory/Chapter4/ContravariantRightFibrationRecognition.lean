/-
The proof of mono_rightConeJoinComparison adapts the join-pushout argument in
innerAnodyneExtensions_rightConeJoinComparison from
LeanFormalizations/Quasicategories/StraighteningInnerAnodyne.lean at
add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.InnerAnodyneRightFibrationExtension
import HigherToposTheory.Chapter4.RightFibrationConeComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all LeanFormalizations.Quasicategories.StraighteningInnerAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalGluing
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Lifting against monomorphic contravariant equivalences

A right fibration is a strict pullback of a slice projection after extending
the base along an inner anodyne inclusion. The join adjunction expresses
extension of a map into that slice as extension into the quasicategory
classifying it along the map of relative right cones.

Relative left cones also preserve pushouts over a fixed base. Applying this
to reversed simplicial sets gives the cobase-change step used in the
contravariant Whitehead argument.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X C : SSet.{u}}

private theorem mono_rightConeJoinComparison {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (rightConeJoinComparison i) := by
  let I := (⊥_ SSet.{u})
  let k : I ⟶ Δ[0] := initial.to _
  let : Mono k := inferInstanceAs (Mono (initial.to (Δ[0] : SSet.{u})))
  let : IsIso (LeanFormalizations.Quasicategories.simplicialJoinInl A I) := isIso_simplicialJoinInl_initial A
  let : IsIso (LeanFormalizations.Quasicategories.simplicialJoinInl B I) := isIso_simplicialJoinInl_initial B
  let eA := asIso (LeanFormalizations.Quasicategories.simplicialJoinInl A I)
  let eB := asIso (LeanFormalizations.Quasicategories.simplicialJoinInl B I)
  let F := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let s := pushout.inl (LeanFormalizations.Quasicategories.simplicialJoinInl A (Δ[0] : SSet.{u})) i
  let t := pushout.inr (LeanFormalizations.Quasicategories.simplicialJoinInl A (Δ[0] : SSet.{u})) i
  have po : IsPushout (F.map (𝟙 A ×ₘ k)) (F.map (i ×ₘ 𝟙 I)) s (eB.inv ≫ t) := by
    refine (IsPushout.of_hasPushout (LeanFormalizations.Quasicategories.simplicialJoinInl A Δ[0]) i).of_iso
      eA (Iso.refl _) eB (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      change LeanFormalizations.Quasicategories.simplicialJoinInl A Δ[0] =
        LeanFormalizations.Quasicategories.simplicialJoinInl A I ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 A ×ₘ k)
      simpa only [Category.id_comp] using (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 A) k).symm
    · exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality i (𝟙 I)).symm
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, s]
    · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc, t]
  apply mono_of_isPushout_join i k po
  · exact pushout.inl_desc _ _ _
  · rw [Category.assoc, show t ≫ rightConeJoinComparison i = LeanFormalizations.Quasicategories.simplicialJoinInl B Δ[0] from
      pushout.inr_desc _ _ _]
    have hB : eB.hom ≫ F.map (𝟙 B ×ₘ k) = LeanFormalizations.Quasicategories.simplicialJoinInl B Δ[0] := by
      change LeanFormalizations.Quasicategories.simplicialJoinInl B I ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ k) = _
      simpa only [Category.id_comp] using LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 B) k
    rw [← hB, eB.inv_hom_id_assoc]
    rfl

private theorem mono_relativeRightConeMap {S A B : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (i : A ⟶ B) (hi : i ≫ q = p) [Mono i] : Mono (relativeRightConeMap i hi) :=
  (monomorphisms SSet.{u}).of_isPushout (isPushout_relativeRightConeMap i hi).flip
    (mono_rightConeJoinComparison i)

private theorem extends_into_rightFibration_of_relativeRightConeCategoricalEquivalence
    {S X : SSet.{u}} {A B : Over S} (f : A ⟶ B) [Mono f.left]
    (hf : SSet.categoricalEquivalences (relativeRightConeMap f.left f.w))
    {p : X ⟶ S} (hp : rightFibrations p) (k : A ⟶ Over.mk p) :
    ∃ l : B ⟶ Over.mk p, f ≫ l = k := by
  obtain ⟨T, Y, i, q, e, hT, _, hq, he⟩ := exists_rightFibration_extension_to_quasicategory hp
  let : T.Quasicategory := hT
  obtain ⟨D, b, v, a, hD, ha⟩ := exists_rightFibration_pullback_slice q hq
  let : D.Quasicategory := hD
  let K := (Δ[0] : SSet.{u})
  let adj := simplicialJoinUnderRightAdjunction K
  let h := he.paste_horiz ha
  let g := (adj.homEquiv A.left (Under.mk v)).symm (k.left ≫ e ≫ a)
  have hg : LeanFormalizations.Quasicategories.simplicialJoinInl A.left K ≫ g.right = A.hom ≫ i ≫ b := by
    rw [← simplicialJoinUnderRight_homEquiv_projection g]
    change (adj.homEquiv _ _ g) ≫ leftJoinExtensionsProjection v = _
    rw [show adj.homEquiv _ _ g = k.left ≫ e ≫ a from Equiv.apply_symm_apply _ _,
      Category.assoc, h.w, ← Category.assoc]
    exact congrArg (· ≫ i ≫ b) k.w
  let G : relativeRightCone A.hom ⟶ D := pushout.desc g.right (i ≫ b) hg
  let : Mono (relativeRightConeMap f.left f.w) := mono_relativeRightConeMap f.left f.w
  obtain ⟨E, hE⟩ := extends_of_mono_categoricalEquivalence (relativeRightConeMap f.left f.w) hf G
  have hBase : base B.hom ≫ E = i ≫ b := by
    rw [← base_map f.left f.w, Category.assoc, hE]
    exact pushout.inr_desc _ _ _
  have hCone : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f.left ×ₘ 𝟙 K) ≫ cone B.hom ≫ E = g.right := by
    rw [← cone_map_assoc f.left f.w, hE]
    exact pushout.inl_desc _ _ _
  let H : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).obj B.left ⟶ Under.mk v :=
    Under.homMk (cone B.hom ≫ E) (by
      have hv := Under.w g
      change LeanFormalizations.Quasicategories.simplicialJoinInr A.left K ≫ g.right = v at hv
      change LeanFormalizations.Quasicategories.simplicialJoinInr B.left K ≫ cone B.hom ≫ E = v
      calc
        _ = (LeanFormalizations.Quasicategories.simplicialJoinInr A.left K ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f.left ×ₘ 𝟙 K)) ≫
              cone B.hom ≫ E := by
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
        _ = v := by rw [Category.assoc, hCone, hv])
  let l := adj.homEquiv _ _ H
  have hl : l ≫ leftJoinExtensionsProjection v = B.hom ≫ (i ≫ b) := by
    refine (simplicialJoinUnderRight_homEquiv_projection H).trans ?_
    change LeanFormalizations.Quasicategories.simplicialJoinInl B.left K ≫ cone B.hom ≫ E = _
    rw [← Category.assoc, show LeanFormalizations.Quasicategories.simplicialJoinInl B.left K ≫ cone B.hom = B.hom ≫ base B.hom from
      pushout.condition, Category.assoc, hBase]
  let j := h.lift l B.hom hl
  refine ⟨Over.homMk j (h.lift_snd _ _ _), Over.OverMorphism.ext ?_⟩
  change f.left ≫ j = k.left
  apply h.hom_ext
  · change (f.left ≫ j) ≫ e ≫ a = k.left ≫ e ≫ a
    rw [Category.assoc, h.lift_fst, ← adj.homEquiv_naturality_left]
    have eq : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight K).map f.left ≫ H = g := Under.UnderMorphism.ext hCone
    rw [eq]
    exact Equiv.apply_symm_apply _ _
  · rw [Category.assoc, h.lift_snd, f.w]
    exact k.w.symm


private def rightJoinOpIso (A : SSet.{u}) :
    (LeanFormalizations.Quasicategories.simplicialJoin A (Δ[0] : SSet.{u})).op ≅
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) A.op :=
  simplicialJoinOpIso A Δ[0] ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.opIso ⦋0⦌).prod (Iso.refl A.op))

private theorem rightJoinOpIso_inl (A : SSet.{u}) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl A (Δ[0] : SSet.{u})) ≫ (rightJoinOpIso A).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) A.op := by
  rw [rightJoinOpIso, Iso.trans_hom, ← Category.assoc, simplicialJoinOpIso_inl]
  simp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem rightJoinOpIso_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (rightJoinOpIso B).hom =
      (rightJoinOpIso A).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.opFunctor.map f) := by
  rw [rightJoinOpIso, rightJoinOpIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    simplicialJoinOpIso_naturality, Category.assoc]
  simp only [Category.assoc, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, SSet.opFunctor.map_id,
    ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]

private theorem isPushout_rightConeOp (p : X ⟶ C) :
    IsPushout (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) X.op) (SSet.opFunctor.map p)
      ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p))
      (SSet.opFunctor.map (base p)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let h := (IsPushout.of_hasPushout (LeanFormalizations.Quasicategories.simplicialJoinInl X (Δ[0] : SSet.{u})) p).map SSet.opFunctor
  refine h.of_iso (Iso.refl _) (rightJoinOpIso X) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using rightJoinOpIso_inl X
  · simp
  · simp
  · simp

private def rightConeOpIso (p : X ⟶ C) :
    (relativeRightCone p).op ≅ simplicialRelativeLeftCone (SSet.opFunctor.map p) :=
  (isPushout_rightConeOp p).isoPushout

private theorem rightConeOpIso_cone (p : X ⟶ C) :
    SSet.opFunctor.map (cone p) ≫ (rightConeOpIso p).hom =
      (rightJoinOpIso X).hom ≫ simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) := by
  have h := (isPushout_rightConeOp p).inl_isoPushout_hom
  change ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p)) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) at h
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

private theorem rightConeOpIso_naturality {Y : SSet.{u}} {p : X ⟶ C} {q : Y ⟶ C}
    (f : X ⟶ Y) (hf : f ≫ q = p) :
    SSet.opFunctor.map (relativeRightConeMap f hf) ≫ (rightConeOpIso q).hom =
      (rightConeOpIso p).hom ≫ simplicialRelativeLeftConeMap (SSet.opFunctor.map f)
        (by rw [← Functor.map_comp, hf]) := by
  let po := isPushout_rightConeOp p
  refine po.hom_ext ?_ ?_
  · rw [Category.assoc, ← Functor.map_comp_assoc, cone_map, Functor.map_comp, Category.assoc,
      rightConeOpIso_cone, ← Category.assoc (SSet.opFunctor.map _), rightJoinOpIso_naturality,
      Category.assoc (rightJoinOpIso X).hom, Iso.inv_hom_id_assoc]
    have hs := po.inl_isoPushout_hom
    change ((rightJoinOpIso X).inv ≫ SSet.opFunctor.map (cone p)) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeLeg (SSet.opFunctor.map p) at hs
    rw [← Category.assoc, hs, simplicialRelativeLeftConeLeg_map]
    rfl
  · have hs := po.inr_isoPushout_hom
    change SSet.opFunctor.map (base p) ≫ (rightConeOpIso p).hom =
      simplicialRelativeLeftConeBase (SSet.opFunctor.map p) at hs
    rw [← Functor.map_comp_assoc, base_map, ← Category.assoc, hs, simplicialRelativeLeftConeBase_map]
    exact (isPushout_rightConeOp q).inr_isoPushout_hom

private theorem rightCone_isCategoricalEquivalence_of_contravariant {P Q : Over C}
    (f : P ⟶ Q) (hf : contravariantHEquivalences C f) :
    SimplicialMap.IsCategoricalEquivalence (relativeRightConeMap f.left f.w) := by
  have h := (covariantHEquivalences_iff ((overOpFunctor C).map f)).1
    ((contravariantHEquivalences_iff f).1 hf)
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (SSet.categoricalEquivalences_op_iff _).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso (rightConeOpIso Q.hom).hom).of_postcomp
  rw [rightConeOpIso_naturality]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp h


private theorem mono_simplicialRelativeLeftConeMap_of_mono_rightCone {P Q : Over C}
    (f : P ⟶ Q) [Mono (relativeRightConeMap f.left f.w)] :
    Mono (simplicialRelativeLeftConeMap ((overOpFunctor C).map f).left ((overOpFunctor C).map f).w) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have h := rightConeOpIso_naturality f.left f.w
  have hm : Mono (SSet.opFunctor.map (relativeRightConeMap f.left f.w) ≫ (rightConeOpIso Q.hom).hom) :=
    mono_comp _ _
  rw [h] at hm
  exact (mono_comp_iff_of_isIso _ _).1 hm


local notation "P" => Δ[0]

/-- Attaching left cones over a fixed base carries pushout squares to pushout squares. -/
private theorem isPushout_simplicialRelativeLeftConeMap {S : SSet.{u}} {A B C D : Over S}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}
    (po : IsPushout f.left g.left h.left k.left) :
    IsPushout (simplicialRelativeLeftConeMap f.left f.w) (simplicialRelativeLeftConeMap g.left g.w)
      (simplicialRelativeLeftConeMap h.left h.w) (simplicialRelativeLeftConeMap k.left k.w) := by
  let L := simplicialJoinUnderLeft P ⋙ Under.forget P
  let : (simplicialJoinUnderLeft P).IsLeftAdjoint := (simplicialJoinUnderLeftAdjunction P).isLeftAdjoint
  have poL := po.map L
  let F := simplicialRelativeLeftConeFunctor S
  have hop : IsPushout f g h k := IsPushout.of_map_of_faithful (Over.forget S) po
  have w : F.map f ≫ F.map h = F.map g ≫ F.map k := by
    rw [← F.map_comp, ← F.map_comp, hop.w]
  apply IsPushout.of_isColimit' ⟨w⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let a := simplicialRelativeLeftConeLeg B.hom ≫ s.inl
  let b := simplicialRelativeLeftConeLeg C.hom ≫ s.inr
  let c := simplicialRelativeLeftConeBase B.hom ≫ s.inl
  have ha : L.map f.left ≫ a = L.map g.left ≫ b := by
    change simplicialJoinBifunctor.map (𝟙 P ×ₘ f.left) ≫
      simplicialRelativeLeftConeLeg B.hom ≫ s.inl =
      simplicialJoinBifunctor.map (𝟙 P ×ₘ g.left) ≫
      simplicialRelativeLeftConeLeg C.hom ≫ s.inr
    rw [← simplicialRelativeLeftConeLeg_map_assoc f.left f.w,
      ← simplicialRelativeLeftConeLeg_map_assoc g.left g.w]
    exact congrArg (simplicialRelativeLeftConeLeg A.hom ≫ ·) s.condition
  have hb : simplicialRelativeLeftConeBase C.hom ≫ s.inr = c := by
    dsimp only [c]
    rw [← simplicialRelativeLeftConeBase_map_assoc f.left f.w,
      ← simplicialRelativeLeftConeBase_map_assoc g.left g.w]
    exact congrArg (simplicialRelativeLeftConeBase A.hom ≫ ·) s.condition.symm
  let e := poL.desc a b ha
  have he : simplicialJoinInr P D.left ≫ e = D.hom ≫ c := by
    apply po.hom_ext
    · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 P) h.left, Category.assoc]
      change simplicialJoinInr P B.left ≫ L.map h.left ≫ e = h.left ≫ (D.hom ≫ c)
      rw [poL.inl_desc, Over.w_assoc h]
      dsimp only [a, c]
      rw [← Category.assoc, pushout.condition, Category.assoc]
    · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 P) k.left, Category.assoc]
      change simplicialJoinInr P C.left ≫ L.map k.left ≫ e = k.left ≫ (D.hom ≫ c)
      rw [poL.inr_desc, Over.w_assoc k, ← hb]
      dsimp only [b]
      rw [← Category.assoc, pushout.condition, Category.assoc]
  let t : F.obj D ⟶ s.pt := pushout.desc e c he
  have h₁ : F.map h ≫ t = s.inl := by
    apply pushout.hom_ext
    · change simplicialRelativeLeftConeLeg B.hom ≫ simplicialRelativeLeftConeMap h.left h.w ≫ t = a
      rw [simplicialRelativeLeftConeLeg_map_assoc]
      change L.map h.left ≫ simplicialRelativeLeftConeLeg D.hom ≫ t = a
      rw [show simplicialRelativeLeftConeLeg D.hom ≫ t = e from pushout.inl_desc _ _ _]
      exact poL.inl_desc _ _ _
    · change simplicialRelativeLeftConeBase B.hom ≫ simplicialRelativeLeftConeMap h.left h.w ≫ t = c
      rw [simplicialRelativeLeftConeBase_map_assoc]
      exact pushout.inr_desc _ _ _
  have h₂ : F.map k ≫ t = s.inr := by
    apply pushout.hom_ext
    · change simplicialRelativeLeftConeLeg C.hom ≫ simplicialRelativeLeftConeMap k.left k.w ≫ t = b
      rw [simplicialRelativeLeftConeLeg_map_assoc]
      change L.map k.left ≫ simplicialRelativeLeftConeLeg D.hom ≫ t = b
      rw [show simplicialRelativeLeftConeLeg D.hom ≫ t = e from pushout.inl_desc _ _ _]
      exact poL.inr_desc _ _ _
    · change simplicialRelativeLeftConeBase C.hom ≫ simplicialRelativeLeftConeMap k.left k.w ≫ t = _
      rw [simplicialRelativeLeftConeBase_map_assoc, hb]
      exact pushout.inr_desc _ _ _
  refine ⟨t, h₁, h₂, fun {d} hd₁ hd₂ ↦ ?_⟩
  change F.map h ≫ d = s.inl at hd₁
  change F.map k ≫ d = s.inr at hd₂
  apply (IsPushout.of_hasPushout (simplicialJoinInr P D.left) D.hom).hom_ext
  · apply poL.hom_ext
    · change simplicialJoinBifunctor.map (𝟙 P ×ₘ h.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ d) =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ h.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ t)
      rw [← simplicialRelativeLeftConeLeg_map_assoc h.left h.w,
        ← simplicialRelativeLeftConeLeg_map_assoc h.left h.w]
      exact congrArg (simplicialRelativeLeftConeLeg B.hom ≫ ·) (hd₁.trans h₁.symm)
    · change simplicialJoinBifunctor.map (𝟙 P ×ₘ k.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ d) =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ k.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ t)
      rw [← simplicialRelativeLeftConeLeg_map_assoc k.left k.w,
        ← simplicialRelativeLeftConeLeg_map_assoc k.left k.w]
      exact congrArg (simplicialRelativeLeftConeLeg C.hom ≫ ·) (hd₂.trans h₂.symm)
  · change simplicialRelativeLeftConeBase D.hom ≫ d = simplicialRelativeLeftConeBase D.hom ≫ t
    rw [← simplicialRelativeLeftConeBase_map_assoc h.left h.w,
      ← simplicialRelativeLeftConeBase_map_assoc h.left h.w]
    exact congrArg (simplicialRelativeLeftConeBase B.hom ≫ ·) (hd₁.trans h₁.symm)


/-- A monomorphic contravariant equivalence allows every given map into a
right fibration over the same simplicial base to extend over that base. -/
theorem extends_into_rightFibration_of_contravariantHEquivalence
    {S : SSet.{u}} {A B Z : Over S} (f : A ⟶ B) [Mono f.left]
    (hf : contravariantHEquivalences S f) (hp : rightFibrations Z.hom) (k : A ⟶ Z) :
    ∃ l : B ⟶ Z, f ≫ l = k := by
  obtain ⟨_, p, rfl⟩ := Over.mk_surjective Z
  exact extends_into_rightFibration_of_relativeRightConeCategoricalEquivalence f
    (rightCone_isCategoricalEquivalence_of_contravariant f hf).categoricalEquivalences hp k

/-- Contravariant equivalences over a fixed base are preserved by cobase change
along monomorphisms. -/
theorem contravariantHEquivalences_of_isPushout_of_mono
    {S : SSet.{u}} {A B D E : Over S} {f : A ⟶ B} {g : A ⟶ D} {i : B ⟶ E} {j : D ⟶ E}
    [Mono g.left] (po : IsPushout f.left g.left i.left j.left)
    (hf : contravariantHEquivalences S f) : contravariantHEquivalences S j := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let F := overOpFunctor S
  have po' : IsPushout (F.map f).left (F.map g).left (F.map i).left (F.map j).left :=
    po.map SSet.opFunctor
  let : Mono (relativeRightConeMap g.left g.w) := mono_relativeRightConeMap g.left g.w
  let : Mono (simplicialRelativeLeftConeMap (F.map g).left (F.map g).w) :=
    mono_simplicialRelativeLeftConeMap_of_mono_rightCone g
  have hCone := isPushout_simplicialRelativeLeftConeMap po'
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hf ⊢
  exact .of_categoricalEquivalences _ (SSet.categoricalEquivalences_of_isPushout_of_mono
    hCone hf.categoricalEquivalences)

end
end HigherToposTheory
