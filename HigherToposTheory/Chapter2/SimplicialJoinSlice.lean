/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
# Restricting simplicial maps to the right block of a join

The right adjoint to pullback along the right inclusion of a simplicial join
adds the same left block. The proof uses the pinned shared decomposition into
spliced simplices and its compatibility with restriction to a pure block.

The proof of factorization through the right block adapts the argument in
Keima Akasaka's [SimplicialJoinRecognition](https://github.com/higher-category-formalization/lean-formalizations/blob/ef41125e018cd5ba13a5779955f73d09c939f747/LeanFormalizations/Quasicategories/SimplicialJoinRecognition.lean).
It extracts the right factor itself for the pullback comparison.
-/

public section

open CategoryTheory Limits Opposite SSet AugmentedSimplexCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories
  (color point endpoint pre_endpoint inl_color inr_color mono_inl mono_inr pure_left pure_right color_ext
    splice splice_left splice_right sameColor_induction disjoint_blocks through_block endpoints_ne block_cases
    simplicialJoinInl_naturality simplicialJoinInr_naturality simplex_ext)

local notation "sJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sJoinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sJoinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "sJoinBifunctor" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor

/-- Apply a simplicial map to the right block, with the left block fixed. -/
abbrev simplicialJoinMapRight (L : SSet.{u}) {R D : SSet.{u}} (d : D ⟶ R) :
    sJoin L D ⟶ sJoin L R :=
  (sJoinBifunctor).map (𝟙 L ×ₘ d)

local notation "joinMapRight" => simplicialJoinMapRight

private theorem joinMapRight_inl (L : SSet.{u}) {R D : SSet.{u}} (d : D ⟶ R) :
    sJoinInl L D ≫ joinMapRight L d = sJoinInl L R :=
  (simplicialJoinInl_naturality (𝟙 L) d).trans (Category.id_comp _)

private theorem joinMapRight_inr (L : SSet.{u}) {R D : SSet.{u}} (d : D ⟶ R) :
    sJoinInr L D ≫ joinMapRight L d = d ≫ sJoinInr L R :=
  simplicialJoinInr_naturality (𝟙 L) d

private theorem splice_joinMapRight {L R D : SSet.{u}} (d : D ⟶ R) {p q : ℕ}
    (x : Δ[p] ⟶ L) (y : Δ[q] ⟶ D) : splice x y ≫ joinMapRight L d = splice x (y ≫ d) := by
  rw [splice, splice, simplicialJoinMapRight, Category.assoc, ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.comp_id]

private theorem joinMapRight_color (L : SSet.{u}) {R D : SSet.{u}} (d : D ⟶ R) :
    joinMapRight L d ≫ color L R = color L D := by
  rw [color, color, simplicialJoinMapRight, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp]
  rw [show d ≫ point R = point D from SSet.comp_const _ _]

private theorem factors_through_splice_right {L R : SSet.{u}} {p q k : ℕ}
    {x : Δ[p] ⟶ L} {y : Δ[q] ⟶ R} {b : Δ[k] ⟶ Δ[p + q + 1]} {z : Δ[k] ⟶ R}
    (h : b ≫ splice x y = z ≫ sJoinInr L R) :
    ∃ e : Δ[k] ⟶ Δ[q], b = e ≫ stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) := by
  have hs : StrictMono (inr' ⦋p⦌ ⦋q⦌).toOrderHom := by
    intro i j hij
    simpa only [Fin.lt_def, inr'_eval, Fin.val_cast, Fin.val_natAdd,
      Nat.add_lt_add_iff_left] using hij
  exact through_block (n := p + q + 1) (p := q) (q := p)
    (inr' ⦋p⦌ ⦋q⦌) (inl' ⦋p⦌ ⦋q⦌) hs (fun l ↦ (block_cases _ _ l).symm)
    (splice x y ≫ color L R) b 1 0 (endpoints_ne 0).symm
    (by rw [← Category.assoc, h, Category.assoc, inr_color, pre_endpoint])
    (by rw [← Category.assoc, splice_left, Category.assoc, inl_color, pre_endpoint])

section JoinLift

variable {L R T D : SSet.{u}} (a : T ⟶ sJoin L R) (d : D ⟶ R)
  (g : pullback a (sJoinInr L R) ⟶ D)

private abbrev rightFaceLift {k : ℕ} (s : Δ[k] ⟶ T) (y : Δ[k] ⟶ R)
    (h : s ≫ a = y ≫ sJoinInr L R) : Δ[k] ⟶ pullback a (sJoinInr L R) :=
  pullback.lift s y h

private theorem rightFaceLift_precomp {k m : ℕ} (s : Δ[k] ⟶ T) (y : Δ[k] ⟶ R)
    (h : s ≫ a = y ≫ sJoinInr L R) (b : Δ[m] ⟶ Δ[k]) :
    b ≫ rightFaceLift a s y h = rightFaceLift a (b ≫ s) (b ≫ y) (by rw [Category.assoc, h, Category.assoc]) := by
  apply pullback.hom_ext <;> simp

private def JoinLiftCondition {k : ℕ} (s : Δ[k] ⟶ T) (τ : Δ[k] ⟶ sJoin L D) : Prop :=
  τ ≫ joinMapRight L d = s ≫ a ∧
  ∀ (m : ℕ) (b : Δ[m] ⟶ Δ[k]) (y : Δ[m] ⟶ R) (h : (b ≫ s) ≫ a = y ≫ sJoinInr L R),
    b ≫ τ = rightFaceLift a (b ≫ s) y h ≫ g ≫ sJoinInr L D

private theorem joinLiftCondition_precomp {k m : ℕ} {s : Δ[k] ⟶ T} {τ : Δ[k] ⟶ sJoin L D}
    (h : JoinLiftCondition a d g s τ) (b : Δ[m] ⟶ Δ[k]) :
    JoinLiftCondition a d g (b ≫ s) (b ≫ τ) := by
  constructor
  · rw [Category.assoc, h.1, Category.assoc]
  · intro j e y he
    simpa only [Category.assoc] using h.2 j (e ≫ b) y (by simpa only [Category.assoc] using he)

private theorem joinLiftCondition_exists {k : ℕ} (s : Δ[k] ⟶ T)
    (hgd : g ≫ d = pullback.snd a (sJoinInr L R)) :
    ∃ τ, JoinLiftCondition a d g s τ := by
  let P := fun (n : ℕ) (σ _ : Δ[n] ⟶ sJoin L R) ↦
    ∀ y : Δ[n] ⟶ T, y ≫ a = σ → ∃ τ, JoinLiftCondition a d g y τ
  apply sameColor_induction P ?_ ?_ ?_ (s ≫ a) (s ≫ a) rfl s rfl
  · intro m x _ y hy
    refine ⟨x ≫ sJoinInl L D, ⟨by rw [Category.assoc, joinMapRight_inl, hy], ?_⟩⟩
    intro n b z hz
    rw [Category.assoc, hy, ← Category.assoc] at hz
    exact (disjoint_blocks _ _ hz).elim
  · intro m x _ y hy
    let α := rightFaceLift a y x hy
    have hα : (α ≫ g) ≫ d = x := by rw [Category.assoc, hgd, pullback.lift_snd]
    refine ⟨(α ≫ g) ≫ sJoinInr L D, ⟨?_, ?_⟩⟩
    · rw [Category.assoc, joinMapRight_inr, ← Category.assoc, hα, hy]
    · intro n b z hz
      have : Mono (sJoinInr L R) := mono_inr _ _
      have hz' : b ≫ x = z := (cancel_mono (sJoinInr L R)).mp (by
        rw [Category.assoc, ← hy, ← Category.assoc]
        exact hz)
      subst z
      rw [← Category.assoc, ← Category.assoc, rightFaceLift_precomp]
      rfl
  · intro p q x _ y _ σ hσ
    let r := stdSimplex.map (inr' ⦋p⦌ ⦋q⦌)
    have hr : (r ≫ σ) ≫ a = y ≫ sJoinInr L R := by rw [Category.assoc, hσ, splice_right]
    let α := rightFaceLift a (r ≫ σ) y hr
    have hα : (α ≫ g) ≫ d = y := by rw [Category.assoc, hgd, pullback.lift_snd]
    refine ⟨splice x (α ≫ g), ⟨by rw [splice_joinMapRight, hα, hσ], ?_⟩⟩
    intro n b z hz
    have hz' : b ≫ splice x y = z ≫ sJoinInr L R := by
      rw [Category.assoc, hσ] at hz
      exact hz
    obtain ⟨e, rfl⟩ := factors_through_splice_right hz'
    have : Mono (sJoinInr L R) := mono_inr _ _
    have hz'' : e ≫ y = z := (cancel_mono (sJoinInr L R)).mp (by
      rw [Category.assoc, ← splice_right x y, ← Category.assoc]
      exact hz')
    subst z
    rw [Category.assoc, splice_right]
    rw [← Category.assoc, ← Category.assoc, rightFaceLift_precomp]
    apply congrArg (fun (h : Δ[n] ⟶ pullback a (sJoinInr L R)) ↦ h ≫ g ≫ sJoinInr L D)
    apply pullback.hom_ext <;> simp [Category.assoc, r]

private theorem joinLiftCondition_unique {k : ℕ} {s : Δ[k] ⟶ T} {τ υ : Δ[k] ⟶ sJoin L D}
    (hτ : JoinLiftCondition a d g s τ) (hυ : JoinLiftCondition a d g s υ) : τ = υ := by
  have hc : τ ≫ color L D = υ ≫ color L D := by
    rw [← joinMapRight_color L d, ← Category.assoc, hτ.1, ← Category.assoc, hυ.1]
  apply color_ext τ υ hc
  intro m b i hcol
  fin_cases i
  · have ht : (b ≫ τ) ≫ color L D = endpoint Δ[m] 0 := by
      rwa [Category.assoc, hc]
    obtain ⟨x, hx⟩ := pure_left (b ≫ τ) ht
    obtain ⟨y, hy⟩ := pure_left (b ≫ υ) (by rw [Category.assoc]; exact hcol)
    have hz : (b ≫ τ) ≫ joinMapRight L d = (b ≫ υ) ≫ joinMapRight L d := by
      rw [Category.assoc, hτ.1, Category.assoc, hυ.1]
    rw [hx, hy, Category.assoc, Category.assoc, joinMapRight_inl] at hz
    have : Mono (sJoinInl L R) := mono_inl _ _
    have := (cancel_mono (sJoinInl L R)).mp hz
    rw [hx, hy, this]
  · obtain ⟨y, hy⟩ := pure_right (b ≫ υ) (by rw [Category.assoc]; exact hcol)
    have h : (b ≫ s) ≫ a = (y ≫ d) ≫ sJoinInr L R := by
      rw [Category.assoc, ← hυ.1, ← Category.assoc, hy, Category.assoc, joinMapRight_inr, Category.assoc]
    exact (hτ.2 m b _ h).trans (hυ.2 m b _ h).symm

private theorem joinLiftCondition_existsUnique {k : ℕ} (s : Δ[k] ⟶ T)
    (hgd : g ≫ d = pullback.snd a (sJoinInr L R)) :
    ∃! τ, JoinLiftCondition a d g s τ := by
  obtain ⟨τ, hτ⟩ := joinLiftCondition_exists a d g s hgd
  exact ⟨τ, hτ, fun υ hυ ↦ joinLiftCondition_unique a d g hυ hτ⟩

private def chooseJoinLift (hgd : g ≫ d = pullback.snd a (sJoinInr L R)) : T ⟶ sJoin L D where
  app k := TypeCat.ofHom fun s ↦ SSet.yonedaEquiv
    (joinLiftCondition_existsUnique a d g (SSet.yonedaEquiv.symm s) hgd).exists.choose
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ b
    apply ConcreteCategory.hom_ext
    intro z
    let s : Δ[n] ⟶ T := SSet.yonedaEquiv.symm z
    let β := b.unop
    change SSet.yonedaEquiv (joinLiftCondition_existsUnique a d g
      (SSet.yonedaEquiv.symm (T.map β.op z)) hgd).exists.choose =
      (sJoin L D).map β.op (SSet.yonedaEquiv (joinLiftCondition_existsUnique a d g s hgd).exists.choose)
    rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_naturality]
    exact congrArg SSet.yonedaEquiv ((joinLiftCondition_existsUnique a d g _ hgd).unique
      (joinLiftCondition_existsUnique a d g _ hgd).exists.choose_spec
      (joinLiftCondition_precomp a d g (joinLiftCondition_existsUnique a d g s hgd).exists.choose_spec _))

private theorem chooseJoinLift_spec (hgd : g ≫ d = pullback.snd a (sJoinInr L R))
    {k : ℕ} (s : Δ[k] ⟶ T) : JoinLiftCondition a d g s (s ≫ chooseJoinLift a d g hgd) := by
  have h : s ≫ chooseJoinLift a d g hgd = (joinLiftCondition_existsUnique a d g s hgd).exists.choose := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (joinLiftCondition_existsUnique a d g
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s)) hgd).exists.choose = _
    rw [Equiv.symm_apply_apply]
  rw [h]
  exact (joinLiftCondition_existsUnique a d g s hgd).exists.choose_spec

private theorem joinLiftCondition_of_lift {f : T ⟶ sJoin L D}
    (hf : f ≫ joinMapRight L d = a) (hr : pullback.fst a (sJoinInr L R) ≫ f = g ≫ sJoinInr L D)
    {k : ℕ} (s : Δ[k] ⟶ T) : JoinLiftCondition a d g s (s ≫ f) := by
  refine ⟨by rw [Category.assoc, hf], ?_⟩
  intro m b y h
  calc
    b ≫ s ≫ f = (rightFaceLift a (b ≫ s) y h ≫ pullback.fst _ _) ≫ f := by
      rw [rightFaceLift, pullback.lift_fst, Category.assoc]
    _ = _ := by rw [Category.assoc, hr]

/-- A map over a simplicial join lifts after changing the right block exactly
from a specified lift on the inverse image of that block. -/
theorem existsUnique_simplicialJoinRightLift (hgd : g ≫ d = pullback.snd a (sJoinInr L R)) :
    ∃! f : T ⟶ sJoin L D,
      f ≫ joinMapRight L d = a ∧ pullback.fst a (sJoinInr L R) ≫ f = g ≫ sJoinInr L D := by
  let f := chooseJoinLift a d g hgd
  have hb : f ≫ joinMapRight L d = a := by
    apply simplex_ext
    intro n s
    simpa only [Category.assoc] using (chooseJoinLift_spec a d g hgd s).1
  have hr : pullback.fst a (sJoinInr L R) ≫ f = g ≫ sJoinInr L D := by
    apply simplex_ext
    intro n s
    let t := s ≫ pullback.fst a (sJoinInr L R)
    let y := s ≫ pullback.snd a (sJoinInr L R)
    have h : (𝟙 _ ≫ t) ≫ a = y ≫ sJoinInr L R := by
      simp only [Category.id_comp, t, y, Category.assoc, pullback.condition]
    have he : rightFaceLift a (𝟙 _ ≫ t) y h = s := by
      apply pullback.hom_ext <;> simp [t, y]
    have hface := (chooseJoinLift_spec a d g hgd t).2 n (𝟙 _) y h
    rw [he] at hface
    simpa only [Category.id_comp, t, Category.assoc] using hface
  refine ⟨f, ⟨hb, hr⟩, fun e he ↦ ?_⟩
  apply simplex_ext
  intro n s
  exact joinLiftCondition_unique a d g (joinLiftCondition_of_lift a d g he.1 he.2 s)
    (chooseJoinLift_spec a d g hgd s)

private theorem existsUnique_simplicialJoinRightRestriction (f : T ⟶ sJoin L D)
    (hf : f ≫ joinMapRight L d = a) :
    ∃! q : pullback a (sJoinInr L R) ⟶ D,
      q ≫ d = pullback.snd a (sJoinInr L R) ∧ pullback.fst a (sJoinInr L R) ≫ f = q ≫ sJoinInr L D := by
  let F := pullback.fst a (sJoinInr L R) ≫ f
  have hF : F ≫ joinMapRight L d = pullback.snd a (sJoinInr L R) ≫ sJoinInr L R := by
    change (pullback.fst a (sJoinInr L R) ≫ f) ≫ joinMapRight L d = _
    rw [Category.assoc, hf, pullback.condition]
  have hcolor : F ≫ color L D = endpoint _ 1 := by
    rw [← joinMapRight_color L d, ← Category.assoc, hF, Category.assoc, inr_color, pre_endpoint]
  obtain ⟨q, hq⟩ := pure_right F hcolor
  have : Mono (sJoinInr L R) := mono_inr _ _
  have hqd : q ≫ d = pullback.snd a (sJoinInr L R) := by
    apply (cancel_mono (sJoinInr L R)).mp
    rw [Category.assoc, ← joinMapRight_inr, ← Category.assoc, ← hq, hF]
  have : Mono (sJoinInr L D) := mono_inr _ _
  exact ⟨q, ⟨hqd, hq⟩, fun c hc ↦ (cancel_mono (sJoinInr L D)).mp (hc.2.symm.trans hq)⟩

end JoinLift

private theorem joinMapRight_comp (L : SSet.{u}) {A B D : SSet.{u}}
    (f : A ⟶ B) (g : B ⟶ D) : joinMapRight L (f ≫ g) = joinMapRight L f ≫ joinMapRight L g := by
  rw [simplicialJoinMapRight, simplicialJoinMapRight, simplicialJoinMapRight,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]

/-- Join with a fixed left block, over the join of that block and the base. -/
abbrev simplicialJoinRightOver (L R : SSet.{u}) : Over R ⥤ Over (sJoin L R) where
  obj X := Over.mk (joinMapRight L X.hom)
  map f := Over.homMk (joinMapRight L f.left) (by dsimp; rw [← joinMapRight_comp, Over.w f])
  map_id X := by
    apply Over.OverMorphism.ext
    exact (sJoinBifunctor).map_id (L, X.left)
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact joinMapRight_comp L f.left g.left

private def joinOverLift (L R : SSet.{u}) {X : Over (sJoin L R)} {Y : Over R}
    (g : (Over.pullback (sJoinInr L R)).obj X ⟶ Y) : X ⟶ (simplicialJoinRightOver L R).obj Y :=
  let h := existsUnique_simplicialJoinRightLift X.hom Y.hom g.left (Over.w g)
  Over.homMk h.choose h.choose_spec.1.1

private theorem joinOverLift_spec (L R : SSet.{u}) {X : Over (sJoin L R)} {Y : Over R}
    (g : (Over.pullback (sJoinInr L R)).obj X ⟶ Y) :
    pullback.fst _ _ ≫ (joinOverLift L R g).left = g.left ≫ sJoinInr L Y.left :=
  (existsUnique_simplicialJoinRightLift X.hom Y.hom g.left (Over.w g)).choose_spec.1.2

private def joinOverRestriction (L R : SSet.{u}) {X : Over (sJoin L R)} {Y : Over R}
    (f : X ⟶ (simplicialJoinRightOver L R).obj Y) : (Over.pullback (sJoinInr L R)).obj X ⟶ Y :=
  let h := existsUnique_simplicialJoinRightRestriction X.hom Y.hom f.left (Over.w f)
  Over.homMk h.choose h.choose_spec.1.1

private theorem joinOverRestriction_spec (L R : SSet.{u}) {X : Over (sJoin L R)} {Y : Over R}
    (f : X ⟶ (simplicialJoinRightOver L R).obj Y) :
    pullback.fst _ _ ≫ f.left = (joinOverRestriction L R f).left ≫ sJoinInr L Y.left :=
  (existsUnique_simplicialJoinRightRestriction X.hom Y.hom f.left (Over.w f)).choose_spec.1.2

private def joinOverHomEquiv (L R : SSet.{u}) (X : Over (sJoin L R)) (Y : Over R) :
    ((Over.pullback (sJoinInr L R)).obj X ⟶ Y) ≃ (X ⟶ (simplicialJoinRightOver L R).obj Y) where
  toFun := joinOverLift L R
  invFun := joinOverRestriction L R
  left_inv g := by
    apply Over.OverMorphism.ext
    apply (existsUnique_simplicialJoinRightRestriction X.hom Y.hom (joinOverLift L R g).left (Over.w _)).unique
    · exact ⟨Over.w _, joinOverRestriction_spec L R _⟩
    · exact ⟨Over.w _, joinOverLift_spec L R _⟩
  right_inv f := by
    apply Over.OverMorphism.ext
    apply (existsUnique_simplicialJoinRightLift X.hom Y.hom (joinOverRestriction L R f).left (Over.w _)).unique
    · exact ⟨Over.w _, joinOverLift_spec L R _⟩
    · exact ⟨Over.w _, joinOverRestriction_spec L R _⟩

/-- Restricting over a join to its right input has the right extension given
by joining with the original left input. -/
def simplicialJoinRightOverAdjunction (L R : SSet.{u}) :
    Over.pullback (sJoinInr L R) ⊣ simplicialJoinRightOver L R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := joinOverHomEquiv L R
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply Over.OverMorphism.ext
      change (joinOverRestriction L R (f ≫ g)).left =
        (((Over.pullback (sJoinInr L R)).map f) ≫ joinOverRestriction L R g).left
      apply (existsUnique_simplicialJoinRightRestriction X'.hom Y.hom (f ≫ g).left (Over.w _)).unique
      · exact ⟨Over.w _, joinOverRestriction_spec L R _⟩
      · refine ⟨Over.w (((Over.pullback (sJoinInr L R)).map f) ≫ joinOverRestriction L R g), ?_⟩
        have h : ((Over.pullback (sJoinInr L R)).map f).left ≫ pullback.fst X.hom (sJoinInr L R) =
            pullback.fst X'.hom (sJoinInr L R) ≫ f.left := pullback.lift_fst _ _ _
        change pullback.fst X'.hom (sJoinInr L R) ≫ f.left ≫ g.left =
          (((Over.pullback (sJoinInr L R)).map f).left ≫ (joinOverRestriction L R g).left) ≫ _
        rw [← Category.assoc, ← h, Category.assoc, joinOverRestriction_spec L R g, Category.assoc]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply Over.OverMorphism.ext
      change (joinOverLift L R (f ≫ g)).left = (joinOverLift L R f ≫ (simplicialJoinRightOver L R).map g).left
      apply (existsUnique_simplicialJoinRightLift X.hom Y'.hom (f ≫ g).left (Over.w _)).unique
      · exact ⟨Over.w _, joinOverLift_spec L R _⟩
      · refine ⟨Over.w (joinOverLift L R f ≫ (simplicialJoinRightOver L R).map g), ?_⟩
        change pullback.fst X.hom (sJoinInr L R) ≫ (joinOverLift L R f).left ≫ joinMapRight L g.left =
          (f.left ≫ g.left) ≫ _
        rw [← Category.assoc, joinOverLift_spec L R f, Category.assoc, joinMapRight_inr, Category.assoc] }

/-- The adjoint map restricts along the specified pullback inclusion to the
original right-block map. -/
theorem simplicialJoinRightOverAdjunction_homEquiv_restriction {L R : SSet.{u}}
    {X : Over (sJoin L R)} {Y : Over R} (g : (Over.pullback (sJoinInr L R)).obj X ⟶ Y) :
    pullback.fst _ _ ≫ ((simplicialJoinRightOverAdjunction L R).homEquiv _ _ g).left =
      g.left ≫ sJoinInr L Y.left := by
  simp only [simplicialJoinRightOverAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact joinOverLift_spec L R g

local notation "aug" => LeanFormalizations.Quasicategories.terminalAugmentation
local notation "cutTerms" => LeanFormalizations.Quasicategories.simplicialJoinCutTerms
local notation "cutEquiv" => LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv

private theorem augmentedPullbackAt {P X Y Z : SSet.{u}} {l : P ⟶ X} {r : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback l r f g) (j : AugmentedSimplexCategoryᵒᵖ) :
    IsPullback (((aug).map l).app j) (((aug).map r).app j) (((aug).map f).app j) (((aug).map g).app j) := by
  rcases j with ⟨j⟩
  cases j with
  | of j => exact h.app (op j)
  | star =>
    change IsPullback (𝟙 PUnit) (𝟙 PUnit) (𝟙 PUnit) (𝟙 PUnit)
    exact IsPullback.of_vert_isIso ⟨rfl⟩

/-- Apply a simplicial map to the left block, with the right block fixed. -/
abbrev simplicialJoinMapLeft (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) : sJoin X K ⟶ sJoin Y K :=
  (sJoinBifunctor).map (f ×ₘ 𝟙 K)

private theorem simplicialJoinMapLeft_comp (K : SSet.{u}) {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    simplicialJoinMapLeft K (f ≫ g) = simplicialJoinMapLeft K f ≫ simplicialJoinMapLeft K g := by
  rw [simplicialJoinMapLeft, simplicialJoinMapLeft, simplicialJoinMapLeft,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]

private abbrev cutLeft (j : SimplexCategoryᵒᵖ) (c : Fin (j.unop.len + 2)) : AugmentedSimplexCategoryᵒᵖ :=
  (LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of j.unop) c).left.1

private theorem simplicialJoinMapLeft_cut {K X Y : SSet.{u}} (f : X ⟶ Y)
    (j : SimplexCategoryᵒᵖ) (c : Fin (j.unop.len + 2)) (x : cutTerms X K j c) :
    (simplicialJoinMapLeft K f).app j (cutEquiv X K j ⟨c, x⟩) =
      cutEquiv Y K j ⟨c, (((aug).map f).app (cutLeft j c) x.1, x.2)⟩ := by
  rw [simplicialJoinMapLeft, LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- Joining on the right with a fixed simplicial set preserves pullback
squares. In each degree the two maps preserve the same ordered cut. -/
theorem isPullback_simplicialJoinMapLeft (K : SSet.{u}) {P X Y Z : SSet.{u}} {l : P ⟶ X} {r : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback l r f g) :
    IsPullback (simplicialJoinMapLeft K l) (simplicialJoinMapLeft K r)
      (simplicialJoinMapLeft K f) (simplicialJoinMapLeft K g) := by
  apply IsPullback.of_forall_isPullback_app
  intro j
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · have w : simplicialJoinMapLeft K l ≫ simplicialJoinMapLeft K f =
        simplicialJoinMapLeft K r ≫ simplicialJoinMapLeft K g := by
      rw [← simplicialJoinMapLeft_comp, ← simplicialJoinMapLeft_comp, h.w]
    exact congrArg (fun k : sJoin P K ⟶ sJoin Z K ↦ k.app j) w
  · intro s t ⟨h₁, h₂⟩
    obtain ⟨⟨c, x⟩, rfl⟩ := (cutEquiv P K j).surjective s
    obtain ⟨⟨e, y⟩, rfl⟩ := (cutEquiv P K j).surjective t
    rw [simplicialJoinMapLeft_cut, simplicialJoinMapLeft_cut] at h₁
    have eq := congrArg Sigma.fst ((cutEquiv X K j).injective h₁)
    dsimp at eq
    subst e
    rw [simplicialJoinMapLeft_cut, simplicialJoinMapLeft_cut] at h₂
    have h₁' := eq_of_heq (Sigma.mk.inj ((cutEquiv X K j).injective h₁)).2
    have h₂' := eq_of_heq (Sigma.mk.inj ((cutEquiv Y K j).injective h₂)).2
    have e₁ := Types.ext_of_isPullback (augmentedPullbackAt h (cutLeft j c))
      (congrArg Prod.fst h₁') (congrArg Prod.fst h₂')
    have e₂ := congrArg Prod.snd h₁'
    rw [Prod.ext e₁ e₂]
  · intro s t hst
    obtain ⟨⟨c, x⟩, rfl⟩ := (cutEquiv X K j).surjective s
    obtain ⟨⟨e, y⟩, rfl⟩ := (cutEquiv Y K j).surjective t
    rw [simplicialJoinMapLeft_cut, simplicialJoinMapLeft_cut] at hst
    have eq := congrArg Sigma.fst ((cutEquiv Z K j).injective hst)
    dsimp at eq
    subst e
    have h' := eq_of_heq (Sigma.mk.inj ((cutEquiv Z K j).injective hst)).2
    obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback (augmentedPullbackAt h (cutLeft j c)) x.1 y.1
      (congrArg Prod.fst h')
    refine ⟨cutEquiv P K j ⟨c, (z, x.2)⟩, ?_, ?_⟩
    · rw [simplicialJoinMapLeft_cut]
      exact congrArg (fun w : cutTerms X K j c ↦ cutEquiv X K j ⟨c, w⟩) (Prod.ext hz₁ rfl)
    · rw [simplicialJoinMapLeft_cut]
      have he : x.2 = y.2 := congrArg Prod.snd h'
      exact congrArg (fun w : cutTerms Y K j c ↦ cutEquiv Y K j ⟨c, w⟩) (Prod.ext hz₂ he)

end

end HigherToposTheory
