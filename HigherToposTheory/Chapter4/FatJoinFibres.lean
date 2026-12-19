/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Imported through `import all` and used unchanged: the private helpers `endpoint`, `pre_endpoint`,
`endpoints_ne`, `factor_of_simplices`, `mono_inl`, `mono_inr` and `color_ext` of Keima Akasaka's
`LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean`, and the private
`isPullback_of_endpoint_factorization` that ochachacha added to the same file, at revision
add9228c0df77a23adcc9653d123929c556bdde1. The statements of `isPullback_fatJoinInl_projection`
and `isPullback_fatJoinInr_projection` follow ochachacha's `isPullback_simplicialJoinInl_color`
and `isPullback_simplicialJoinInr_color` there, with the fat join in place of the join.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.FatJoin
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The fat join over the interval

This file completes the remark after
[HTT Definition 4.2.1.1, printed p. 239](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=257)
and the paragraph before HTT Proposition 4.2.1.2 on p. 240.

* **Invariance with the printed hypotheses.** If `f : X ⟶ X'` and `g : Y ⟶ Y'` are categorical
  equivalences in the sense of HTT Definition 1.1.5.14, so is `fatJoin.map f g`
  (`isCategoricalEquivalence_fatJoin_map_of_isCategoricalEquivalence`). Both directions of HTT
  Proposition 2.2.5.8 reduce this to `categoricalEquivalences_fatJoin_map`.
* **Fibres.** Over the vertex `0` of `Δ¹`, the projection `fatJoinProjection X Y` has fibre `X`
  (`isPullback_fatJoinInl_projection`), and over `1` it has fibre `Y`
  (`isPullback_fatJoinInr_projection`). A simplex of the cylinder `X × Y × Δ¹` whose time
  coordinate is constant lies at one end, and that end is glued to `X` or to `Y`.
* **Uniqueness.** A map `X ⋄ Y ⟶ X ⋆ Y` over `Δ¹` that restricts to the two join inclusions
  is `fatJoinComparison X Y` (`eq_fatJoinComparison`). By the shared `color_ext`, two maps into
  a join over the same map to `Δ¹` agree once they agree on every simplex that lies over a
  vertex. By the fibre squares, such a simplex of `X ⋄ Y` comes from `X` or from `Y`.

The shared adjunction for joins over `Δ¹` of hub issue #2611, whose left adjoint takes the two
fibres, would also give the uniqueness. Once the pin includes it, it can replace this proof.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- **The remark after HTT Definition 4.2.1.1, with the printed hypotheses.** Categorical
equivalences `X ⟶ X'` and `Y ⟶ Y'` in the sense of HTT Definition 1.1.5.14 induce one
`X ⋄ Y ⟶ X' ⋄ Y'`. The converse direction of HTT Proposition 2.2.5.8 puts both maps in the
shared test, where `categoricalEquivalences_fatJoin_map` applies. -/
theorem isCategoricalEquivalence_fatJoin_map_of_isCategoricalEquivalence {X X' Y Y' : SSet.{u}}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (fatJoin.map f g) :=
  isCategoricalEquivalence_fatJoin_map hf.categoricalEquivalences hg.categoricalEquivalences

section Fibres

local notation "endpoint" => LeanFormalizations.Quasicategories.endpoint

variable (X Y : SSet.{u})

/-- The inclusion of `X` in `X ⋄ Y` is a monomorphism: followed by the comparison, it is the
inclusion of `X` in the join. -/
instance mono_fatJoinInl : Mono (fatJoinInl X Y) := by
  have : Mono (simplicialJoinInl X Y) := LeanFormalizations.Quasicategories.mono_inl X Y
  exact mono_of_mono_fac (fatJoinInl_comparison X Y)

/-- The inclusion of `Y` in `X ⋄ Y` is a monomorphism. -/
instance mono_fatJoinInr : Mono (fatJoinInr X Y) := by
  have : Mono (simplicialJoinInr X Y) := LeanFormalizations.Quasicategories.mono_inr X Y
  exact mono_of_mono_fac (fatJoinInr_comparison X Y)

variable {X Y}

/-- Every simplex of `X ⋄ Y` comes from `X`, from `Y` or from the cylinder. -/
private theorem simplex_cases {k : ℕ} (σ : Δ[k] ⟶ fatJoin X Y) :
    (∃ x, σ = x ≫ fatJoinInl X Y) ∨ (∃ y, σ = y ≫ fatJoinInr X Y) ∨
      ∃ c, σ = c ≫ fatJoinCylinder X Y := by
  let n : SimplexCategoryᵒᵖ := op ⦋k⦌
  have hu : IsPushout ((fatJoinUpperEnd X Y).app n) ((snd X Y).app n)
      ((pushout.inl (fatJoinUpperEnd X Y) (snd X Y)).app n)
      ((pushout.inr (fatJoinUpperEnd X Y) (snd X Y)).app n) :=
    (IsPushout.of_hasPushout (fatJoinUpperEnd X Y) (snd X Y)).map
      ((evaluation _ (Type u)).obj n)
  have hl : IsPushout ((SSet.ι₀ : X ⊗ Y ⟶ _).app n) ((fst X Y).app n)
      ((pushout.inl (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app n)
      ((pushout.inr (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app n) :=
    (IsPushout.of_hasPushout (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).map
      ((evaluation _ (Type u)).obj n)
  have key {A : SSet.{u}} (j : A ⟶ fatJoin X Y) (a : A.obj n)
      (h : j.app n a = SSet.yonedaEquiv σ) : σ = SSet.yonedaEquiv.symm a ≫ j :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h])
  obtain ⟨p, hp⟩ | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout hu (SSet.yonedaEquiv σ)
  · obtain ⟨c, rfl⟩ | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout hl p
    · exact .inr (.inr ⟨_, key (fatJoinCylinder X Y) c hp⟩)
    · exact .inl ⟨_, key (fatJoinInl X Y) x hp⟩
  · exact .inr (.inl ⟨_, key (fatJoinInr X Y) y hy⟩)

/-- A simplex of `X ⋄ Y` over the vertex `0` of `Δ¹` comes from `X`. -/
private theorem exists_inl_of_simplex {k : ℕ} (σ : Δ[k] ⟶ fatJoin X Y)
    (hσ : σ ≫ fatJoinProjection X Y = endpoint Δ[k] 0) : ∃ x, σ = x ≫ fatJoinInl X Y := by
  obtain h | ⟨y, rfl⟩ | ⟨c, rfl⟩ := simplex_cases σ
  · exact h
  · rw [Category.assoc, fatJoinInr_projection, SSet.comp_const] at hσ
    exact (LeanFormalizations.Quasicategories.endpoints_ne k hσ.symm).elim
  · rw [Category.assoc, fatJoinCylinder_projection] at hσ
    refine ⟨c ≫ fst _ _ ≫ fst X Y, ?_⟩
    have hc : c = (c ≫ fst _ _) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
      · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const, hσ]
    conv_lhs => rw [hc]
    simp only [Category.assoc, ι₀_fatJoinCylinder]

/-- A simplex of `X ⋄ Y` over the vertex `1` of `Δ¹` comes from `Y`. -/
private theorem exists_inr_of_simplex {k : ℕ} (σ : Δ[k] ⟶ fatJoin X Y)
    (hσ : σ ≫ fatJoinProjection X Y = endpoint Δ[k] 1) : ∃ y, σ = y ≫ fatJoinInr X Y := by
  obtain ⟨x, rfl⟩ | h | ⟨c, rfl⟩ := simplex_cases σ
  · rw [Category.assoc, fatJoinInl_projection, SSet.comp_const] at hσ
    exact (LeanFormalizations.Quasicategories.endpoints_ne k hσ).elim
  · exact h
  · rw [Category.assoc, fatJoinCylinder_projection] at hσ
    refine ⟨c ≫ fst _ _ ≫ snd X Y, ?_⟩
    have hc : c = (c ≫ fst _ _) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
      · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const, hσ]
    conv_lhs => rw [hc]
    simp only [Category.assoc, ι₁_fatJoinCylinder]

/-- A map into `X ⋄ Y` over the vertex `0` of `Δ¹` factors through `X`. -/
private theorem exists_inl {T : SSet.{u}} (a : T ⟶ fatJoin X Y)
    (ha : a ≫ fatJoinProjection X Y = endpoint T 0) : ∃ x, a = x ≫ fatJoinInl X Y :=
  LeanFormalizations.Quasicategories.factor_of_simplices a (fatJoinInl X Y) fun k σ ↦
    exists_inl_of_simplex (σ ≫ a) (by rw [Category.assoc, ha, SSet.comp_const])

/-- A map into `X ⋄ Y` over the vertex `1` of `Δ¹` factors through `Y`. -/
private theorem exists_inr {T : SSet.{u}} (a : T ⟶ fatJoin X Y)
    (ha : a ≫ fatJoinProjection X Y = endpoint T 1) : ∃ y, a = y ≫ fatJoinInr X Y :=
  LeanFormalizations.Quasicategories.factor_of_simplices a (fatJoinInr X Y) fun k σ ↦
    exists_inr_of_simplex (σ ≫ a) (by rw [Category.assoc, ha, SSet.comp_const])

variable (X Y)

/-- **The fibre of `p : X ⋄ Y ⟶ Δ¹` over `0` is `X`** (HTT p. 240): the square formed by
`fatJoinInl`, the projection and the vertex `0` of `Δ¹` is a pullback. -/
theorem isPullback_fatJoinInl_projection :
    IsPullback (fatJoinInl X Y) (SSet.stdSimplex.isTerminalObj₀.from X) (fatJoinProjection X Y)
      (SSet.stdSimplex.δ (1 : Fin 2)) := by
  refine LeanFormalizations.Quasicategories.isPullback_of_endpoint_factorization ?_ fun s ↦ ?_
  · rw [fatJoinInl_projection, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
  · obtain ⟨a, ha⟩ := exists_inl s.fst (s.condition.trans
      ((congrArg (s.snd ≫ ·) SSet.stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)))
    exact ⟨a, ha.symm⟩

/-- **The fibre of `p : X ⋄ Y ⟶ Δ¹` over `1` is `Y`** (HTT p. 240): the square formed by
`fatJoinInr`, the projection and the vertex `1` of `Δ¹` is a pullback. -/
theorem isPullback_fatJoinInr_projection :
    IsPullback (fatJoinInr X Y) (SSet.stdSimplex.isTerminalObj₀.from Y) (fatJoinProjection X Y)
      (SSet.stdSimplex.δ (0 : Fin 2)) := by
  refine LeanFormalizations.Quasicategories.isPullback_of_endpoint_factorization ?_ fun s ↦ ?_
  · rw [fatJoinInr_projection, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · obtain ⟨a, ha⟩ := exists_inr s.fst (s.condition.trans
      ((congrArg (s.snd ≫ ·) SSet.stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)))
    exact ⟨a, ha.symm⟩

variable {X Y}

/-- **Uniqueness of the comparison** (HTT p. 240). A map `X ⋄ Y ⟶ X ⋆ Y` that lies over `Δ¹`,
that is, whose composite with `X ⋆ Y ⟶ Δ⁰ ⋆ Δ⁰ ≅ Δ¹` is `fatJoinProjection`, and that restricts
to the inclusions of `X` and of `Y` in the join is `fatJoinComparison X Y`. -/
theorem eq_fatJoinComparison {h : fatJoin X Y ⟶ simplicialJoin X Y}
    (hl : fatJoinInl X Y ≫ h = simplicialJoinInl X Y)
    (hr : fatJoinInr X Y ≫ h = simplicialJoinInr X Y)
    (hp : h ≫ simplicialJoinBifunctor.map
        (SSet.stdSimplex.isTerminalObj₀.from X ×ₘ SSet.stdSimplex.isTerminalObj₀.from Y) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      fatJoinProjection X Y) :
    h = fatJoinComparison X Y := by
  have hc : LeanFormalizations.Quasicategories.color X Y = simplicialJoinBifunctor.map
      (SSet.stdSimplex.isTerminalObj₀.from X ×ₘ SSet.stdSimplex.isTerminalObj₀.from Y) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom :=
    LeanFormalizations.Quasicategories.simplicialJoinColor_eq X Y
  have hφ := fatJoinComparison_comp_projection X Y
  rw [← hc] at hp hφ
  refine LeanFormalizations.Quasicategories.color_ext _ _ (hp.trans hφ.symm)
    fun k a i ha ↦ ?_
  replace ha : a ≫ fatJoinProjection X Y = endpoint Δ[k] i := by
    rw [← hφ]
    exact ha
  fin_cases i
  · obtain ⟨x, rfl⟩ := exists_inl a ha
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
      (hl.trans (fatJoinInl_comparison X Y).symm)).trans (Category.assoc _ _ _).symm)
  · obtain ⟨y, rfl⟩ := exists_inr a ha
    exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
      (hr.trans (fatJoinInr_comparison X Y).symm)).trans (Category.assoc _ _ _).symm)

end Fibres

end

end HigherToposTheory
