module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter4.PointedMappingFibration
import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# Truncation detected by relative homotopy groups

[HTT Proposition 6.5.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
uses the recursive computation of the relative homotopy groups in Remark 6.5.1.3.
All degree-zero computations in the proposition occur on 0-truncated arrows.
On such an arrow `g : A ⟶ B`, the identity exhibits its slice 0-truncation.
The resulting `π₀(g)` is the projection `A ×_B A ⟶ A` in the slice over `A`.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- The identity on a 0-truncated arrow is its 0-truncation unit in the actual target slice. -/
theorem isZeroTruncation_identity_overcategory {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : SSet.Edge x y) (hf : IsTruncatedMorphism 0 f) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.const (overcategoryVertex f) : (Δ[1] : SSet.{u}) ⟶ _) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory _
  have hconst (i : Fin 2) :
      (SSet.const (overcategoryVertex f) : (Δ[1] : SSet.{u}) ⟶ _).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = overcategoryVertex f := by
    have h := congrArg SSet.yonedaEquiv
      (SSet.comp_const
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (overcategoryVertex f))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  rw [isLocalizationMorphism_iff]
  constructor
  · rw [hconst]
    change IsTruncatedObject 0 (overcategoryVertex f)
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 f).1 hf
  · intro z _
    rw [homotopyEnrichmentEdge_const]
    dsimp only [eqToHom_refl]
    erw [eHomWhiskerRight_id]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩

/-- The limit of the symmetric cospan and the canonical comparison from the cone at its source. -/
structure RelativeDiagonal {C : SSet.{u}} {x y : C _⦋0⦌} (f : SSet.Edge x y) where
  limit : (simplicialOvercategory (cospanDiag f)) _⦋0⦌
  isLimit : IsInfinityLimit (cospanDiag f) limit
  comparison : SSet.Edge (selfPullbackVertex f) limit

/-- The relative diagonal in the ambient quasicategory. -/
@[expose] noncomputable def RelativeDiagonal.edge {C : SSet.{u}} {x y : C _⦋0⦌}
    {f : SSet.Edge x y} (D : RelativeDiagonal f) :=
  D.comparison.map (simplicialOvercategoryProjection (cospanDiag f))

/-- A relative diagonal can be represented using any limit of the symmetric cospan. -/
noncomputable def RelativeDiagonal.ofLimit {C : SSet.{u}} {x y : C _⦋0⦌}
    {f : SSet.Edge x y} {v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌}
    (hv : IsInfinityLimit (cospanDiag f) v) : RelativeDiagonal f := by
  let h := IsFinal.exists_hom hv (selfPullbackVertex f)
  exact ⟨v, hv, ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩⟩

private abbrev sourceInCospan : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] :=
  stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂

private theorem sourceInCospan_comp {C : SSet.{u}} {x y : C _⦋0⦌} (f : SSet.Edge x y) :
    sourceInCospan ≫ cospanDiag f = SSet.const x := by
  rw [Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, f.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero]

/-- Restrict a cone on the self-cospan to its first projection. In particular this
sends a limit cone to the object `A ×_B A ⟶ A` of the source slice. -/
noncomputable def selfPullbackFirstProjection {C : SSet.{u}} {x y : C _⦋0⦌} (f : SSet.Edge x y) :
    simplicialOvercategory (cospanDiag f) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict sourceInCospan (sourceInCospan_comp f)

/-- For a 0-truncated arrow the original `π₀` is represented by this vertex of the source slice.
The projection is taken from the chosen self-pullback cone. -/
noncomputable def RelativeDiagonal.piZero {C : SSet.{u}} {x y : C _⦋0⦌}
    {f : SSet.Edge x y} (D : RelativeDiagonal f) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (selfPullbackFirstProjection f).app (op ⦋0⦌) D.limit

set_option backward.isDefEq.respectTransparency false in
private theorem selfPullbackCone_firstProjection {C : SSet.{u}} {x y : C _⦋0⦌}
    (f : SSet.Edge x y) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ sourceInCospan) ≫ selfPullbackCone f = SSet.const x := by
  have hface :
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1])) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).hom = stdSimplex.δ (2 : Fin 3) := by
    rw [CosimplicialObject.δ, ← stdSimplex.map_id]
    rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
    congr 1
    ext i : 3
    fin_cases i <;> rfl
  apply (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv).1
  rw [SSet.comp_const]
  calc
    _ = stdSimplex.δ (2 : Fin 3) ≫ (cospanConeTriangle SSet.horn₂₂.ι₀₂) ≫
          selfPullbackCone f := by
      rw [← hface]
      have hmap :
          (simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙ Under.forget Δ[0]).map
            SSet.horn₂₂.ι₀₂ =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := rfl
      have htri : cospanConeTriangle SSet.horn₂₂.ι₀₂ =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) :=
        congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫ ·) hmap
      erw [htri]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      erw [← Functor.map_comp_assoc, prod_comp, Category.id_comp]
    _ = _ := by
      rw [selfPullbackCone, isPushout_cospanCone.inl_desc, ← Category.assoc]
      have hz : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.ext
        intro j
        fin_cases j <;> rfl
      rw [hz]
      have he : SSet.const (stdSimplex.obj₀Equiv.symm 0) =
          (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ stdSimplex.δ (1 : Fin 2) := by
        have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, CosimplicialObject.δ, SSet.yonedaEquiv_map]
          apply SSet.stdSimplex.obj₀Equiv.injective
          rfl
        rw [hδ, SSet.comp_const]
      rw [he, Category.assoc, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem isFinal_selfPullbackFirstProjection_self {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : SSet.Edge x y) :
    IsFinal _ ((selfPullbackFirstProjection f).app (op ⦋0⦌) (selfPullbackVertex f)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let e := simplicialOvercategoryIsoShared p
  have hid :
      (selfPullbackFirstProjection f).app (op ⦋0⦌) (selfPullbackVertex f) =
        e.inv.app (op ⦋0⦌) (pointOvercategoryIdentity x) := by
    apply (simplicialOvercategoryVertexEquiv p).injective
    apply Subtype.ext
    have h := simplicialOvercategoryHomEquiv_restrict sourceInCospan (sourceInCospan_comp f)
      (SSet.yonedaEquiv.symm (selfPullbackVertex f))
    rw [SSet.yonedaEquiv_symm_comp, ← simplicialOvercategoryVertexEquiv_apply_val,
      ← simplicialOvercategoryVertexEquiv_apply_val] at h
    change _ = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ sourceInCospan) ≫
      ((simplicialOvercategoryVertexEquiv _) ((simplicialOvercategoryVertexEquiv _).symm _)).val at h
    rw [Equiv.apply_symm_apply, selfPullbackCone_firstProjection] at h
    have hpoint :
        SSet.yonedaEquiv.symm (e.inv.app (op ⦋0⦌) (pointOvercategoryIdentity x)) =
          actualPointOvercategoryIdentity x := by
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
      apply (cancel_mono e.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (actualPointOvercategoryIdentity_shared x).symm
    rw [simplicialOvercategoryVertexEquiv_apply_val p (e.inv.app _ _), hpoint]
    exact h.trans (actualPointOvercategoryIdentity_evaluation x).symm
  rw [hid]
  exact (isFinal_pointOvercategoryIdentity x).map_iso e.symm

/-- Finality of the actual slice projection is equivalent to equivalence of the
canonical diagonal. For a 0-truncated map this is the original vanishing test for `π₀`. -/
theorem RelativeDiagonal.piZero_final_iff {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {f : SSet.Edge x y} (D : RelativeDiagonal f) :
    IsFinal _ D.piZero ↔ IsTruncatedMorphism (-1) f := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory _
  let e := D.comparison.map (selfPullbackFirstProjection f)
  have hsrc := isFinal_selfPullbackFirstProjection_self f
  rw [isTruncatedMorphism_iff_diagonal (le_refl (-1)) f D.isLimit D.comparison]
  rw [← simplicialOvercategoryRestrict_projection sourceInCospan (sourceInCospan_comp f)]
  change IsFinal _ D.piZero ↔ IsTruncatedMorphism (-2) (e.map (simplicialOvercategoryProjection p))
  rw [← (isRightFibration_simplicialOvercategoryProjection p).isTruncatedMorphism_map_iff (-2) e]
  constructor
  · intro h
    exact (isTruncatedObject_source_iff_isTruncatedMorphism (f := e)
      ((isTruncatedObject_neg_two_iff_isFinal _).2 h)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hsrc)
  · intro h
    let : IsIso (SSet.HomotopyCategory.homMk e) :=
      (isTruncatedMorphism_neg_two_iff_isIso _).1 h
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso (asIso (SSet.HomotopyCategory.homMk e)) (-2)).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hsrc))

/-- The sequence of chosen relative diagonals for computing the degree `k` homotopy group.
At degree zero the choice gives the self-pullback whose first projection represents the group. -/
@[expose] def RelativeHomotopyGroup {C : SSet.{u}} (k : ℕ) {x y : C _⦋0⦌}
    (f : SSet.Edge x y) : Type u :=
  Nat.rec (motive := fun _ ↦ ∀ {a b : C _⦋0⦌}, SSet.Edge a b → Type u)
    (fun {_ _} g ↦ RelativeDiagonal g)
    (fun _ next {_ _} g ↦ Σ D : RelativeDiagonal g, next D.edge) k f

/-- The finality test on the degree-zero term in the recursive homotopy-group computation.
In the degrees used in Proposition 6.5.1.7 this term is obtained from a 0-truncated arrow. -/
@[expose] def RelativeHomotopyGroup.IsTrivial {C : SSet.{u}} [C.Quasicategory]
    {k : ℕ} {x y : C _⦋0⦌} {f : SSet.Edge x y} (P : RelativeHomotopyGroup k f)
    (_ : IsTruncatedMorphism (k : ℤ) f) : Prop :=
  Nat.rec (motive := fun k ↦ ∀ {a b : C _⦋0⦌} {g : SSet.Edge a b},
      RelativeHomotopyGroup k g → Prop)
    (fun {_ _ _} D ↦ IsFinal _ D.piZero)
    (fun _ next {_ _ _} D ↦ next D.2) k P

/-- Iterating the degree-zero computation along the supplied relative diagonals. -/
theorem RelativeHomotopyGroup.isTrivial_iff {C : SSet.{u}} [C.Quasicategory]
    {k : ℕ} {x y : C _⦋0⦌} {f : SSet.Edge x y} (P : RelativeHomotopyGroup k f)
    (hf : IsTruncatedMorphism (k : ℤ) f) :
    P.IsTrivial hf ↔ IsTruncatedMorphism ((k : ℤ) - 1) f := by
  induction k generalizing x y with
  | zero => exact (show RelativeDiagonal f from P).piZero_final_iff
  | succ k ih =>
    change Σ D : RelativeDiagonal f, RelativeHomotopyGroup k D.edge at P
    have hδ : IsTruncatedMorphism (k : ℤ) P.1.edge := by
      have h := (isTruncatedMorphism_iff_diagonal (by omega) f P.1.isLimit P.1.comparison).1 hf
      simpa [RelativeDiagonal.edge] using h
    change P.2.IsTrivial hδ ↔ IsTruncatedMorphism (((k + 1 : ℕ) : ℤ) - 1) f
    rw [ih P.2 hδ, show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega]
    exact (isTruncatedMorphism_iff_diagonal (by omega) f P.1.isLimit P.1.comparison).symm

/-- **HTT Proposition 6.5.1.7.** For an `n`-truncated arrow every relative homotopy group
above degree `n` vanishes. At a nonnegative top degree, vanishing implies
`(n-1)`-truncation. Both assertions use the original self-pullbacks and their projections. -/
theorem relativeHomotopyGroups_of_isTruncatedMorphism {C : SSet.{u}} [C.Quasicategory]
    {n : ℤ} {x y : C _⦋0⦌} {f : SSet.Edge x y} (hf : IsTruncatedMorphism n f) :
    (∀ (k : ℕ) (hk : n < (k : ℤ)) (P : RelativeHomotopyGroup k f),
      P.IsTrivial (hf.mono (le_of_lt hk))) ∧
    (∀ (k : ℕ) (hk : (k : ℤ) = n) (P : RelativeHomotopyGroup k f),
      P.IsTrivial (hk.symm ▸ hf) → IsTruncatedMorphism (n - 1) f) := by
  constructor
  · intro k hk P
    exact (P.isTrivial_iff (hf.mono (le_of_lt hk))).2 (hf.mono (by omega))
  · intro k hk P h
    rw [← hk]
    exact (P.isTrivial_iff (hk.symm ▸ hf)).1 h

/-- Pullbacks in the ambient quasicategory supply all choices in the recursive group computation. -/
theorem nonempty_relativeHomotopyGroup_of_cospanLimits {C : SSet.{u}}
    (h : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ v, IsInfinityLimit p v)
    (k : ℕ) {x y : C _⦋0⦌} (f : SSet.Edge x y) : Nonempty (RelativeHomotopyGroup k f) := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨v, hv⟩ := h (cospanDiag f)
    exact ⟨show RelativeDiagonal f from .ofLimit hv⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := h (cospanDiag f)
    let D := RelativeDiagonal.ofLimit hv
    exact (ih D.edge).map (fun T ↦ ⟨D, T⟩)

end HigherToposTheory
