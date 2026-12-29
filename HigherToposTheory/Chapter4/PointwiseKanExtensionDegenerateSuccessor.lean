module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink
public import HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import all HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import all HigherToposTheory.Chapter1.SimplicialJoin
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The degenerate successor of the pointwise Kan-extension filtration

HTT 4.3.2.7 (April 2017, printed pp. 276–277, PDF pp. 294–295) identifies
the degenerate successor as a pushout of the joined boundary enlarged by
the degenerate link. The same comparison gives the categorical equivalence
used in case (c) of HTT 4.3.2.13 (printed pp. 282–283, PDF pp. 300–301).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod
open AugmentedSimplexCategory
  (inl' inr' inl'_eval inr'_eval tensorHomOf tensorObj_hom_ext
    inl_comp_tensorHom inr_comp_tensorHom)
open LeanFormalizations.Quasicategories (sameColor_induction splice splice_right block_cases)

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B : SSet.{u}}

private theorem inl_val (p q : ℕ) (j : Fin (p + 1)) :
    ((inl' ⦋p⦌ ⦋q⦌).toOrderHom j).val = j.val :=
  congrArg Fin.val (inl'_eval _ _ j)

private theorem inr_val (p q : ℕ) (j : Fin (q + 1)) :
    ((inr' ⦋p⦌ ⦋q⦌).toOrderHom j).val = p + 1 + j.val :=
  congrArg Fin.val (inr'_eval _ _ j)

private theorem inl_tensor_right {p q d : ℕ} (k : ⦋q⦌ ⟶ ⦋d⦌) :
    inl' ⦋p⦌ ⦋q⦌ ≫ tensorHomOf (𝟙 ⦋p⦌) k = inl' ⦋p⦌ ⦋d⦌ := by
  rw [← Category.id_comp (inl' ⦋p⦌ ⦋d⦌)]
  exact inl_comp_tensorHom (x₁ := .of ⦋p⦌) (y₁ := .of ⦋p⦌)
    (x₂ := .of ⦋q⦌) (y₂ := .of ⦋d⦌) (𝟙 _) k

private theorem inr_tensor_right {p q d : ℕ} (k : ⦋q⦌ ⟶ ⦋d⦌) :
    inr' ⦋p⦌ ⦋q⦌ ≫ tensorHomOf (𝟙 ⦋p⦌) k = k ≫ inr' ⦋p⦌ ⦋d⦌ :=
  inr_comp_tensorHom (x₁ := .of ⦋p⦌) (y₁ := .of ⦋p⦌)
    (x₂ := .of ⦋q⦌) (y₂ := .of ⦋d⦌) (𝟙 _) k

private theorem suffixDim_block (p q : ℕ) :
    p + q + 1 - ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0).val = q := by
  rw [inr_val, Fin.val_zero]
  omega

private theorem suffixInclusion_block (p q : ℕ) :
    suffixInclusion ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0) =
      eqToHom (congrArg SimplexCategory.mk (suffixDim_block p q)) ≫ inr' ⦋p⦌ ⦋q⦌ := by
  ext j : 3
  apply Fin.ext
  rw [suffixInclusion_apply_val]
  change ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0).val + j.val =
    ((inr' ⦋p⦌ ⦋q⦌).toOrderHom ((eqToHom (congrArg SimplexCategory.mk (suffixDim_block p q))).toOrderHom j)).val
  simp only [inr_val, SimplexCategory.eqToHom_toOrderHom, Fin.val_zero, Nat.add_zero]
  rfl

/-- Keep the original left block and replace the right block by the entire
final interval beginning at the image of the first right vertex. -/
private theorem factors_through_image_suffix {p q n : ℕ} (f : ⦋p + q + 1⦌ ⟶ ⦋n⦌)
    (b : Fin (n + 1)) (hb : b = f.toOrderHom ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0)) :
    ∃ (k : ⦋q⦌ ⟶ ⦋n - b.val⦌) (j : ⦋p + (n - b.val) + 1⦌ ⟶ ⦋n⦌),
      tensorHomOf (𝟙 ⦋p⦌) k ≫ j = f ∧
        inr' ⦋p⦌ ⦋n - b.val⦌ ≫ j = suffixInclusion b := by
  let d := n - b.val
  let a := (inr' ⦋p⦌ ⦋q⦌).toOrderHom 0
  let jr (i : Fin (p + d + 1 + 1)) : Fin (n + 1) :=
    if hi : i.val < p + 1 then
      f.toOrderHom ⟨i.val, by change i.val < p + q + 1 + 1; omega⟩
    else
      (suffixInclusion b).toOrderHom ⟨i.val - (p + 1), by
        change i.val - (p + 1) < n - b.val + 1
        have := i.isLt
        dsimp only [d] at this
        omega⟩
  have hjl (i : Fin (p + 1)) :
      jr ((inl' ⦋p⦌ ⦋d⦌).toOrderHom i) = f.toOrderHom ((inl' ⦋p⦌ ⦋q⦌).toOrderHom i) := by
    unfold jr
    have hi : ((inl' ⦋p⦌ ⦋d⦌).toOrderHom i).val < p + 1 := (inl_val p d i).symm ▸ i.isLt
    rw [dite_eq_left hi]
    congr 1
    exact Fin.ext ((inl_val p d i).trans (inl_val p q i).symm)
  have hjr (i : Fin (d + 1)) :
      jr ((inr' ⦋p⦌ ⦋d⦌).toOrderHom i) = (suffixInclusion b).toOrderHom i := by
    unfold jr
    have hi : ¬ ((inr' ⦋p⦌ ⦋d⦌).toOrderHom i).val < p + 1 := by
      rw [inr_val]
      omega
    rw [dite_eq_right hi]
    congr 1
    apply Fin.ext
    change ((inr' ⦋p⦌ ⦋d⦌).toOrderHom i).val - (p + 1) = i.val
    rw [inr_val]
    omega
  have hj : Monotone jr := by
    intro i l hil
    unfold jr
    split <;> split
    · exact f.toOrderHom.monotone hil
    · have hia : (⟨i.val, by omega⟩ : Fin (p + q + 1 + 1)) ≤ a := by
        change i.val ≤ ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0).val
        rw [inr_val]
        omega
      have hle := f.toOrderHom.monotone hia
      rw [← hb] at hle
      exact hle.trans (Nat.le_add_right _ _)
    · exact False.elim (by have := Fin.le_def.mp hil; omega)
    · exact (suffixInclusion b).toOrderHom.monotone
        (Nat.sub_le_sub_right (Fin.le_def.mp hil) _)
  let j : ⦋p + d + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨jr, hj⟩
  let e : ⦋q⦌ ⟶ ⦋p + q + 1 - a.val⦌ :=
    eqToHom (congrArg SimplexCategory.mk (suffixDim_block p q).symm)
  let k := e ≫ suffixOperator f b a
  have he : e ≫ suffixInclusion a = inr' ⦋p⦌ ⦋q⦌ := by
    dsimp only [a, e]
    rw [suffixInclusion_block, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hkr : k ≫ suffixInclusion b = inr' ⦋p⦌ ⦋q⦌ ≫ f := by
    dsimp only [k]
    rw [Category.assoc, ← suffixInclusion_comp f b a hb.le, ← Category.assoc, he]
  have hjr' : inr' ⦋p⦌ ⦋d⦌ ≫ j = suffixInclusion b := by
    ext i : 3
    exact hjr i
  refine ⟨k, j, ?_, hjr'⟩
  refine tensorObj_hom_ext (x := .of ⦋p⦌) (y := .of ⦋q⦌) (z := .of ⦋n⦌) _ _ ?_ ?_
  · change inl' ⦋p⦌ ⦋q⦌ ≫ (tensorHomOf (𝟙 ⦋p⦌) k ≫ j) = inl' ⦋p⦌ ⦋q⦌ ≫ f
    rw [← Category.assoc, inl_tensor_right]
    ext i : 3
    exact hjl i
  · change inr' ⦋p⦌ ⦋q⦌ ≫ (tensorHomOf (𝟙 ⦋p⦌) k ≫ j) = inr' ⦋p⦌ ⦋q⦌ ≫ f
    rw [← Category.assoc, inr_tensor_right, Category.assoc, hjr', hkr]

private abbrev rightRestriction {X : SSet.{u}} {a b : ℕ} (k : ⦋a⦌ ⟶ ⦋b⦌) :
    simplicialJoin X Δ[a] ⟶ simplicialJoin X Δ[b] :=
  simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map k)

private theorem rightRestriction_comp (X : SSet.{u}) {a b c : ℕ}
    (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) :
    rightRestriction (X := X) f ≫ rightRestriction g = rightRestriction (f ≫ g) := by
  change simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map f) ≫
    simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map g) = _
  rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, ← SSet.stdSimplex.map_comp]

private theorem rightRestriction_id (X : SSet.{u}) (n : ℕ) :
    rightRestriction (X := X) (𝟙 ⦋n⦌) = 𝟙 _ := by
  change simplicialJoinBifunctor.map (𝟙 X ×ₘ SSet.stdSimplex.map (𝟙 ⦋n⦌)) = _
  rw [CategoryTheory.Functor.map_id SSet.stdSimplex, ← prod_id, CategoryTheory.Functor.map_id]

private theorem rightRestriction_inl {X : SSet.{u}} {a b : ℕ} (k : ⦋a⦌ ⟶ ⦋b⦌) :
    simplicialJoinInl X Δ[a] ≫ rightRestriction k = simplicialJoinInl X Δ[b] := by
  rw [simplicialJoinInl_naturality, Category.id_comp]

private theorem rightRestriction_inr {X : SSet.{u}} {a b : ℕ} (k : ⦋a⦌ ⟶ ⦋b⦌) :
    simplicialJoinInr X Δ[a] ≫ rightRestriction k =
      SSet.stdSimplex.map k ≫ simplicialJoinInr X Δ[b] :=
  simplicialJoinInr_naturality _ _

private abbrev probeEvaluation {A X : SSet.{u}} (i : A ⟶ B) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ B) (z : X ⟶ relativeLink i σ) :
    simplicialJoin X Δ[n] ⟶ B :=
  simplicialJoinBifunctor.map (z ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫ linkEvaluation i σ

private theorem probeEvaluation_inr {A X : SSet.{u}} (i : A ⟶ B) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ B) (z : X ⟶ relativeLink i σ) :
    simplicialJoinInr X Δ[n] ≫ probeEvaluation i σ z = σ := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]

private abbrev joinedProbe {X Y : SSet.{u}} {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ X) (w : (Δ[q] : SSet.{u}) ⟶ Y) :
    (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin X Y :=
  (simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (z ×ₘ w)

private theorem mixedCellMap_classification (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ}
    (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s) (k : ⦋q⦌ ⟶ ⦋s.1⦌) :
    (simplicialJoinStdIso p q).hom ≫ mixedCellMap P s z k =
      rightRestriction k ≫ probeEvaluation (fullSubcategory B P).ι
        (SSet.yonedaEquiv.symm s.2.val) z := by
  change (simplicialJoinStdIso p q).hom ≫
      (joinedProbe z (SSet.stdSimplex.map k) ≫ outsideCellEvaluation P s) = _
  rw [← Category.assoc]
  change ((simplicialJoinStdIso p q).hom ≫
      (simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (z ×ₘ SSet.stdSimplex.map k)) ≫ _ =
    (simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.stdSimplex.map k) ≫
      simplicialJoinBifunctor.map (z ×ₘ 𝟙 _)) ≫ _
  rw [Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    Category.comp_id]

private theorem classifyingProbe_nondegenerate {A : SSet.{u}} (i : A ⟶ B)
    {p n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ B)
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink i σ)
    (hz : SSet.yonedaEquiv z ∉ (degenerateLink i σ).obj (op ⦋p⦌))
    {l : (Δ[p] : SSet.{u}) ⟶ B}
    (hl : simplicialJoinInl (Δ[p] : SSet.{u}) Δ[n] ≫ probeEvaluation i σ z = l) :
    SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv l _).symm
      ⟨probeEvaluation i σ z, hl⟩) ∈ (simplicialUndercategory l).nonDegenerate n := by
  let g := probeEvaluation i σ z
  let α := (simplicialUndercategoryHomEquiv l _).symm ⟨g, hl⟩
  by_contra h
  have hdeg : SSet.yonedaEquiv α ∈ (simplicialUndercategory l).degenerate n :=
    (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 h
  obtain ⟨a⟩ := DegeneracyFactorization.nonempty_iff.2 hdeg
  let ga := (simplicialUndercategoryHomEquiv l _ a.simplex).val
  have hg : rightRestriction a.quotient ≫ ga = g := by
    change _ ≫ (simplicialUndercategoryHomEquiv l _ a.simplex).val = g
    rw [← simplicialUndercategoryHomEquiv_naturality, a.factor]
    simp only [α, Equiv.apply_symm_apply]
  let b : DegeneracyFactorization σ := ⟨a.dim, a.proper, a.quotient, a.epi_quotient,
    simplicialJoinInr (Δ[p] : SSet.{u}) Δ[a.dim] ≫ ga, by
      have hr := congrArg (simplicialJoinInr (Δ[p] : SSet.{u}) Δ[n] ≫ ·) hg
      rw [← Category.assoc, rightRestriction_inr, Category.assoc] at hr
      exact hr.trans (probeEvaluation_inr i σ z)⟩
  apply hz
  exact (mem_degenerateLink_iff_join_factor i (SSet.yonedaEquiv z)).2
    ⟨b, ga, by rwa [Equiv.symm_apply_apply]⟩

/-- With its left leg fixed, a genuinely new join probe has a minimal right
simplex in the undercategory of that left leg. -/
private theorem rightFactor_dim_and_eq {A : SSet.{u}} (i : A ⟶ B)
    {p q n d : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ B)
    (z : (Δ[p] : SSet.{u}) ⟶ relativeLink i σ)
    (hz : SSet.yonedaEquiv z ∉ (degenerateLink i σ).obj (op ⦋p⦌))
    (k : ⦋q⦌ ⟶ ⦋n⦌) [Epi k] (f : ⦋q⦌ ⟶ ⦋d⦌)
    (g : simplicialJoin (Δ[p] : SSet.{u}) Δ[d] ⟶ B)
    (h : rightRestriction k ≫ probeEvaluation i σ z = rightRestriction f ≫ g) :
    n ≤ d ∧ ∀ e : d = n, SSet.stdSimplex.map (eqToHom (congrArg SimplexCategory.mk e)) ≫ σ =
      simplicialJoinInr (Δ[p] : SSet.{u}) Δ[d] ≫ g := by
  let g₀ := probeEvaluation i σ z
  let l := simplicialJoinInl (Δ[p] : SSet.{u}) Δ[n] ≫ g₀
  have hl : simplicialJoinInl (Δ[p] : SSet.{u}) Δ[d] ≫ g = l := by
    have e := congrArg (simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ ·) h.symm
    simpa only [← Category.assoc, rightRestriction_inl, l, g₀] using e
  let α := (simplicialUndercategoryHomEquiv l _).symm ⟨g₀, rfl⟩
  let β := (simplicialUndercategoryHomEquiv l _).symm ⟨g, hl⟩
  let := isSplitEpi_of_epi k
  let e := CategoryTheory.section_ k
  let m := e ≫ f
  have hm : rightRestriction m ≫ g = g₀ := by
    rw [← rightRestriction_comp, Category.assoc, ← h, ← Category.assoc,
      rightRestriction_comp, IsSplitEpi.id k, rightRestriction_id, Category.id_comp]
  have hα : SSet.stdSimplex.map m ≫ β = α := by
    apply (simplicialUndercategoryHomEquiv l _).injective
    apply Subtype.ext
    simpa only [simplicialUndercategoryHomEquiv_naturality, α, β, Equiv.apply_symm_apply] using hm
  have hnd := classifyingProbe_nondegenerate i σ z hz (l := l) rfl
  have hmap : (simplicialUndercategory l).map m.op (SSet.yonedaEquiv β) = SSet.yonedaEquiv α := by
    rw [SSet.yonedaEquiv_naturality, hα]
  have : Mono m := (simplicialUndercategory l).mono_of_nonDegenerate ⟨_, hnd⟩ m _ hmap
  refine ⟨SimplexCategory.len_le_of_mono m, ?_⟩
  intro ed
  have he : m = eqToHom (congrArg SimplexCategory.mk ed.symm) := by
    have aux {j k : ℕ} (t : ⦋j⦌ ⟶ ⦋k⦌) [Mono t] (h : j = k) :
        t = eqToHom (congrArg SimplexCategory.mk h) := by
      subst k
      rw [SimplexCategory.eq_id_of_mono t, eqToHom_refl]
    exact aux m ed.symm
  have hr := congrArg (simplicialJoinInr (Δ[p] : SSet.{u}) Δ[n] ≫ ·) hm
  rw [← Category.assoc, rightRestriction_inr, Category.assoc, probeEvaluation_inr] at hr
  rw [← hr, ← Category.assoc, ← Functor.map_comp, he, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp]

private theorem mono_suffixInclusion {n : ℕ} (b : Fin (n + 1)) :
    Mono (suffixInclusion b) := by
  apply SimplexCategory.mono_iff_injective.2
  intro a a' h
  apply Fin.ext
  have he := congrArg Fin.val h
  simpa only [suffixInclusion_apply_val, Nat.add_right_inj] using he

/-- A presentation in an earlier cell gives a right factor that still has
an injective restriction to the earlier cell's indexed simplex. -/
private structure EarlierRightFactor (P : ObjectProperty B.HomotopyCategory)
    (t : OutsideSimplex P) {p q : ℕ} (x : (Δ[p + q + 1] : SSet.{u}) ⟶ B) where
  dim : ℕ
  operator : ⦋q⦌ ⟶ ⦋dim⦌
  joinMap : simplicialJoin (Δ[p] : SSet.{u}) Δ[dim] ⟶ B
  suffixMap : ⦋dim⦌ ⟶ ⦋t.1⦌
  mono_suffixMap : Mono suffixMap
  factors : rightRestriction operator ≫ joinMap = (simplicialJoinStdIso p q).hom ≫ x
  right_eq : simplicialJoinInr (Δ[p] : SSet.{u}) Δ[dim] ≫ joinMap =
    SSet.stdSimplex.map suffixMap ≫ SSet.yonedaEquiv.symm t.2.val

private theorem earlierRightFactor_of_restriction (P : ObjectProperty B.HomotopyCategory)
    (t : OutsideSimplex P) {p q m : ℕ} {x : (Δ[p + q + 1] : SSet.{u}) ⟶ B}
    (f : ⦋p + q + 1⦌ ⟶ ⦋m⦌) (y : (Δ[m] : SSet.{u}) ⟶ B)
    (hx : SSet.stdSimplex.map f ≫ y = x) (b : Fin (m + 1))
    (hb : b ≤ f.toOrderHom ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0))
    (v : ⦋m - b.val⦌ ⟶ ⦋t.1⦌) [Mono v]
    (hv : SSet.stdSimplex.map (suffixInclusion b) ≫ y =
      SSet.stdSimplex.map v ≫ SSet.yonedaEquiv.symm t.2.val) :
    Nonempty (EarlierRightFactor P t x) := by
  let c := f.toOrderHom ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0)
  let d := m - c.val
  obtain ⟨k, j, hj, hjr⟩ := factors_through_image_suffix f c rfl
  let g : simplicialJoin (Δ[p] : SSet.{u}) Δ[d] ⟶ B :=
    (simplicialJoinStdIso p d).hom ≫ SSet.stdSimplex.map j ≫ y
  let e := suffixOperator (𝟙 ⦋m⦌) b c
  have he : e ≫ suffixInclusion b = suffixInclusion c := by
    have h := suffixInclusion_comp (𝟙 ⦋m⦌) b c
      (show b ≤ (𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom c from hb)
    simpa only [Category.comp_id] using h.symm
  have : Mono (suffixInclusion c) := mono_suffixInclusion c
  have : Mono e := mono_of_mono_fac he
  refine ⟨⟨d, k, g, e ≫ v, inferInstance, ?_, ?_⟩⟩
  · have hn : rightRestriction (X := (Δ[p] : SSet.{u})) k ≫
        (simplicialJoinStdIso p d).hom =
        (simplicialJoinStdIso p q).hom ≫ SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋p⦌) k) := by
      simpa only [CategoryTheory.Functor.map_id SSet.stdSimplex] using simplicialJoinStdIso_naturality (𝟙 ⦋p⦌) k
    dsimp only [g]
    rw [← Category.assoc (rightRestriction k), hn]
    have e : SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋p⦌) k) ≫ SSet.stdSimplex.map j ≫ y = x := by
      rw [← Category.assoc, ← SSet.stdSimplex.map_comp, hj, hx]
    rw [Category.assoc, e]
  · dsimp only [g]
    rw [← Category.assoc, simplicialJoinStdIso_inr, ← Category.assoc, ← SSet.stdSimplex.map_comp,
      hjr, ← he, SSet.stdSimplex.map_comp, Category.assoc, hv, ← Category.assoc,
      ← SSet.stdSimplex.map_comp]

private theorem earlierRightFactor_of_cellRange (P : ObjectProperty B.HomotopyCategory)
    (t : OutsideSimplex P) {p q : ℕ} (x : (Δ[p + q + 1] : SSet.{u}) ⟶ B)
    (ha : IsFirstOutside P (SSet.yonedaEquiv x) ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0))
    (hx : SSet.yonedaEquiv x ∈ (SSet.Subcomplex.range (outsideCellEvaluation P t)).obj
      (op ⦋p + q + 1⦌)) : Nonempty (EarlierRightFactor P t x) := by
  obtain ⟨w, hw⟩ := hx
  let w' := SSet.yonedaEquiv.symm w
  have h : w' ≫ outsideCellEvaluation P t = x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  let claim := fun n (v _ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin (cellLink P t) Δ[t.1]) ↦
    ∀ (x : (Δ[n] : SSet.{u}) ⟶ B) (h : v ≫ outsideCellEvaluation P t = x)
      (p q : ℕ) (hn : n = p + q + 1),
      let x' : (Δ[p + q + 1] : SSet.{u}) ⟶ B :=
        SSet.stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hn.symm)) ≫ x
      IsFirstOutside P (SSet.yonedaEquiv x') ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0) →
        Nonempty (EarlierRightFactor P t x')
  have hc := sameColor_induction claim ?_ ?_ ?_ w' w' rfl x h p q rfl
  · simpa only [eqToHom_refl, CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp] using hc ha
  · intro n z _ x h p q hn
    subst n
    dsimp only
    rw [eqToHom_refl, CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp]
    intro hcut
    change (z ≫ simplicialJoinInl (cellLink P t) Δ[t.1]) ≫ outsideCellEvaluation P t = x at h
    rw [Category.assoc, linkEvaluation_inl] at h
    have hpre : SSet.yonedaEquiv x ∈ (fullSubcategory B P).obj (op ⦋p + q + 1⦌) := by
      rw [← h, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (z ≫ linkProjection (fullSubcategory B P).ι
        (SSet.yonedaEquiv.symm t.2.val))).property
    exact (hcut.1 ((mem_fullSubcategory_iff_forall_vertexAt P _).1 hpre _)).elim
  · intro n y _ x h p q hn
    subst n
    dsimp only
    rw [eqToHom_refl, CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp]
    intro _
    let k := SSet.stdSimplex.preimage y
    let b : Fin (t.1 + 1) := 0
    let v : ⦋t.1 - b.val⦌ ⟶ ⦋t.1⦌ := suffixInclusion b
    have : Mono v := mono_suffixInclusion b
    refine earlierRightFactor_of_restriction P t k (SSet.yonedaEquiv.symm t.2.val) ?_
      b (Fin.zero_le _) v rfl
    rw [SSet.stdSimplex.map_preimage]
    change (y ≫ simplicialJoinInr (cellLink P t) Δ[t.1]) ≫ outsideCellEvaluation P t = x at h
    simpa only [Category.assoc, linkEvaluation_inr] using h
  · intro p' q' z _ y _ x h p q hn
    let k := SSet.stdSimplex.preimage y
    let g := mixedCellMap P t z (𝟙 ⦋t.1⦌)
    let f := eqToHom (congrArg SimplexCategory.mk hn.symm) ≫ tensorHomOf (𝟙 ⦋p'⦌) k
    let b := (inr' ⦋p'⦌ ⦋t.1⦌).toOrderHom 0
    let v := eqToHom (congrArg SimplexCategory.mk (suffixDim_block p' t.1))
    have : Epi (𝟙 ⦋t.1⦌) := inferInstance
    have hg := isFirstOutside_mixedCellMap P t z (𝟙 ⦋t.1⦌)
      (SimplexCategory.epi_iff_surjective.1 inferInstance)
    have hfg : SSet.stdSimplex.map f ≫ g =
        SSet.stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hn.symm)) ≫ x := by
      have hsplice := splice_comp_right z k (𝟙 (Δ[t.1] : SSet.{u}))
      change splice z (SSet.stdSimplex.map k ≫ 𝟙 _) =
        SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋p'⦌) k) ≫ splice z (𝟙 _) at hsplice
      change joinedProbe z (SSet.stdSimplex.map k ≫ 𝟙 _) =
        SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋p'⦌) k) ≫ joinedProbe z (𝟙 _) at hsplice
      have hmk : SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋p'⦌) k) ≫ g = splice z y ≫
          outsideCellEvaluation P t := by
        change _ ≫ (joinedProbe z (SSet.stdSimplex.map (𝟙 ⦋t.1⦌)) ≫ _) =
          joinedProbe z y ≫ _
        rw [CategoryTheory.Functor.map_id SSet.stdSimplex, ← Category.assoc, ← hsplice,
          Category.comp_id, SSet.stdSimplex.map_preimage]
      dsimp only [f]
      rw [SSet.stdSimplex.map_comp, Category.assoc, hmk]
      exact congrArg (SSet.stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hn.symm)) ≫ ·) h
    dsimp only
    intro hcut
    have hcut' : IsFirstOutside P (B.map f.op (SSet.yonedaEquiv g))
        ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0) := by
      rwa [SSet.yonedaEquiv_naturality, hfg]
    have hv : SSet.stdSimplex.map (suffixInclusion b) ≫ g =
        SSet.stdSimplex.map v ≫ SSet.yonedaEquiv.symm t.2.val := by
      dsimp only [b, g, v]
      rw [suffixInclusion_block, SSet.stdSimplex.map_comp, Category.assoc, mixedCellMap_suffix,
        op_id, CategoryTheory.Functor.map_id_apply]
    exact earlierRightFactor_of_restriction P t f g hfg b (hg.le_image f hcut') v hv

private theorem earlierRightFactor_of_stage (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {p q : ℕ} (x : (Δ[p + q + 1] : SSet.{u}) ⟶ B)
    (ha : IsFirstOutside P (SSet.yonedaEquiv x) ((inr' ⦋p⦌ ⦋q⦌).toOrderHom 0))
    (hx : SSet.yonedaEquiv x ∈ (suffixStage P U).obj (op ⦋p + q + 1⦌)) :
    ∃ t : U, Nonempty (EarlierRightFactor P t.val x) := by
  change SSet.yonedaEquiv x ∈ (fullSubcategory B P).obj _ ∪
    (⨆ t : U, SSet.Subcomplex.range (outsideCellEvaluation P t.val)).obj _ at hx
  rcases hx with hx | hx
  · exact (ha.1 ((mem_fullSubcategory_iff_forall_vertexAt P _).1 hx _)).elim
  · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, earlierRightFactor_of_cellRange P t.val x ha ht⟩

private theorem mixedCellMap_injective_outside_degenerateLink (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ} {z z' : (Δ[p] : SSet.{u}) ⟶ cellLink P s}
    (hz : SSet.yonedaEquiv z ∉ (degenerateLink (fullSubcategory B P).ι
      (SSet.yonedaEquiv.symm s.2.val)).obj (op ⦋p⦌))
    (hz' : SSet.yonedaEquiv z' ∉ (degenerateLink (fullSubcategory B P).ι
      (SSet.yonedaEquiv.symm s.2.val)).obj (op ⦋p⦌))
    {k k' : ⦋q⦌ ⟶ ⦋s.1⦌} [Epi k] [Epi k']
    (h : mixedCellMap P s z k = mixedCellMap P s z' k') : z = z' ∧ k = k' := by
  let i := (fullSubcategory B P).ι
  let σ : (Δ[s.1] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm s.2.val
  let g := probeEvaluation i σ z
  let g' := probeEvaluation i σ z'
  have h' : rightRestriction k ≫ g = rightRestriction k' ≫ g' := by
    dsimp only [g, g', i, σ]
    rw [← mixedCellMap_classification, ← mixedCellMap_classification, h]
  let l := simplicialJoinInl (Δ[p] : SSet.{u}) Δ[s.1] ≫ g
  have hl : simplicialJoinInl (Δ[p] : SSet.{u}) Δ[s.1] ≫ g' = l := by
    have e := congrArg (simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ ·) h'.symm
    simpa only [← Category.assoc, rightRestriction_inl, l, g, g'] using e
  let α := (simplicialUndercategoryHomEquiv l _).symm ⟨g, rfl⟩
  let β := (simplicialUndercategoryHomEquiv l _).symm ⟨g', hl⟩
  have hα := classifyingProbe_nondegenerate i σ z hz (l := l) rfl
  have hβ := classifyingProbe_nondegenerate i σ z' hz' hl
  have hcomp : SSet.stdSimplex.map k ≫ α = SSet.stdSimplex.map k' ≫ β := by
    apply (simplicialUndercategoryHomEquiv l _).injective
    apply Subtype.ext
    simpa only [simplicialUndercategoryHomEquiv_naturality, α, β, Equiv.apply_symm_apply] using h'
  have hmap := congrArg SSet.yonedaEquiv hcomp
  rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at hmap
  have hk := (simplicialUndercategory l).unique_nonDegenerate_map
    ((simplicialUndercategory l).map k.op (SSet.yonedaEquiv α))
    k ⟨SSet.yonedaEquiv α, hα⟩ rfl k' ⟨SSet.yonedaEquiv β, hβ⟩ hmap
  subst k'
  refine ⟨linkProbe_injective i σ ?_, rfl⟩
  let := isSplitEpi_of_epi k
  have e := congrArg (rightRestriction (X := (Δ[p] : SSet.{u})) (CategoryTheory.section_ k) ≫ ·) h'
  simpa only [← Category.assoc, rightRestriction_comp, IsSplitEpi.id k,
    rightRestriction_id, Category.id_comp, g, g'] using e

private theorem index_eq_of_mono_right_eq (P : ObjectProperty B.HomotopyCategory)
    (s t : OutsideSimplex P) {d : ℕ} (u : ⦋d⦌ ⟶ ⦋t.1⦌) [Mono u]
    (hn : d = s.1) (ht : t.1 = s.1)
    (h : SSet.stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hn)) ≫
      SSet.yonedaEquiv.symm s.2.val = SSet.stdSimplex.map u ≫ SSet.yonedaEquiv.symm t.2.val) :
    s = t := by
  rcases s with ⟨m, s⟩
  rcases t with ⟨n, t⟩
  change d = m at hn
  change n = m at ht
  subst d
  subst n
  rw [eqToHom_refl, SimplexCategory.eq_id_of_mono u] at h
  simp only [CategoryTheory.Functor.map_id SSet.stdSimplex, Category.id_comp] at h
  exact congrArg (Sigma.mk m) (Subtype.ext (SSet.yonedaEquiv.symm.injective h))

/-- A mixed probe with a surjective right operator is new if its link
simplex has no proper degeneracy factorization of the join evaluation. -/
theorem not_mem_suffixStage_of_mixed_outside_degenerateLink
    (P : ObjectProperty B.HomotopyCategory) {U : Set (OutsideSimplex P)}
    (s : OutsideSimplex P) (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U)
    {p q : ℕ} (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s)
    (hz : SSet.yonedaEquiv z ∉ (degenerateLink (fullSubcategory B P).ι
      (SSet.yonedaEquiv.symm s.2.val)).obj (op ⦋p⦌))
    (k : ⦋q⦌ ⟶ ⦋s.1⦌) [Epi k] :
    SSet.yonedaEquiv (mixedCellMap P s z k) ∉ (suffixStage P U).obj (op ⦋p + q + 1⦌) := by
  intro hx
  obtain ⟨t, ⟨r⟩⟩ := earlierRightFactor_of_stage P (mixedCellMap P s z k)
    (isFirstOutside_mixedCellMap P s z k (SimplexCategory.epi_iff_surjective.1 inferInstance)) hx
  have h := (mixedCellMap_classification P s z k).symm.trans r.factors.symm
  obtain ⟨h₁, h₂⟩ := rightFactor_dim_and_eq _ _ z hz k r.operator r.joinMap h
  let : Mono r.suffixMap := r.mono_suffixMap
  have hrt := SimplexCategory.len_le_of_mono r.suffixMap
  have htt := hd t.val t.property
  have hr : r.dim = s.1 := le_antisymm (hrt.trans htt) h₁
  have ht : t.val.1 = s.1 := le_antisymm htt (h₁.trans hrt)
  have he := index_eq_of_mono_right_eq P s t.val r.suffixMap hr ht ((h₂ hr).trans r.right_eq)
  exact hs (he.symm ▸ t.property)

/-- The actual joined boundary enlarged by the degenerate link. -/
abbrev outsideDegenerateBoundary (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :=
  degenerateLinkJoinedBoundary (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)

private abbrev degenerateCellLink (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) :=
  degenerateLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm s.2.val)

private abbrev joinedDegenerateLinkMap (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) :
    simplicialJoin (degenerateCellLink P s).toSSet Δ[s.1] ⟶
      simplicialJoin (cellLink P s) Δ[s.1] :=
  simplicialJoinBifunctor.map ((degenerateCellLink P s).ι ×ₘ 𝟙 _)

private theorem range_joinedDegenerateLinkMap_le (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) :
    SSet.Subcomplex.range (joinedDegenerateLinkMap P s) ≤ outsideDegenerateBoundary P s := by
  unfold outsideDegenerateBoundary degenerateLinkJoinedBoundary
  exact le_sup_left

private theorem range_outsideCellBoundary_le_degenerate (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) :
    SSet.Subcomplex.range (outsideCellBoundary P s) ≤ outsideDegenerateBoundary P s := by
  unfold outsideDegenerateBoundary degenerateLinkJoinedBoundary
  exact le_sup_right

private def FactorsDegenerateBoundary (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ}
    (t : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]) : Prop :=
  ∃ v : (Δ[m] : SSet.{u}) ⟶ (outsideDegenerateBoundary P s).toSSet,
    v ≫ (outsideDegenerateBoundary P s).ι = t

private theorem factorsDegenerateBoundary_of_boundary (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ}
    {t : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]}
    (h : FactorsCellBoundary P s t) : FactorsDegenerateBoundary P s t := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w ≫ SSet.Subcomplex.lift _ (range_outsideCellBoundary_le_degenerate P s), ?_⟩
  rw [Category.assoc, SSet.Subcomplex.lift_ι, hw]

private theorem pureRight_factorsDegenerateBoundary (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {m : ℕ} (y : (Δ[m] : SSet.{u}) ⟶ Δ[s.1]) :
    FactorsDegenerateBoundary P s (y ≫ simplicialJoinInr (cellLink P s) Δ[s.1]) := by
  refine ⟨(y ≫ simplicialJoinInr _ _) ≫ SSet.Subcomplex.lift
    (joinedDegenerateLinkMap P s) (range_joinedDegenerateLinkMap_le P s), ?_⟩
  rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc]
  change _ ≫ (simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
    ((degenerateCellLink P s).ι ×ₘ 𝟙 _)) = _
  rw [simplicialJoinInr_naturality, Category.id_comp]

private theorem mixed_outside_degenerateBoundary (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) {p q : ℕ} (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s)
    (y : (Δ[q] : SSet.{u}) ⟶ Δ[s.1]) (h : ¬ FactorsDegenerateBoundary P s (joinedProbe z y)) :
    Epi (SSet.stdSimplex.preimage y) ∧
      SSet.yonedaEquiv z ∉ (degenerateCellLink P s).obj (op ⦋p⦌) := by
  refine ⟨SimplexCategory.epi_iff_surjective.2 (mixed_epi_of_interior P s z y
    (fun e ↦ h (factorsDegenerateBoundary_of_boundary P s e))), ?_⟩
  intro hz
  let z₀ : (Δ[p] : SSet.{u}) ⟶ (degenerateCellLink P s).toSSet :=
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv z, hz⟩
  have hz₀ : z₀ ≫ (degenerateCellLink P s).ι = z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  apply h
  refine ⟨joinedProbe z₀ y ≫ SSet.Subcomplex.lift
    (joinedDegenerateLinkMap P s) (range_joinedDegenerateLinkMap_le P s), ?_⟩
  rw [Category.assoc, SSet.Subcomplex.lift_ι]
  change ((simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (z₀ ×ₘ y)) ≫
    simplicialJoinBifunctor.map ((degenerateCellLink P s).ι ×ₘ 𝟙 _) = _
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, hz₀, Category.comp_id]

private theorem factor_starts_outside (P : ObjectProperty B.HomotopyCategory)
    (s : OutsideSimplex P) (a : DegeneracyFactorization (SSet.yonedaEquiv.symm s.2.val)) :
    ¬ P (vertexAt (SSet.yonedaEquiv a.simplex) 0) := by
  have h : B.map a.quotient.op (SSet.yonedaEquiv a.simplex) = s.2.val := by
    rw [SSet.yonedaEquiv_naturality, a.factor, Equiv.apply_symm_apply]
  have ha0 : a.quotient.toOrderHom 0 = 0 := by
    obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective.1 a.epi_quotient) 0
    exact le_antisymm (hj ▸ a.quotient.toOrderHom.monotone (Fin.zero_le j)) (Fin.zero_le _)
  have e := s.2.property
  rwa [← h, vertexAt_map, ha0] at e

private theorem mem_stage_of_small_evaluation (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} {n d m : ℕ}
    (hU : ∀ t : OutsideSimplex P, t.1 < n → t ∈ U) (hd : d < n)
    (τ : (Δ[d] : SSet.{u}) ⟶ B) (hτ : ¬ P (vertexAt (SSet.yonedaEquiv τ) 0))
    (w : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (relativeLink (fullSubcategory B P).ι τ) Δ[d]) :
    SSet.yonedaEquiv (w ≫ linkEvaluation (fullSubcategory B P).ι τ) ∈
      (suffixStage P U).obj (op ⦋m⦌) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  rw [Equiv.apply_symm_apply] at hτ
  let t : OutsideSimplex P := ⟨d, ⟨x, hτ⟩⟩
  apply range_outsideCellEvaluation_le P ⟨t, hU t hd⟩
  exact ⟨SSet.yonedaEquiv w, (SSet.yonedaEquiv_comp w
    (outsideCellEvaluation P t)).symm⟩

private theorem mem_stage_of_joinedDegenerateLink (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U) (hdeg : s.2.val ∈ B.degenerate s.1)
    {m : ℕ}
    (w : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (degenerateCellLink P s).toSSet Δ[s.1]) :
    SSet.yonedaEquiv (w ≫ joinedDegenerateLinkMap P s ≫ outsideCellEvaluation P s) ∈
      (suffixStage P U).obj (op ⦋m⦌) := by
  let i := (fullSubcategory B P).ι
  let σ : (Δ[s.1] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm s.2.val
  let K := degenerateCellLink P s
  let ev := joinedDegenerateLinkMap P s ≫ outsideCellEvaluation P s
  let claim := fun n (v _ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin K.toSSet Δ[s.1]) ↦
    SSet.yonedaEquiv (v ≫ ev) ∈ (suffixStage P U).obj (op ⦋n⦌)
  apply sameColor_induction claim ?_ ?_ ?_ w w rfl
  · intro n y _
    change SSet.yonedaEquiv ((y ≫ simplicialJoinInl K.toSSet Δ[s.1]) ≫
      joinedDegenerateLinkMap P s ≫ outsideCellEvaluation P s) ∈ _
    rw [Category.assoc y, ← Category.assoc (simplicialJoinInl K.toSSet Δ[s.1]),
      simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl]
    change SSet.yonedaEquiv ((y ≫ K.ι ≫ linkProjection i σ) ≫ i) ∈ _
    rw [SSet.yonedaEquiv_comp]
    exact Or.inl ((SSet.yonedaEquiv (y ≫ K.ι ≫ linkProjection i σ)).property)
  · intro n y _
    have hd : SSet.yonedaEquiv σ ∈ B.degenerate s.1 := by
      simpa only [σ, Equiv.apply_symm_apply] using hdeg
    obtain ⟨a⟩ := DegeneracyFactorization.nonempty_iff.2 hd
    let y' := (y ≫ SSet.stdSimplex.map a.quotient) ≫
      simplicialJoinInr (relativeLink i a.simplex) Δ[a.dim]
    have h' : y' ≫ linkEvaluation i a.simplex = y ≫ σ := by
      dsimp only [y']
      rw [Category.assoc, linkEvaluation_inr, Category.assoc, a.factor]
    change SSet.yonedaEquiv ((y ≫ simplicialJoinInr K.toSSet Δ[s.1]) ≫
      joinedDegenerateLinkMap P s ≫ outsideCellEvaluation P s) ∈ _
    rw [Category.assoc y, ← Category.assoc (simplicialJoinInr K.toSSet Δ[s.1]),
      simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr, ← h']
    exact mem_stage_of_small_evaluation P hU a.proper a.simplex (factor_starts_outside P s a) y'
  · intro p q z _ y _
    have hz : SSet.yonedaEquiv (z ≫ K.ι) ∈ (degenerateLink i σ).obj (op ⦋p⦌) := by
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv z).property
    obtain ⟨a, u, hu⟩ := (mem_degenerateLink_iff i _).1 hz
    let z' := SSet.yonedaEquiv.symm u
    have hz' : z' ≫ degenerationLinkMap i a = z ≫ K.ι := by
      apply SSet.yonedaEquiv.injective
      rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    let y' := joinedProbe z' (y ≫ SSet.stdSimplex.map a.quotient)
    have ha : simplicialJoinBifunctor.map (degenerationLinkMap i a ×ₘ 𝟙 (Δ[s.1] : SSet.{u})) ≫
        linkEvaluation i σ = rightRestriction a.quotient ≫ linkEvaluation i a.simplex := by
      simpa only [Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.assoc] using
        degenerationLinkMap_eval i a (𝟙 _)
    have he : joinedProbe z y ≫ ev = y' ≫ linkEvaluation i a.simplex := by
      change ((simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (z ×ₘ y)) ≫
          simplicialJoinBifunctor.map (K.ι ×ₘ 𝟙 _) ≫ linkEvaluation i σ =
        ((simplicialJoinStdIso p q).inv ≫
          simplicialJoinBifunctor.map (z' ×ₘ (y ≫ SSet.stdSimplex.map a.quotient))) ≫
          linkEvaluation i a.simplex
      have eh : simplicialJoinBifunctor.map (z ×ₘ y) ≫
          simplicialJoinBifunctor.map (K.ι ×ₘ 𝟙 (Δ[s.1] : SSet.{u})) =
          simplicialJoinBifunctor.map (z' ×ₘ y) ≫
            simplicialJoinBifunctor.map (degenerationLinkMap i a ×ₘ 𝟙 (Δ[s.1] : SSet.{u})) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, prod_comp,
          prod_comp, Category.comp_id]
        change simplicialJoinBifunctor.map ((z ≫ K.ι) ×ₘ y) =
          simplicialJoinBifunctor.map ((z' ≫ degenerationLinkMap i a) ×ₘ y)
        rw [hz']
      have ee : simplicialJoinBifunctor.map (z ×ₘ y) ≫
          simplicialJoinBifunctor.map (K.ι ×ₘ 𝟙 (Δ[s.1] : SSet.{u})) ≫ linkEvaluation i σ =
          simplicialJoinBifunctor.map (z' ×ₘ y) ≫ rightRestriction a.quotient ≫
            linkEvaluation i a.simplex := by
        rw [← Category.assoc, eh, Category.assoc, ha]
      rw [Category.assoc, Category.assoc, ee]
      change _ ≫ simplicialJoinBifunctor.map (z' ×ₘ y) ≫
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.stdSimplex.map a.quotient) ≫ _ = _
      rw [← Category.assoc (simplicialJoinBifunctor.map (z' ×ₘ y)), ← CategoryTheory.Functor.map_comp,
        prod_comp, Category.comp_id]
    change SSet.yonedaEquiv (joinedProbe z y ≫ ev) ∈ _
    rw [he]
    exact mem_stage_of_small_evaluation P hU a.proper a.simplex (factor_starts_outside P s a) y'

/-- The enlarged boundary of a degenerate cell maps into the preceding
stage by the actual evaluation map. -/
theorem range_outsideDegenerateBoundary_le_stage (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U) (hdeg : s.2.val ∈ B.degenerate s.1) :
    SSet.Subcomplex.range ((outsideDegenerateBoundary P s).ι ≫ outsideCellEvaluation P s) ≤
      suffixStage P U := by
  rintro ⟨⟨m⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
  change (outsideCellEvaluation P s).app (op ⦋m⦌) x ∈ _
  change x ∈ (SSet.Subcomplex.range (joinedDegenerateLinkMap P s)).obj (op ⦋m⦌) ∪
    (SSet.Subcomplex.range (outsideCellBoundary P s)).obj (op ⦋m⦌) at hx
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CategoryTheory.NatTrans.comp_app,
      comp_apply] using mem_stage_of_joinedDegenerateLink P s hU hdeg (SSet.yonedaEquiv.symm y)
  · exact range_outsideCellBoundary_le_stage P s hU _ ⟨y, rfl⟩

private theorem joinedProbe_evaluation_eq_mixedCellMap
    (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P)
    {p q : ℕ} (z : (Δ[p] : SSet.{u}) ⟶ cellLink P s) (y : (Δ[q] : SSet.{u}) ⟶ Δ[s.1]) :
    joinedProbe z y ≫ outsideCellEvaluation P s =
      mixedCellMap P s z (SSet.stdSimplex.preimage y) := by
  change _ = joinedProbe z (SSet.stdSimplex.map (SSet.stdSimplex.preimage y)) ≫ _
  rw [SSet.stdSimplex.map_preimage]

private theorem not_mem_old_of_outsideDegenerateBoundary (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P) (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U)
    {m : ℕ} (w : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1])
    (hw : ¬ FactorsDegenerateBoundary P s w) :
    SSet.yonedaEquiv (w ≫ outsideCellEvaluation P s) ∉ (suffixStage P U).obj (op ⦋m⦌) := by
  let claim := fun n (w _ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]) ↦
    ¬ FactorsDegenerateBoundary P s w →
      SSet.yonedaEquiv (w ≫ outsideCellEvaluation P s) ∉ (suffixStage P U).obj (op ⦋n⦌)
  apply sameColor_induction claim ?_ ?_ ?_ w w rfl hw
  · intro n y _ hy
    exact (hy (factorsDegenerateBoundary_of_boundary P s (pureLeft_factorsCellBoundary P s y))).elim
  · intro n y _ hy
    exact (hy (pureRight_factorsDegenerateBoundary P s y)).elim
  · intro p q z _ y _ h
    obtain ⟨hk, hz⟩ := mixed_outside_degenerateBoundary P s z y h
    let := hk
    change SSet.yonedaEquiv (joinedProbe z y ≫ outsideCellEvaluation P s) ∉ _
    rw [joinedProbe_evaluation_eq_mixedCellMap]
    exact not_mem_suffixStage_of_mixed_outside_degenerateLink P s hd hs z hz _

private theorem outsideCell_injective_outsideDegenerateBoundary
    (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) {m : ℕ}
    {x y : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]}
    (hx : ¬ FactorsDegenerateBoundary P s x) (hy : ¬ FactorsDegenerateBoundary P s y)
    (h : x ≫ outsideCellEvaluation P s = y ≫ outsideCellEvaluation P s) : x = y := by
  obtain ⟨a, ha, hxa, _⟩ := interior_cell_cut P s x
    (fun e ↦ hx (factorsDegenerateBoundary_of_boundary P s e))
  obtain ⟨b, hb, hyb, _⟩ := interior_cell_cut P s y
    (fun e ↦ hy (factorsDegenerateBoundary_of_boundary P s e))
  rw [h] at ha
  have hab := ha.unique hb
  subst b
  have hc : x ≫ LeanFormalizations.Quasicategories.color (cellLink P s) Δ[s.1] =
      y ≫ LeanFormalizations.Quasicategories.color (cellLink P s) Δ[s.1] :=
    stdSimplex_map_ext_by_vertices fun j ↦ (hxa j).trans (hyb j).symm
  let claim := fun n (x y : (Δ[n] : SSet.{u}) ⟶ simplicialJoin (cellLink P s) Δ[s.1]) ↦
    ¬ FactorsDegenerateBoundary P s x → ¬ FactorsDegenerateBoundary P s y →
      x ≫ outsideCellEvaluation P s = y ≫ outsideCellEvaluation P s → x = y
  apply sameColor_induction claim ?_ ?_ ?_ x y hc hx hy h
  · intro n z _ hz _ _
    exact (hz (factorsDegenerateBoundary_of_boundary P s (pureLeft_factorsCellBoundary P s z))).elim
  · intro n z _ hz _ _
    exact (hz (pureRight_factorsDegenerateBoundary P s z)).elim
  · intro p q z z' w w' hz hz' h
    obtain ⟨hk, h₀⟩ := mixed_outside_degenerateBoundary P s z w hz
    obtain ⟨hk', h₀'⟩ := mixed_outside_degenerateBoundary P s z' w' hz'
    let := hk
    let := hk'
    change joinedProbe z w ≫ outsideCellEvaluation P s =
      joinedProbe z' w' ≫ outsideCellEvaluation P s at h
    rw [joinedProbe_evaluation_eq_mixedCellMap, joinedProbe_evaluation_eq_mixedCellMap] at h
    obtain ⟨rfl, he⟩ := mixedCellMap_injective_outside_degenerateLink P s h₀ h₀' h
    have hw : w = w' := (SSet.stdSimplex.map_preimage w).symm.trans
      ((congrArg SSet.stdSimplex.map he).trans (SSet.stdSimplex.map_preimage w'))
    rw [hw]

private theorem not_factorsDegenerateBoundary_of_not_mem_range
    (P : ObjectProperty B.HomotopyCategory) (s : OutsideSimplex P) {m : ℕ}
    {y : (simplicialJoin (cellLink P s) Δ[s.1]) _⦋m⦌}
    (hy : y ∉ Set.range ((outsideDegenerateBoundary P s).ι.app (op ⦋m⦌))) :
    ¬ FactorsDegenerateBoundary P s (SSet.yonedaEquiv.symm y) := by
  rintro ⟨v, hv⟩
  apply hy
  refine ⟨SSet.yonedaEquiv v, ?_⟩
  rw [← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply]

/-- The actual enlarged-boundary inclusion into the preceding stage. -/
def outsideDegenerateBoundaryLift (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U) (hdeg : s.2.val ∈ B.degenerate s.1) :
    (outsideDegenerateBoundary P s).toSSet ⟶ (suffixStage P U : SSet.{u}) :=
  SSet.Subcomplex.lift ((outsideDegenerateBoundary P s).ι ≫ outsideCellEvaluation P s)
    (range_outsideDegenerateBoundary_le_stage P s hU hdeg)

/-- **Degenerate successor step of HTT 4.3.2.7 and 4.3.2.13.** The new
stage is the actual pushout along the enlarged joined boundary. -/
theorem isPushout_degenerate_outsideCell_successor (P : ObjectProperty B.HomotopyCategory)
    {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U)
    (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U) (hdeg : s.2.val ∈ B.degenerate s.1) :
    IsPushout (outsideDegenerateBoundaryLift P s hU hdeg) (outsideDegenerateBoundary P s).ι
      (SSet.Subcomplex.homOfLE (suffixStage_mono P (Set.subset_insert s U)))
      (outsideCellLift P U s) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    have : Mono ((outsideDegenerateBoundary P s).ι.app (op ⦋m⦌)) :=
      (NatTrans.mono_iff_mono_app _).1 inferInstance _
    refine Types.isPushout_of_isPullback_of_mono
      (r' := (suffixStage P U).ι.app (op ⦋m⦌))
      (b' := (outsideCellEvaluation P s).app (op ⦋m⦌))
      (k := (suffixStage P (insert s U)).ι.app (op ⦋m⦌)) ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ (CategoryTheory.mono_iff_injective _).1 inferInstance h,
        fun x y h ↦ ?_⟩
      have h' : x.val = (outsideCellEvaluation P s).app (op ⦋m⦌) y := h
      have hy : y ∈ Set.range ((outsideDegenerateBoundary P s).ι.app (op ⦋m⦌)) := by
        by_contra hn
        have he := not_mem_old_of_outsideDegenerateBoundary P s hd hs (SSet.yonedaEquiv.symm y)
          (not_factorsDegenerateBoundary_of_not_mem_range P s hn)
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he
        exact he (h' ▸ x.property)
      obtain ⟨z, rfl⟩ := hy
      exact ⟨z, Subtype.ext h'.symm, rfl⟩
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := x
      rw [suffixStage_insert] at hx
      rcases hx with hx | ⟨y, hy⟩
      · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext rfl⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    · intro x y hx hy h
      have e : (SSet.yonedaEquiv.symm x : (Δ[m] : SSet.{u}) ⟶
          simplicialJoin (cellLink P s) Δ[s.1]) = SSet.yonedaEquiv.symm y := by
        apply outsideCell_injective_outsideDegenerateBoundary P s
          (not_factorsDegenerateBoundary_of_not_mem_range P s hx)
          (not_factorsDegenerateBoundary_of_not_mem_range P s hy)
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
      exact SSet.yonedaEquiv.symm.injective e)⟩

/-- The inclusion from the old stage to the degenerate successor is a
categorical equivalence. -/
theorem categoricalEquivalences_suffixStage_insert_of_degenerate [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) {U : Set (OutsideSimplex P)} (s : OutsideSimplex P)
    (hU : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ U)
    (hd : ∀ t ∈ U, t.1 ≤ s.1) (hs : s ∉ U) (hdeg : s.2.val ∈ B.degenerate s.1) :
    SSet.categoricalEquivalences
      (SSet.Subcomplex.homOfLE (suffixStage_mono P (Set.subset_insert s U))) := by
  have hσ : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s.2.val) ∈ B.degenerate s.1 := by
    rw [Equiv.apply_symm_apply]
    exact hdeg
  have h := isPushout_degenerate_outsideCell_successor P s hU hd hs hdeg
  have he := categoricalEquivalences_degenerateLinkJoinedBoundary_ι (fullSubcategory B P).ι hσ
  exact (SSet.categoricalAnodyneExtensions_of_isPushout h.flip ⟨inferInstance, he⟩).2

end

end HigherToposTheory.PointwiseKanExtension
