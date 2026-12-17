/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

`hasLiftingProperty_restrict_of_extend` adapts Keima Akasaka's lifting argument in
`LeanFormalizations/Quasicategories/UndercategoryRelativeLifting.lean`, and the identification of
the joined boundaries with a boundary follows the identification of joined horns in Keima
Akasaka's `LeanFormalizations/Quasicategories/StandardBoundaryHornJoin.lean`, both in
lean-formalizations at revision 261fbe0d5ea05b761b6a225f94ef5c19ac00d99f. Both arguments are
taken from the Book's adaptations in `HigherToposTheory.Chapter2.RelativeUndercategoryLifting`
and `HigherToposTheory.Chapter2.StandardHornBoundaryJoin`. Here the ambient map is fixed and
only diagrams whose first vertex is initial are extended.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.InitialObjectDuality
import all HigherToposTheory.Chapter2.StandardHornBoundaryJoin

/-!
# Restricting a simplex with an initial first vertex to its boundary

[HTT Lemma 4.2.3.3, printed p. 249](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=267)
(April 9, 2017) concerns a simplex `σ : Δ[n] ⟶ C` of an ∞-category whose vertex `0` is
initial. It asserts that restricting along `∂Δ[n] ⊆ Δ[n]` gives a trivial fibration
`C_{σ/} ⟶ C_{∂σ/}`.

* `trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isInitial` proves this for
  every simplicial set `C` when the vertex is strongly initial (the dual of Definition 1.2.12.3).
* `trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isHInitial` is the printed
  statement. Here `C` is a quasicategory and the vertex is initial in the sense of Remark
  1.2.12.6. By the dual of Corollary 1.2.12.5 (`SimplicialMap.isHInitial_iff_isInitial`) the two
  notions agree.

The restriction is the Book's `simplicialUndercategoryChange` along `(boundary n).ι` with the
identity of `C`, and `n = 0` is included. Then `∂Δ[0]` is empty and the target of the
restriction is the undercategory of the empty diagram.

For `n > 0` the proof follows the source. A lifting problem for `∂Δ[m] ⊆ Δ[m]` is an extension
problem along the union of `∂Δ[n] ⋆ Δ[m]` and `Δ[n] ⋆ ∂Δ[m]` in `Δ[n] ⋆ Δ[m]`. The ordered sum
identifies this inclusion with `∂Δ[n + m + 1] ⊆ Δ[n + m + 1]`, and the extension exists because
vertex `0` goes to an initial vertex. For `n = 0` the proof takes another route. The projection
of the empty diagram's undercategory is an isomorphism, so the restriction is the projection
`C_{σ/} ⟶ C` up to that isomorphism. This projection is a trivial Kan fibration by the dual of
Definition 1.2.12.3 (`isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection`).
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary boundaryFirstVertex)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- The restriction of undercategories along `k` lifts against `j` as soon as every map out of
the joined pushout that restricts to `p` extends over the join. -/
private theorem hasLiftingProperty_restrict_of_extend
    {A B K L C Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ C)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (extend : ∀ d : Q ⟶ C, simplicialJoinInl L A ≫ s ≫ d = p → ∃ l, v ≫ l = d) :
    HasLiftingProperty j (simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let a := simplicialUndercategoryHomEquiv p A f
  let b := simplicialUndercategoryHomEquiv (k ≫ p) B g
  have agree : simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a.val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b.val := by
    have hLeg := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (k ≫ p) A z).val) sq.w
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
      Category.comp_id] at hLeg
    exact hLeg
  obtain ⟨l, hl⟩ := extend (po.desc a.val b.val agree) (by rw [po.inl_desc]; exact a.property)
  have hlA : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ l = a.val := by
    rw [← hs, Category.assoc, hl]
    exact po.inl_desc _ _ _
  have hlB : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ l = b.val := by
    rw [← ht, Category.assoc, hl]
    exact po.inr_desc _ _ _
  have hp : simplicialJoinInl L B ≫ l = p := by
    have hincl := simplicialJoinInl_naturality (𝟙 L) j
    rw [Category.id_comp] at hincl
    rw [← hincl, Category.assoc, hlA]
    exact a.property
  let m := (simplicialUndercategoryHomEquiv p B).symm ⟨l, hp⟩
  have hm : (simplicialUndercategoryHomEquiv p B m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hm]
    exact hlA
  · apply (simplicialUndercategoryHomEquiv (k ≫ p) B).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, hm, Category.comp_id]
    exact hlB

/-- The faces of `Δ[a + m + 2]` omitting a vertex of either block cover its boundary. -/
private theorem boundaryJoinFaces_sup (a m : ℕ) :
    (⨆ j : Fin (a + 2), stdSimplex.face.{u} {standardHornBoundaryJoinIndex (n := m) j}ᶜ) ⊔
      (⨆ j : Fin (m + 1), stdSimplex.face {rightOmittedVertex (m := a) j}ᶜ) =
      boundary (a + m + 2) := by
  rw [boundary_eq_iSup]
  apply le_antisymm
  · exact sup_le (iSup_le fun j ↦ le_iSup (fun i ↦ stdSimplex.face {i}ᶜ) _)
      (iSup_le fun j ↦ le_iSup (fun i ↦ stdSimplex.face {i}ᶜ) _)
  · refine iSup_le fun i ↦ ?_
    by_cases h : i.val < a + 2
    · let k : Fin (a + 2) := ⟨i.val, h⟩
      have hk : standardHornBoundaryJoinIndex (n := m) k = i := Fin.ext rfl
      rw [← hk]
      exact le_sup_of_le_left (le_iSup
        (fun l : Fin (a + 2) ↦ stdSimplex.face {standardHornBoundaryJoinIndex (n := m) l}ᶜ) k)
    · let k : Fin (m + 1) := ⟨i.val - (a + 2), by have hi := i.isLt; omega⟩
      have hk : rightOmittedVertex (m := a) k = i := by
        apply Fin.ext
        simp only [rightOmittedVertex, k]
        omega
      rw [← hk]
      exact le_sup_of_le_right (le_iSup
        (fun l : Fin (m + 1) ↦ stdSimplex.face {rightOmittedVertex (m := a) l}ᶜ) k)

/-- Under the ordered sum, the joined boundaries `∂Δ[a + 1] ⋆ Δ[m]` and `Δ[a + 1] ⋆ ∂Δ[m]`
together form the boundary of `Δ[a + m + 2]`. -/
theorem standardBoundaryJoin_range_sup (a m : ℕ) :
    Subcomplex.range
        (simplicialJoinBifunctor.map ((boundary (a + 1)).ι ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫
          (standardHornBoundaryJoinIso a m).hom) ⊔
      Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[a + 1] : SSet.{u}) ×ₘ (boundary m).ι) ≫
          (standardHornBoundaryJoinIso a m).hom) =
      boundary (a + m + 2) := by
  rw [Subcomplex.range_comp, boundary_eq_iSup (a + 1), simplicialJoin_range_iSup_left,
    Subcomplex.image_iSup, Subcomplex.range_comp, boundary_eq_iSup m,
    simplicialJoin_range_iSup_right, Subcomplex.image_iSup]
  simp only [← Subcomplex.range_comp, joinLeftFaceRange, joinRightFaceRange]
  exact boundaryJoinFaces_sup a m

/-- The ordered sum sends vertex `0` of the left factor to vertex `0`. -/
private theorem standardHornBoundaryJoinIso_inl_zero (a m : ℕ) :
    (standardHornBoundaryJoinIso a m).hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[a + 1] : SSet.{u}) Δ[m]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = stdSimplex.obj₀Equiv.symm 0 := by
  change (simplicialJoinInl _ _ ≫ (standardHornBoundaryJoinIso a m).hom).app _ _ = _
  simp only [standardHornBoundaryJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    simplicialJoinStdIso_inl, ← Functor.map_comp]
  apply stdSimplex.ext
  intro i
  apply Fin.ext
  change ((joinLeftCofaceOrdinalIso a m).hom.toOrderHom
    ((AugmentedSimplexCategory.inl' ⦋a + 1⦌ ⦋m⦌).toOrderHom 0)).val = 0
  rw [joinLeftCofaceOrdinalIso_val, inl_val]
  rfl

/-- For `n = a + 1`, restriction to the boundary lifts against every boundary inclusion. -/
private theorem hasLiftingProperty_boundaryRestrict {C : SSet.{u}} {a : ℕ}
    (σ : (Δ[a + 1] : SSet.{u}) ⟶ C)
    (hσ : IsInitial C (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (m : ℕ) :
    HasLiftingProperty (boundary m).ι (simplicialUndercategoryChange
      (r := (boundary (a + 1)).ι ≫ σ) σ (boundary (a + 1)).ι (𝟙 C) (by simp)) := by
  let k := (boundary.{u} (a + 1)).ι
  let j := (boundary.{u} m).ι
  let W := Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[m] : SSet.{u}))) ⊔
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[a + 1] : SSet.{u}) ×ₘ j))
  have po := (simplicialJoin_isPushout k j (Q := W) rfl).flip
  refine hasLiftingProperty_restrict_of_extend j k σ po (Subcomplex.lift_ι _ _)
    (Subcomplex.lift_ι _ _) fun d hd ↦ ?_
  let S := standardHornBoundaryJoinIso.{u} a m
  have hG : GaloisConnection (fun T ↦ Subcomplex.image T S.hom)
      (fun T ↦ Subcomplex.preimage T S.hom) :=
    fun T U ↦ Subcomplex.image_le_iff T S.hom U
  have hr : Subcomplex.range (W.ι ≫ S.hom) = boundary (a + m + 2) := by
    rw [← Subcomplex.image_eq_range]
    change (Subcomplex.range _ ⊔ Subcomplex.range _).image S.hom = _
    rw [hG.l_sup, ← Subcomplex.range_comp, ← Subcomplex.range_comp]
    exact standardBoundaryJoin_range_sup a m
  let φ := asIso (Subcomplex.toRange (W.ι ≫ S.hom)) ≪≫ Subcomplex.eqToIso hr
  have hφ : φ.hom ≫ (boundary (a + m + 2)).ι = W.ι ≫ S.hom := by
    rw [Iso.trans_hom, asIso_hom, Subcomplex.eqToIso_hom, Category.assoc,
      Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  let v₀ : (Δ[a + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let s := W.lift (simplicialJoinBifunctor.map (𝟙 (Δ[a + 1] : SSet.{u}) ×ₘ j)) le_sup_right
  have hv : φ.inv.app (op ⦋0⦌) (boundaryFirstVertex (a + m + 1)) =
      s.app (op ⦋0⦌) ((simplicialJoinInl (Δ[a + 1] : SSet.{u}) (∂Δ[m] : SSet.{u})).app
        (op ⦋0⦌) v₀) := by
    apply injective_of_mono ((W.ι ≫ S.hom).app (op ⦋0⦌))
    have hinl : simplicialJoinInl (Δ[a + 1] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫ s ≫ W.ι ≫ S.hom =
        simplicialJoinInl (Δ[a + 1] : SSet.{u}) Δ[m] ≫ S.hom := by
      rw [← Category.assoc s, Subcomplex.lift_ι, ← Category.assoc, simplicialJoinInl_naturality,
        Category.id_comp]
    have hbd : φ.inv ≫ W.ι ≫ S.hom = (boundary (a + m + 2)).ι := by
      rw [← hφ, Iso.inv_hom_id_assoc]
    have h₁ := ConcreteCategory.congr_hom (congr_app hbd (op ⦋0⦌))
      (boundaryFirstVertex (a + m + 1))
    have h₂ := ConcreteCategory.congr_hom (congr_app hinl (op ⦋0⦌)) v₀
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, standardHornBoundaryJoinIso_inl_zero]
    rfl
  have hx : (φ.inv ≫ d).app (op ⦋0⦌) (boundaryFirstVertex (a + m + 1)) =
      σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hv, ← hd]
    rfl
  obtain ⟨g, hg⟩ := isInitial_iff_boundary.1 hσ (a + m + 1) (φ.inv ≫ d) hx
  refine ⟨S.hom ≫ g, ?_⟩
  rw [← Category.assoc, ← hφ, Category.assoc, hg, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]

/-- **HTT Lemma 4.2.3.3 for strongly initial vertices.** For a simplex `σ : Δ[n] ⟶ C` of any
simplicial set whose vertex `0` is strongly initial (the dual of Definition 1.2.12.3), the
restriction `C_{σ/} ⟶ C_{∂σ/}` along `∂Δ[n] ⊆ Δ[n]` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isInitial
    {C : SSet.{u}} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hσ : IsInitial C (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    trivialKanFibrations (simplicialUndercategoryChange
      (r := (boundary n).ι ≫ σ) σ (boundary n).ι (𝟙 C) (by simp)) := by
  cases n with
  | succ a => exact (trivialKanFibrations_iff _).2 (hasLiftingProperty_boundaryRestrict σ hσ)
  | zero =>
    have hK : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    have : IsIso (simplicialUndercategoryProjection ((boundary 0).ι ≫ σ)) :=
      isIso_simplicialUndercategoryProjection_of_isInitial hK _
    have hσ' : σ = SSet.const (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [← yonedaEquiv_symm_zero]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change σ.app _ (yonedaEquiv (𝟙 _)) = _
      congr 1
      exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hp : trivialKanFibrations (simplicialUndercategoryProjection σ) := by
      rw [hσ']
      exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 hσ
    have hc := simplicialUndercategoryChange_projection σ (boundary 0).ι (𝟙 C)
      (r := (boundary 0).ι ≫ σ) (by simp)
    rw [Category.comp_id (simplicialUndercategoryProjection σ), ← IsIso.eq_comp_inv] at hc
    rw [hc]
    refine (trivialKanFibrations_iff _).2 fun m ↦ ?_
    have := (trivialKanFibrations_iff _).1 hp m
    infer_instance

/-- **HTT Lemma 4.2.3.3.** For a quasicategory `C` and a simplex `σ : Δ[n] ⟶ C` whose
vertex `0` is initial in the sense of Remark 1.2.12.6, the restriction `C_{σ/} ⟶ C_{∂σ/}`
along `∂Δ[n] ⊆ Δ[n]` is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isHInitial
    {C : SSet.{u}} [C.Quasicategory] {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C)
    (hσ : SimplicialMap.IsHInitial (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    trivialKanFibrations (simplicialUndercategoryChange
      (r := (boundary n).ι ≫ σ) σ (boundary n).ι (𝟙 C) (by simp)) :=
  trivialKanFibrations_simplicialUndercategoryBoundaryRestrict_of_isInitial σ
    ((SimplicialMap.isHInitial_iff_isInitial _).1 hσ)

end HigherToposTheory
