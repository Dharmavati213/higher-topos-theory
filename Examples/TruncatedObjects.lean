module

import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter1.Quasicategories
import HigherToposTheory.Chapter2.LowKanTruncation
import LeanFormalizations.Quasicategories.FinalVertices

/-!
Examples and negative controls for HTT §5.5.6 (Definition 5.5.6.1, Notation 5.5.6.2,
Lemma 5.5.6.3, Proposition 5.5.6.5, and Remarks 5.5.6.6–5.5.6.7), formalized in
`HigherToposTheory.Chapter5.TruncatedObjects`.

Highlights:
1. Positive witness (Definition 5.5.6.1): the terminal vertex `1` of `Δ[1]` is `(-2)`-truncated
   and hence discrete (`0`-truncated).
2. Negative control (Definition 5.5.6.1 & Lemma 5.5.6.3): the initial vertex `0` of `Δ[1]` is
   **not** `(-2)`-truncated, because the boundary map `∂Δ[1] ⟶ Δ[1]` sending `0 ↦ 1` and `1 ↦ 0`
   does not extend to `Δ[1]`.
3. Positive witness (Notation 5.5.6.2): the nerve unit
   `τ≤0 Δ[1] ⟶ nerve (discreteObjectsCategory Δ[1])` is a categorical equivalence.
4. Positive witness (Lemma 5.5.6.3): for the `(-1)`-truncated vertex `0 ∈ Δ[1]`, every map
   `∂Δ[m + 1] ⟶ Δ[1]` sending the last vertex to `0` extends to `Δ[m + 1]` for all `m + 1 ≥ 2`.
5. Positive witness & negative control (Remark 5.5.6.7): for the identity coCartesian fibration
   `𝟙 : Δ[1] ⟶ Δ[1]` and the Cartesian edge `𝟙 : Δ[1] ⟶ Δ[1]` from `0` to `1`:
   - `1` is `(-2)`-truncated in the target fiber `M₁` and hence in `M = Δ[1]`;
   - `0` is `(-2)`-truncated in the source fiber `M₀` (for every `k : ℤ`) and `(-1)`-truncated in
     `M = Δ[1]`;
   - **Negative control at `k = -2`**: `0` is `(-2)`-truncated in `M₀`, yet **not** `(-2)`-truncated
     in `M = Δ[1]` (explaining why `isTruncatedObject_in_total_of_cartesianEdge` requires `-1 ≤ k`).
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial

universe u

namespace TruncatedObjectsExamples

noncomputable section

private abbrev v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- Positive witness (Definition 5.5.6.1): the vertex `1` of `Δ[1]` is `(-2)`-truncated. -/
theorem isTruncatedObject_neg_two_v1 : IsTruncatedObject (-2) (v1.{u}) := by
  intro d
  have hle : stdSimplex.obj₀Equiv d ≤ (1 : Fin 2) := Fin.le_last _
  have hT : IsTerminal (rightMappingSpace (C := (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv d)) v1.{u}) :=
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex hle).ofIso
      (rightMappingSpaceIso _ _).symm
  rw [Equiv.symm_apply_apply] at hT
  exact isHomotopyTruncated_of_isTerminal hT (-2)

/-- Positive witness (Definition 5.5.6.1): `1 ∈ Δ[1]` is discrete (`0`-truncated). -/
theorem isDiscreteObject_v1 : IsDiscreteObject (v1.{u}) :=
  isTruncatedObject_neg_two_v1.mono (by omega)

private theorem const_app_zero {X C : SSet.{u}} (x : C _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const x : X ⟶ C).app (op ⦋0⦌) v = x := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  exact h

private theorem boundary_one_const {n : ℕ} (s : (∂Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) :
    s.val i = s.val 0 := by
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.prop
  have hi : s.val i ≠ k := fun h ↦ hk ⟨i, h⟩
  have h0 : s.val 0 ≠ k := fun h ↦ hk ⟨0, h⟩
  omega

/-- The map `∂Δ[1] ⟶ Δ[1]` sending vertex `0` to `1` and vertex `1` to `0`. -/
private def swapBoundary : (∂Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun s ↦
    if s.val 0 = 0 then (SSet.const v1.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋n⦌) s.val
    else (SSet.const v0.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋n⦌) s.val
  naturality := by
    intro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
    apply ConcreteCategory.hom_ext
    intro s
    have hEq : ((∂Δ[1] : SSet.{u}).map f s).val 0 = s.val 0 := by
      change s.val (f.unop.toOrderHom 0) = s.val 0
      exact boundary_one_const s (f.unop.toOrderHom 0)
    change (if ((∂Δ[1] : SSet.{u}).map f s).val 0 = 0 then _ else _) =
      (Δ[1] : SSet.{u}).map f (if s.val 0 = 0 then _ else _)
    rw [hEq]
    split_ifs
    · exact (SSet.const v1.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).naturality_apply f s.val
    · exact (SSet.const v0.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).naturality_apply f s.val

/-- Negative control (Definition 5.5.6.1 & Lemma 5.5.6.3): the initial vertex `0 ∈ Δ[1]` is
**not** `(-2)`-truncated, because `swapBoundary : ∂Δ[1] ⟶ Δ[1]` (sending `0 ↦ 1` and `1 ↦ 0`)
admits no extension to `Δ[1]`. -/
theorem not_isTruncatedObject_neg_two_v0 : ¬ IsTruncatedObject (-2) (v0.{u}) := by
  intro h
  have hlast : swapBoundary.{u}.app (op ⦋0⦌) (boundaryLastVertex 0) = v0.{u} := by
    have h1 : (boundaryLastVertex.{u} 0).val 0 = 1 := by
      change (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) 0 = 1
      exact stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)
    change (if (boundaryLastVertex.{u} 0).val 0 = 0 then
      (SSet.const v1.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) (boundaryLastVertex.{u} 0).val
      else (SSet.const v0.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) (boundaryLastVertex.{u} 0).val) =
      v0.{u}
    rw [h1]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact const_app_zero v0.{u} _
  obtain ⟨g, hg⟩ :=
    (isTruncatedObject_iff_exists_boundary_extension (k := -2) (c := v0.{u})).1 h 0 (by omega)
      swapBoundary.{u} hlast
  let σ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv g
  have h01 : (stdSimplex.asOrderHom σ) 0 ≤ (stdSimplex.asOrderHom σ) 1 :=
    (stdSimplex.asOrderHom σ).monotone (by decide : (0 : Fin 2) ≤ 1)
  let b0 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨v0.{u}, (SSet.mem_boundary_iff_notMem_range v0.{u}).2 ⟨1, by
      rintro ⟨i, hi⟩
      have h0 : v0.{u} i = 0 := by
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        exact stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)
      exact absurd (h0.symm.trans hi) (by decide)⟩⟩
  have hsrc_app : g.app (op ⦋0⦌) v0.{u} = v1.{u} := by
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) b0
    have h0 : b0.val 0 = 0 := stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)
    have hswap : swapBoundary.{u}.app (op ⦋0⦌) b0 = v1.{u} := by
      change (if b0.val 0 = 0 then
        (SSet.const v1.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) b0.val
        else (SSet.const v0.{u} : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌) b0.val) = v1.{u}
      rw [h0]
      simp only [↓reduceIte]
      exact const_app_zero v1.{u} _
    exact hEq.trans hswap
  have htgt_app : g.app (op ⦋0⦌) v1.{u} = v0.{u} := by
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) (boundaryLastVertex 0)
    have hbv : (boundaryLastVertex.{u} 0).val = v1.{u} := by
      apply stdSimplex.obj₀Equiv.{u}.injective
      change (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) 0 = _
      exact (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).symm
    change g.app (op ⦋0⦌) (boundaryLastVertex.{u} 0).val = _ at hEq
    rw [hbv] at hEq
    exact hEq.trans hlast
  have hsrc : (stdSimplex.asOrderHom σ) 0 = 1 := by
    have hg' : (SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) v0.{u} = v1.{u} := by
      simpa [σ] using hsrc_app
    have h0 := congrArg (fun u : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ u 0) hg'
    have hv0 : (v0.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 :=
      stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)
    have hv1 : (v1.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1 :=
      stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)
    change (stdSimplex.asOrderHom σ) ((v0.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0) =
      (v1.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0 at h0
    rw [hv0, hv1] at h0
    exact h0
  have htgt : (stdSimplex.asOrderHom σ) 1 = 0 := by
    have hg' : (SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) v1.{u} = v0.{u} := by
      simpa [σ] using htgt_app
    have h1 := congrArg (fun u : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ u 0) hg'
    have hv0 : (v0.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 :=
      stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)
    have hv1 : (v1.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1 :=
      stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)
    change (stdSimplex.asOrderHom σ) ((v1.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0) =
      (v0.{u} : (Δ[1] : SSet.{u}) _⦋0⦌) 0 at h1
    rw [hv0, hv1] at h1
    exact h1
  rw [hsrc, htgt] at h01
  exact absurd h01 (by decide)

/-- Positive witness (Notation 5.5.6.2): the nerve-adjunction unit
`τ≤0 Δ[1] ⟶ nerve (discreteObjectsCategory Δ[1])` is a categorical equivalence. -/
theorem nerveUnit_truncatedObjects_stdSimplex_one :
    SimplicialMap.IsCategoricalEquivalence
      (nerveAdjunction.unit.app (truncatedObjects 0 (Δ[1] : SSet.{u}) : SSet.{u})) :=
  isCategoricalEquivalence_truncatedObjects_zero_nerveUnit (Δ[1] : SSet.{u})

/-- The identity `𝟙 : Δ[1] ⟶ Δ[1]` is a coCartesian fibration. -/
private theorem isCocartesianFibration_id_stdSimplex_one :
    IsCocartesianFibration (𝟙 (Δ[1] : SSet.{u})) := by
  change IsCartesianFibration (SSet.opFunctor.map (𝟙 (Δ[1] : SSet.{u})))
  rw [SSet.opFunctor.map_id]
  exact isCartesianFibration_of_isIso (𝟙 (Δ[1] : SSet.{u}).op)

/-- Every edge of `Δ[1]` is `𝟙`-Cartesian. -/
private theorem isCartesianEdge_id_stdSimplex_one :
    IsCartesianEdge (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) :=
  isCartesianEdge_of_isIso (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))

/-- Positive witness (Remark 5.5.6.7): in the identity correspondence `𝟙 : Δ[1] ⟶ Δ[1]`,
`1 ∈ M₁` is `(-2)`-truncated in the strict fiber `M₁ ≅ Δ[0]`. -/
private theorem isTruncatedObject_v1_in_fiber :
    IsTruncatedObject (-2)
      (strictFiberVertex (𝟙 (Δ[1] : SSet.{u})) v1.{u} rfl) := by
  let p : (Δ[1] : SSet.{u}) ⟶ Δ[1] := 𝟙 (Δ[1] : SSet.{u})
  let c1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const v1.{u}
  let hIso : pullback p c1 ≅ (Δ[0] : SSet.{u}) := asIso (pullback.snd p c1)
  have : InnerFibration (pullback.snd p c1) :=
    (SSet.innerFibration_iff _).2 (MorphismProperty.of_isIso (P := SSet.innerFibrations) (pullback.snd p c1))
  have : (pullback p c1).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p c1)
  have hce : categoricalEquivalences hIso.hom :=
    MorphismProperty.of_isIso (P := categoricalEquivalences) hIso.hom
  rw [← isTruncatedObject_iff_of_categoricalEquivalence hce]
  intro d
  have hle : stdSimplex.obj₀Equiv d ≤ stdSimplex.obj₀Equiv (hIso.hom.app (op ⦋0⦌)
      (strictFiberVertex p v1.{u} rfl)) := by omega
  have hT : IsTerminal (rightMappingSpace (C := (Δ[0] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv d))
      (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv
        (hIso.hom.app (op ⦋0⦌) (strictFiberVertex p v1.{u} rfl))))) :=
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex hle).ofIso
      (rightMappingSpaceIso _ _).symm
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hT
  exact isHomotopyTruncated_of_isTerminal hT (-2)

/-- Positive witness (Remark 5.5.6.7, source fiber): the Cartesian edge `𝟙 : Δ[1] ⟶ Δ[1]`
pulls back `(-2)`-truncatedness of `1 ∈ M₁` to `(-2)`-truncatedness of `0 ∈ M₀`. -/
theorem remark_5_5_6_7_sourceFiber :
    IsTruncatedObject (-2)
      (strictFiberVertex (𝟙 (Δ[1] : SSet.{u})) v0.{u} rfl) := by
  let p : (Δ[1] : SSet.{u}) ⟶ Δ[1] := 𝟙 (Δ[1] : SSet.{u})
  have h0 : (p ≫ p).app (op ⦋0⦌) v0.{u} = v0.{u} := by simp [p]
  have h1 : (p ≫ p).app (op ⦋0⦌) v1.{u} = v1.{u} := by simp [p]
  simpa [p] using
    isCocartesianFibration_id_stdSimplex_one.isTruncatedObject_in_sourceFiber_of_cartesianEdge
      isCartesianEdge_id_stdSimplex_one h0 h1 isTruncatedObject_v1_in_fiber

/-- Positive witness (Remark 5.5.6.7, total space for `k ≥ -1`): the same Cartesian edge shows
`0 ∈ Δ[1]` is `(-1)`-truncated in the total space `Δ[1]`. -/
theorem remark_5_5_6_7_total_neg_one : IsTruncatedObject (-1) (v0.{u}) := by
  let p : (Δ[1] : SSet.{u}) ⟶ Δ[1] := 𝟙 (Δ[1] : SSet.{u})
  let c1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const v1.{u}
  have : InnerFibration (pullback.snd p c1) :=
    (SSet.innerFibration_iff _).2 (MorphismProperty.of_isIso (P := SSet.innerFibrations) (pullback.snd p c1))
  have : (pullback p c1).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p c1)
  have h0 : (p ≫ p).app (op ⦋0⦌) v0.{u} = v0.{u} := by simp [p]
  have h1 : (p ≫ p).app (op ⦋0⦌) v1.{u} = v1.{u} := by simp [p]
  simpa [p] using
    isCocartesianFibration_id_stdSimplex_one.isTruncatedObject_in_total_of_cartesianEdge
      (le_refl (-1 : ℤ)) isCartesianEdge_id_stdSimplex_one h0 h1
      (isTruncatedObject_v1_in_fiber.mono (by omega))

/-- Positive witness (Lemma 5.5.6.3): because `0 ∈ Δ[1]` is `(-1)`-truncated, every boundary map
`∂Δ[m + 1] ⟶ Δ[1]` sending the last vertex to `0` extends to `Δ[m + 1]` for all `m + 1 ≥ 2`. -/
theorem lemma_5_5_6_3_v0 {m : ℕ} (hm : (2 : ℤ) ≤ ((m + 1 : ℕ) : ℤ))
    (u : (∂Δ[m + 1] : SSet.{u}) ⟶ Δ[1])
    (hu : u.app (op ⦋0⦌) (boundaryLastVertex m) = v0.{u}) :
    ∃ g : (Δ[m + 1] : SSet.{u}) ⟶ Δ[1], (boundary (m + 1)).ι ≫ g = u :=
  (isTruncatedObject_iff_exists_boundary_extension (k := -1) (c := v0.{u})).1
    remark_5_5_6_7_total_neg_one m (by omega) u hu

/-- Negative control (Remark 5.5.6.7 at `k = -2`): although `0` is `(-2)`-truncated in the source
fiber `M₀` (`remark_5_5_6_7_sourceFiber`), `0` is **not** `(-2)`-truncated in the total space
`M = Δ[1]`. -/
theorem remark_5_5_6_7_neg_two_obstruction :
    IsTruncatedObject (-2)
      (strictFiberVertex (𝟙 (Δ[1] : SSet.{u})) v0.{u} rfl) ∧
      ¬ IsTruncatedObject (-2) (v0.{u}) :=
  ⟨remark_5_5_6_7_sourceFiber, not_isTruncatedObject_neg_two_v0⟩

end

end TruncatedObjectsExamples
