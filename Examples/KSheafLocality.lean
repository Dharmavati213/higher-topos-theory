module

import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.KSheafLocality

/-!
# Examples for K-sheaves and locality under open coverings (HTT Definition 7.3.4.1 & Lemma 7.3.4.8)

Concrete non-degenerate witnesses and a negative control on the discrete two-point space `Bool`
covered by the two-set open cover `W = {{false}, {true}}` (which omits `Set.univ`, so
`K_W(Bool) ⊊ K(Bool)`):

1. **Positive witness (`boolKSheaf`):** the contravariant inclusion
   `N(K(Bool))ᵒᵖ ⟶ N((Set Bool)ᵒᵈ)` sending `K ↦ toDual K`. It takes four pairwise distinct values
   (`∅`, `{false}`, `{true}`, `Set.univ`), satisfies all three axioms of `IsKSheaf`, and therefore
   is a pointwise right Kan extension of its restriction to `N(K_W(Bool))ᵒᵖ` by
   `isPointwiseRightKan_of_isKSheaf` (HTT Lemma 7.3.4.8).
2. **Negative control (`boolNonKSheaf`):** the contravariant functor
   `N(K(Bool))ᵒᵖ ⟶ N((Set (Fin 3))ᵒᵈ)` sending `∅ ↦ toDual ∅`, `{false} ↦ toDual {0}`,
   `{true} ↦ toDual {1}`, and `Set.univ ↦ toDual {0, 1, 2}`. It satisfies axioms `(1)` (final
   value on `∅`) and `(3)` (colimit on `WayAboveSubposet K`), fails axiom `(2)` on `{false}` and
   `{true}`, and fails `IsPointwiseRightKan (coveredCompactProperty W)` at `Set.univ` because
   `toDual {0, 1}` is a strictly tighter cone over `K_W(Bool)`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.KSheafLocality
open scoped Simplicial

namespace Examples.KSheafLocality

noncomputable section

/-- The two-set open cover `W = {{false}, {true}}` of the discrete space `Bool`. -/
def boolCover : Set (Set Bool) :=
  {{false}, {true}}

theorem boolCover_isOpen : ∀ U ∈ boolCover, IsOpen U :=
  fun _ _ ↦ isOpen_discrete _

theorem boolCover_sUnion : ⋃₀ boolCover = Set.univ := by
  ext b
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true, boolCover, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases b
  · exact ⟨{false}, Or.inl rfl, rfl⟩
  · exact ⟨{true}, Or.inr rfl, rfl⟩

/-- Compact subsets of `Bool`. -/
def falseCompact : CompactSubsets Bool := ⟨{false}, isCompact_singleton⟩
def trueCompact : CompactSubsets Bool := ⟨{true}, isCompact_singleton⟩
def univCompact : CompactSubsets Bool := ⟨Set.univ, isCompact_univ⟩

/-- Non-degeneracy of the cover: `Set.univ` does not lie in `K_W(Bool)`. -/
theorem not_covered_univCompact :
    ¬ coveredCompactProperty boolCover (SSet.HomotopyCategory.mk (compactVertex univCompact)) := by
  rw [coveredCompactProperty_compactVertex_iff]
  rintro ⟨U, rfl | rfl, hSub⟩
  · have : true ∈ ({false} : Set Bool) := hSub (Set.mem_univ true)
    simp at this
  · have : false ∈ ({true} : Set Bool) := hSub (Set.mem_univ false)
    simp at this

/-! ### Helper: contravariant poset presheaves into `nerve Uᵒᵈ` -/

private def posetPresheaf {U : Type} [PartialOrder U]
    (Φ : CompactSubsets Bool → U) (hΦ : Monotone Φ) :
    (nerve (CompactSubsets Bool)).op ⟶ nerve Uᵒᵈ :=
  (HigherToposTheory.nerveOpIso (CompactSubsets Bool)).inv ≫
    nerveMap
      { obj := fun K ↦ OrderDual.toDual (Φ K.unop)
        map := fun f ↦ homOfLE (show OrderDual.toDual (Φ _) ≤ OrderDual.toDual (Φ _) from
          hΦ (leOfHom f.unop)) }

private theorem posetPresheaf_compactVertex {U : Type} [PartialOrder U]
    (Φ : CompactSubsets Bool → U) (hΦ : Monotone Φ) (K : CompactSubsets Bool) :
    nerveEquiv ((posetPresheaf Φ hΦ).app (op ⦋0⦌) (compactVertex K)) =
      OrderDual.toDual (Φ K) := by
  have hInv :
      (HigherToposTheory.nerveOpIso (CompactSubsets Bool)).inv.app (op ⦋0⦌) (compactVertex K) =
        HigherToposTheory.nerveVertex (op K) := by
    have hHom : (HigherToposTheory.nerveOpIso (CompactSubsets Bool)).hom.app (op ⦋0⦌)
        (HigherToposTheory.nerveVertex (op K)) = compactVertex K := by
      apply SSet.opObjEquiv.injective
      apply ComposableArrows.ext₀
      exact HigherToposTheory.nerveOpIso_hom_app_obj (CompactSubsets Bool)
        (HigherToposTheory.nerveVertex (op K)) 0
    rw [← hHom]
    exact Iso.hom_inv_id_app_apply (HigherToposTheory.nerveOpIso (CompactSubsets Bool))
      (op ⦋0⦌) (HigherToposTheory.nerveVertex (op K))
  dsimp only [posetPresheaf]
  rw [NatTrans.comp_app, types_comp_apply, hInv]
  rfl

private theorem posetPresheaf_axiom3 {U : Type} [PartialOrder U]
    (Φ : CompactSubsets Bool → U) (hΦ : Monotone Φ) (K : CompactSubsets Bool) :
    HigherToposTheory.IsColimitDiagram (wayAboveCocone K ≫ posetPresheaf Φ hΦ) := by
  rw [HigherToposTheory.isColimitDiagram_nerve_iff]
  have hApex : HigherToposTheory.rightConeApex (wayAboveCocone K ≫ posetPresheaf Φ hΦ) =
      OrderDual.toDual (Φ K) := by
    dsimp only [HigherToposTheory.rightConeApex]
    have hInr := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (· ≫ posetPresheaf Φ hΦ) (wayAboveCocone_inr K)) (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    have hEq :
        (wayAboveCocone K ≫ posetPresheaf Φ hΦ).app (op ⦋0⦌)
            ((simplicialJoinInr (nerve (WayAboveSubposet K)).op (Δ[0] : SSet.{0})).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm 0)) =
          (posetPresheaf Φ hΦ).app (op ⦋0⦌) (compactVertex K) := by
      change (simplicialJoinInr _ _ ≫ wayAboveCocone K ≫ posetPresheaf Φ hΦ).app (op ⦋0⦌) _ = _
      rw [← Category.assoc]
      refine hInr.trans ?_
      rw [SSet.const_comp]
      simp only [SSet.const_app,
        show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.Hom.ext_zero_left _ _ rfl,
        op_id, Functor.map_id_apply]
      rfl
    rw [hEq]
    exact posetPresheaf_compactVertex Φ hΦ K
  rw [hApex]
  have hSelf : WayBelow K.1 K.1 := ⟨K.1, isOpen_discrete K.1, le_rfl, le_rfl⟩
  let Kself : WayAboveSubposet K := ⟨K, hSelf⟩
  have hEval (k : (nerve (WayAboveSubposet K)).op _⦋0⦌) :
      HigherToposTheory.posetNerveEval
          (simplicialJoinInl (nerve (WayAboveSubposet K)).op (Δ[0] : SSet.{0}) ≫
            wayAboveCocone K ≫ posetPresheaf Φ hΦ) k =
        OrderDual.toDual (Φ ((SSet.opObjEquiv k).obj 0).1) := by
    let w : WayAboveSubposet K := (SSet.opObjEquiv k).obj 0
    have hk : k = SSet.opObjEquiv.symm (HigherToposTheory.nerveVertex w) := by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact ComposableArrows.ext₀ rfl
    dsimp only [HigherToposTheory.posetNerveEval]
    have hInl := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (· ≫ posetPresheaf Φ hΦ) (wayAboveCocone_inl K)) (op ⦋0⦌)) k
    rw [← Category.assoc, hInl, hk]
    have hMap :
        (SSet.opFunctor.map (nerveMap (Monotone.functor (f := (Subtype.val :
            WayAboveSubposet K → CompactSubsets Bool)) fun _ _ h ↦ h))).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm (HigherToposTheory.nerveVertex w)) = compactVertex w.1 := rfl
    rw [NatTrans.comp_app, types_comp_apply, hMap]
    exact posetPresheaf_compactVertex Φ hΦ w.1
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [hEval k]
    exact hΦ (wayBelow_subset ((SSet.opObjEquiv k).obj 0).2)
  · intro u hu
    have hMem : OrderDual.toDual (Φ K) ∈
        Set.range (HigherToposTheory.posetNerveEval
          (simplicialJoinInl (nerve (WayAboveSubposet K)).op
            (Δ[0] : SSet.{0}) ≫ wayAboveCocone K ≫ posetPresheaf Φ hΦ)) := by
      refine ⟨SSet.opObjEquiv.symm (HigherToposTheory.nerveVertex Kself), ?_⟩
      rw [hEval]
      simp only [Equiv.apply_symm_apply]
      rfl
    exact hu hMem

/-! ### 1. Non-degenerate positive witness (HTT Definition 7.3.4.1 & Lemma 7.3.4.8) -/

private theorem boolKSheaf_mono : Monotone (fun K : CompactSubsets Bool ↦ K.1) :=
  fun _ _ h ↦ h

/-- The canonical non-degenerate `K`-sheaf `N(K(Bool))ᵒᵖ ⟶ N((Set Bool)ᵒᵈ)` sending
`K ↦ toDual K`. -/
def boolKSheaf : (nerve (CompactSubsets Bool)).op ⟶ nerve (Set Bool)ᵒᵈ :=
  posetPresheaf (fun K ↦ K.1) boolKSheaf_mono

/-- Non-degeneracy: `boolKSheaf` is injective on vertices (so its four values on `∅`, `{false}`,
`{true}`, and `Set.univ` are pairwise distinct). -/
theorem boolKSheaf_nondegenerate :
    Function.Injective (fun K : CompactSubsets Bool ↦ boolKSheaf.app (op ⦋0⦌) (compactVertex K)) := by
  intro K₁ K₂ h
  have h' := congrArg nerveEquiv h
  dsimp only [boolKSheaf] at h'
  rw [posetPresheaf_compactVertex (fun K ↦ K.1) boolKSheaf_mono,
    posetPresheaf_compactVertex (fun K ↦ K.1) boolKSheaf_mono] at h'
  exact Subtype.ext (OrderDual.toDual.injective h')

/-- `boolKSheaf` satisfies all three axioms of **HTT Definition 7.3.4.1**. -/
theorem isKSheaf_boolKSheaf : IsKSheaf boolKSheaf := by
  rw [isKSheaf_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hEmpty : boolKSheaf.app (op ⦋0⦌) (compactVertex emptyCompact) =
        nerveEquiv.symm (OrderDual.toDual (∅ : Set Bool)) := by
      apply nerveEquiv.injective
      dsimp only [boolKSheaf]
      exact (posetPresheaf_compactVertex _ _ emptyCompact).trans
        (nerveEquiv.apply_symm_apply _).symm
    rw [hEmpty, HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal]
    exact ⟨Limits.IsTerminal.ofUniqueHom
      (fun S ↦ homOfLE (show OrderDual.ofDual (OrderDual.toDual (∅ : Set Bool)) ⊆
        OrderDual.ofDual S from Set.empty_subset _))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
  · intro K K'
    rw [HigherToposTheory.isPullbackSquare_nerve_iff]
    have h00 : HigherToposTheory.squareCorner (compactSquare K K' ≫ boolKSheaf) 0 0 =
        OrderDual.toDual (K.1 ∪ K'.1) := by
      change nerveEquiv (boolKSheaf.app (op ⦋0⦌)
        ((compactSquare K K').app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0))) = _
      rw [compactSquare_zero_zero]
      exact posetPresheaf_compactVertex _ _ (unionCompact K K')
    have h10 : HigherToposTheory.squareCorner (compactSquare K K' ≫ boolKSheaf) 1 0 =
        OrderDual.toDual K.1 := by
      change nerveEquiv (boolKSheaf.app (op ⦋0⦌)
        ((compactSquare K K').app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 0))) = _
      rw [compactSquare_one_zero]
      exact posetPresheaf_compactVertex _ _ K
    have h01 : HigherToposTheory.squareCorner (compactSquare K K' ≫ boolKSheaf) 0 1 =
        OrderDual.toDual K'.1 := by
      change nerveEquiv (boolKSheaf.app (op ⦋0⦌)
        ((compactSquare K K').app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1))) = _
      rw [compactSquare_zero_one]
      exact posetPresheaf_compactVertex _ _ K'
    rw [h00, h10, h01]
    refine ⟨?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    · intro S hS
      exact Set.union_subset (hS (Or.inl rfl)) (hS (Or.inr rfl))
  · intro K
    exact posetPresheaf_axiom3 _ _ K

/-- **HTT Lemma 7.3.4.8** applied to `boolKSheaf` and the nontrivial cover `boolCover`. -/
theorem isPointwiseRightKan_boolKSheaf :
    HigherToposTheory.IsPointwiseRightKan (coveredCompactProperty boolCover) boolKSheaf :=
  isPointwiseRightKan_of_isKSheaf boolCover boolCover_isOpen boolCover_sUnion
    boolKSheaf isKSheaf_boolKSheaf

/-! ### 2. Negative control: axiom (2) is essential -/

/-- Monotone map `K(Bool) → Set (Fin 3)` sending `∅ ↦ ∅`, `{false} ↦ {0}`, `{true} ↦ {1}`,
`Set.univ ↦ {0, 1, 2}`. -/
def badSet (K : CompactSubsets Bool) : Set (Fin 3) :=
  { x | (x = 0 ∧ false ∈ K.1) ∨ (x = 1 ∧ true ∈ K.1) ∨ (x = 2 ∧ false ∈ K.1 ∧ true ∈ K.1) }

theorem badSet_mono : Monotone badSet := by
  intro K₁ K₂ h x hx
  rcases hx with ⟨rfl, hf⟩ | ⟨rfl, ht⟩ | ⟨rfl, hf, ht⟩
  · exact Or.inl ⟨rfl, h hf⟩
  · exact Or.inr (Or.inl ⟨rfl, h ht⟩)
  · exact Or.inr (Or.inr ⟨rfl, h hf, h ht⟩)

/-- Negative-control presheaf `N(K(Bool))ᵒᵖ ⟶ N((Set (Fin 3))ᵒᵈ)` that satisfies axioms `(1)` and
`(3)` of `IsKSheaf`, fails axiom `(2)` on `{false}, {true}`, and fails `IsPointwiseRightKan` for
`boolCover`. -/
def boolNonKSheaf : (nerve (CompactSubsets Bool)).op ⟶ nerve (Set (Fin 3))ᵒᵈ :=
  posetPresheaf badSet badSet_mono

theorem boolNonKSheaf_axiom1 :
    LeanFormalizations.Quasicategories.IsFinal (nerve (Set (Fin 3))ᵒᵈ)
      (boolNonKSheaf.app (op ⦋0⦌) (compactVertex emptyCompact)) := by
  have hEmpty : boolNonKSheaf.app (op ⦋0⦌) (compactVertex emptyCompact) =
      nerveEquiv.symm (OrderDual.toDual (∅ : Set (Fin 3))) := by
    apply nerveEquiv.injective
    dsimp only [boolNonKSheaf]
    rw [posetPresheaf_compactVertex, Equiv.apply_symm_apply]
    have : badSet emptyCompact = ∅ := by
      ext x
      simp [badSet, emptyCompact]
    rw [this]
  rw [hEmpty, HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal]
  exact ⟨Limits.IsTerminal.ofUniqueHom
    (fun S ↦ homOfLE (show OrderDual.ofDual (OrderDual.toDual (∅ : Set (Fin 3))) ⊆
      OrderDual.ofDual S from Set.empty_subset _))
    (fun _ _ ↦ Subsingleton.elim _ _)⟩

theorem boolNonKSheaf_axiom3 (K : CompactSubsets Bool) :
    HigherToposTheory.IsColimitDiagram (wayAboveCocone K ≫ boolNonKSheaf) :=
  posetPresheaf_axiom3 badSet badSet_mono K

theorem not_isPullbackSquare_boolNonKSheaf :
    ¬ HigherToposTheory.IsPullbackSquare (compactSquare falseCompact trueCompact ≫ boolNonKSheaf) := by
  rw [HigherToposTheory.isPullbackSquare_nerve_iff]
  intro hGLB
  have h00 : HigherToposTheory.squareCorner
        (compactSquare falseCompact trueCompact ≫ boolNonKSheaf) 0 0 =
      OrderDual.toDual ({0, 1, 2} : Set (Fin 3)) := by
    change nerveEquiv (boolNonKSheaf.app (op ⦋0⦌)
      ((compactSquare falseCompact trueCompact).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0))) = _
    rw [compactSquare_zero_zero]
    dsimp only [boolNonKSheaf]
    rw [posetPresheaf_compactVertex]
    congr 1
    ext x
    simp only [badSet, unionCompact, falseCompact, trueCompact, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases x <;> decide
  have h10 : HigherToposTheory.squareCorner
        (compactSquare falseCompact trueCompact ≫ boolNonKSheaf) 1 0 =
      OrderDual.toDual ({0} : Set (Fin 3)) := by
    change nerveEquiv (boolNonKSheaf.app (op ⦋0⦌)
      ((compactSquare falseCompact trueCompact).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 0))) = _
    rw [compactSquare_one_zero]
    dsimp only [boolNonKSheaf]
    rw [posetPresheaf_compactVertex]
    congr 1
    ext x
    simp only [badSet, falseCompact, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have h01 : HigherToposTheory.squareCorner
        (compactSquare falseCompact trueCompact ≫ boolNonKSheaf) 0 1 =
      OrderDual.toDual ({1} : Set (Fin 3)) := by
    change nerveEquiv (boolNonKSheaf.app (op ⦋0⦌)
      ((compactSquare falseCompact trueCompact).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1))) = _
    rw [compactSquare_zero_one]
    dsimp only [boolNonKSheaf]
    rw [posetPresheaf_compactVertex]
    congr 1
    ext x
    simp only [badSet, trueCompact, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x <;> decide
  rw [h00, h10, h01] at hGLB
  have hLB : OrderDual.toDual ({0, 1} : Set (Fin 3)) ∈
      lowerBounds ({OrderDual.toDual ({0} : Set (Fin 3)),
        OrderDual.toDual ({1} : Set (Fin 3))} : Set (Set (Fin 3))ᵒᵈ) := by
    rintro _ (rfl | rfl)
    · exact Set.singleton_subset_iff.2 (Or.inl rfl)
    · exact Set.singleton_subset_iff.2 (Or.inr rfl)
  have hSub : ({0, 1, 2} : Set (Fin 3)) ⊆ ({0, 1} : Set (Fin 3)) := hGLB.2 hLB
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hSub (Or.inr (Or.inr rfl))
  simp at h2

theorem not_isKSheaf_boolNonKSheaf : ¬ IsKSheaf boolNonKSheaf :=
  fun h ↦ not_isPullbackSquare_boolNonKSheaf (h.2.1 falseCompact trueCompact)

theorem not_isPointwiseRightKan_boolNonKSheaf :
    ¬ HigherToposTheory.IsPointwiseRightKan (coveredCompactProperty boolCover) boolNonKSheaf := by
  intro hKan
  have hLim := hKan (compactVertex univCompact)
  rw [HigherToposTheory.isLimitDiagram_nerve_iff] at hLim
  have hApex :
      HigherToposTheory.leftConeApex
          (HigherToposTheory.PointwiseKanExtension.inducedRightCommaCone
            (coveredCompactProperty boolCover) boolNonKSheaf (compactVertex univCompact)) =
        OrderDual.toDual ({0, 1, 2} : Set (Fin 3)) := by
    dsimp only [HigherToposTheory.leftConeApex,
      HigherToposTheory.PointwiseKanExtension.inducedRightCommaCone]
    have hInl := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (· ≫ boolNonKSheaf)
          (HigherToposTheory.PointwiseKanExtension.coLinkEvaluation_inl
            (HigherToposTheory.fullSubcategory (nerve (CompactSubsets Bool)).op
              (coveredCompactProperty boolCover)).ι
            (SSet.yonedaEquiv.symm (compactVertex univCompact))))
        (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    have hEq :
        (HigherToposTheory.PointwiseKanExtension.inducedRightCommaCone
            (coveredCompactProperty boolCover) boolNonKSheaf (compactVertex univCompact)).app
            (op ⦋0⦌)
            ((simplicialJoinInl (Δ[0] : SSet.{0}) _).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm 0)) =
          boolNonKSheaf.app (op ⦋0⦌) (compactVertex univCompact) := by
      change (simplicialJoinInl (Δ[0] : SSet.{0}) _ ≫
        HigherToposTheory.PointwiseKanExtension.coLinkEvaluation
          (HigherToposTheory.fullSubcategory (nerve (CompactSubsets Bool)).op
            (coveredCompactProperty boolCover)).ι
          (SSet.yonedaEquiv.symm (compactVertex univCompact)) ≫
        boolNonKSheaf).app (op ⦋0⦌) _ = _
      rw [← Category.assoc, hInl, NatTrans.comp_app, types_comp_apply]
      congr 1
    dsimp only [HigherToposTheory.PointwiseKanExtension.inducedRightCommaCone] at hEq
    rw [hEq]
    dsimp only [boolNonKSheaf]
    rw [posetPresheaf_compactVertex]
    congr 1
    ext x
    simp only [badSet, univCompact, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, and_true]
  rw [hApex] at hLim
  have hLB : OrderDual.toDual ({0, 1} : Set (Fin 3)) ∈
      lowerBounds (Set.range (HigherToposTheory.posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫
        HigherToposTheory.PointwiseKanExtension.inducedRightCommaCone
          (coveredCompactProperty boolCover) boolNonKSheaf (compactVertex univCompact)))) := by
    rintro _ ⟨k, rfl⟩
    dsimp only [HigherToposTheory.posetNerveEval,
      HigherToposTheory.PointwiseKanExtension.inducedRightCommaCone]
    have hInr := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (· ≫ boolNonKSheaf)
          (HigherToposTheory.PointwiseKanExtension.coLinkEvaluation_inr
            (HigherToposTheory.fullSubcategory (nerve (CompactSubsets Bool)).op
              (coveredCompactProperty boolCover)).ι
            (SSet.yonedaEquiv.symm (compactVertex univCompact))))
        (op ⦋0⦌))
      k
    rw [← Category.assoc, hInr]
    let y := (HigherToposTheory.PointwiseKanExtension.coLinkProjection
      (HigherToposTheory.fullSubcategory (nerve (CompactSubsets Bool)).op
        (coveredCompactProperty boolCover)).ι
      (SSet.yonedaEquiv.symm (compactVertex univCompact))).app (op ⦋0⦌) k
    have hyCov : coveredCompactProperty boolCover (SSet.HomotopyCategory.mk y.1) :=
      y.2 (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
    let K : CompactSubsets Bool := (SSet.opObjEquiv y.1).obj 0
    have hyEq : y.1 = compactVertex K := by
      apply SSet.opObjEquiv.injective
      dsimp only [compactVertex]
      rw [Equiv.apply_symm_apply]
      exact ComposableArrows.ext₀ rfl
    have hKcov : ∃ U ∈ boolCover, K.1 ⊆ U := by
      rw [← coveredCompactProperty_compactVertex_iff, ← hyEq]
      exact hyCov
    have hEvalY :
        nerveEquiv
            (((HigherToposTheory.PointwiseKanExtension.coLinkProjection _ _ ≫
              (HigherToposTheory.fullSubcategory _ _).ι) ≫ boolNonKSheaf).app (op ⦋0⦌) k) =
          OrderDual.toDual (badSet K) := by
      rw [Category.assoc, NatTrans.comp_app, types_comp_apply]
      change nerveEquiv (boolNonKSheaf.app (op ⦋0⦌) y.1) = _
      rw [hyEq]
      exact posetPresheaf_compactVertex badSet badSet_mono K
    rw [hEvalY]
    show badSet K ⊆ ({0, 1} : Set (Fin 3))
    have hNotBoth : ¬ (false ∈ K.1 ∧ true ∈ K.1) := by
      rcases hKcov with ⟨U, rfl | rfl, hSub⟩
      · rintro ⟨_, ht⟩
        have : true ∈ ({false} : Set Bool) := hSub ht
        simp at this
      · rintro ⟨hf, _⟩
        have : false ∈ ({true} : Set Bool) := hSub hf
        simp at this
    rintro x (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hf, ht⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ⟨hf, ht⟩ hNotBoth
  have hSub : ({0, 1, 2} : Set (Fin 3)) ⊆ ({0, 1} : Set (Fin 3)) := hLim.2 hLB
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hSub (Or.inr (Or.inr rfl))
  simp at h2

end

end Examples.KSheafLocality
