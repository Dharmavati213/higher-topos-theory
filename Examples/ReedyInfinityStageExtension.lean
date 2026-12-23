module

import HigherToposTheory.Chapter1.ReedyOpposite
import HigherToposTheory.Chapter1.ReedySimplexCategory
import HigherToposTheory.Chapter5.ReedyInfinityLatching
import HigherToposTheory.Chapter5.ReedyInfinityStageExtension
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import Mathlib.CategoryTheory.SingleObj

/-!
# Simplicial objects of an ∞-category up to a finite degree

The opposite of the simplex category has the good filtration by degree. The distinguished
endomorphisms of each object are identities, so the corrected HTT Remark A.2.9.16 applies. A
simplicial object up to degree `n` of an ∞-category is a simplicial object up to degree `n - 1`
with a factorization of the canonical edge from its `n`-th latching object to its `n`-th matching
object.

The hypothesis on endomorphisms cannot be dropped. For the additive monoid of natural numbers as a
category with one object, with every map on the left and the identity on the right, restriction to
the join is not a categorical equivalence: the diagrams with the value `1` and with the value `0`
on the generator have the same restriction.
-/

namespace HigherToposTheory.Examples.ReedyInfinityStageExtension

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Opposite
open HigherToposTheory ReedyCategory
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

noncomputable section

section SimplicialObjects

private abbrev R : ReedyCategory SimplexCategoryᵒᵖ := simplexReedyCategory.op

private theorem nat_lt_omega0 (n : ℕ) : (n : Ordinal) < Ordinal.omega0 :=
  Ordinal.lt_omega0.2 ⟨n, rfl⟩

/-- The filtration of the opposite simplex category by degree. -/
private def degreeFiltration : GoodFiltration R where
  length := Ordinal.omega0
  stage :=
    { toFun := fun n ↦ ⟨(n.unop.len : Ordinal), nat_lt_omega0 n.unop.len⟩
      invFun := fun β ↦ op ⦋(Ordinal.lt_omega0.1 β.property).choose⦌
      left_inv := fun n ↦ by
        exact congrArg op (SimplexCategory.ext
          (Nat.cast_injective (Ordinal.lt_omega0.1 (nat_lt_omega0 n.unop.len)).choose_spec.symm))
      right_inv := fun β ↦ by
        apply Subtype.ext
        exact (Ordinal.lt_omega0.1 β.property).choose_spec.symm }
  strictMono := by
    intro a b h
    have hlt : a.unop.len < b.unop.len := by
      induction h with
      | single step =>
        exact SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 step)
      | tail _ step ih =>
        exact ih.trans
          (SimplexCategory.reedyStructure.deg_lt_of_reedyStep (reedyStep_op_iff.1 step))
    exact Nat.cast_lt.mpr hlt

/-- The stage that adjoins the simplices of degree `n`. -/
private abbrev degreeStage (n : ℕ) : Set.Iio degreeFiltration.length := ⟨n, nat_lt_omega0 n⟩

private theorem adjoined_degreeStage (n : ℕ) :
    degreeFiltration.adjoined (degreeStage n) = op ⦋n⦌ :=
  degreeFiltration.stage.symm_apply_eq.2 rfl

/-- The two subcategories at this stage consist of the degrees less than `n` and at most `n`. -/
private theorem earlier_and_atStage_iff (n : ℕ) (a : SimplexCategoryᵒᵖ) :
    (degreeFiltration.earlier (degreeStage n) a ↔ a.unop.len < n) ∧
      (degreeFiltration.atStage (degreeStage n) a ↔ a.unop.len ≤ n) :=
  ⟨Nat.cast_lt, Nat.cast_le⟩

private theorem left_endomorphism {a : SimplexCategory} (f : a ⟶ a)
    (hf : simplexReedyCategory.left f) : f = 𝟙 a := by
  obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₁_of_eq hf rfl
  rfl

private theorem right_endomorphism {a : SimplexCategory} (f : a ⟶ a)
    (hf : simplexReedyCategory.right f) : f = 𝟙 a := by
  obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₂_of_eq hf rfl
  rfl

private theorem distinguished_endomorphism (n : ℕ) (g : degreeFiltration.Endo (degreeStage n))
    (hg : R.left g ∨ R.right g) : g = 𝟙 _ :=
  Quiver.Hom.unop_inj (hg.elim (right_endomorphism g.unop) (left_endomorphism g.unop))

/-- Let `X` be a simplicial object up to degree `n - 1` of an ∞-category, `ℓ` a colimit cone
of `X` over the slice whose restriction to the latching index is a colimit cone, and `m` a cone
whose restriction to the matching index is a limit cone. The factorizations `L ⟶ c ⟶ M` of the
canonical edge are categorically equivalent to the extensions of `X` to degree `n`, and the
extension that corresponds to `L ⟶ c ⟶ M` restricts to `X` and has the value `c` in degree `n`. -/
theorem exists_equivalence_factorizations_extensions {C : SSet.{0}} [C.Quasicategory] (n : ℕ)
    (X : nerve (degreeFiltration.Lower (degreeStage n)) ⟶ C)
    (ℓ : simplicialJoin (degreeFiltration.incomingNerve (degreeStage n)) (Δ[0] : SSet.{0}) ⟶ C)
    (hℓ : simplicialJoinInl _ _ ≫ ℓ =
      nerveMap (degreeFiltration.incomingMid (degreeStage n)) ≫ X)
    (cℓ : IsColimitDiagram (simplicialJoinBifunctor.map
      (nerveMap (degreeFiltration.latchingToIncoming (degreeStage n)) ×ₘ
        𝟙 (Δ[0] : SSet.{0})) ≫ ℓ))
    (m : simplicialJoin (Δ[0] : SSet.{0}) (degreeFiltration.outgoingNerve (degreeStage n)) ⟶ C)
    (hm : simplicialJoinInr _ _ ≫ m =
      nerveMap (degreeFiltration.outgoingMid (degreeStage n)) ≫ X)
    (cm : IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ
      nerveMap (degreeFiltration.matchingToOutgoing (degreeStage n))) ≫ m)) :
    ∃ Z, IsLatchingMatchingDiagram (degreeFiltration.lowerJoinMap (degreeStage n) ≫ X) ℓ m Z ∧
      ∃ Φ : twoSidedSlice (latchingMatchingEdge Z) ⟶
          degreeFiltration.stageExtensions (degreeStage n) X,
        categoricalEquivalences Φ ∧
          ∀ c : (Δ[0] : SSet.{0}) ⟶ twoSidedSlice (latchingMatchingEdge Z),
            ∃ Y : nerve (degreeFiltration.Stage (degreeStage n)) ⟶ C,
              (diagramExtensionsVertexEquiv _ X (yonedaEquiv (c ≫ Φ))).val = Y ∧
              nerveMap (degreeFiltration.lowerToStage (degreeStage n)) ≫ Y = X ∧
              degreeFiltration.stageStarVertex (degreeStage n) ≫ Y =
                c ≫ twoSidedSliceProjection (latchingMatchingEdge Z) := by
  let F := degreeFiltration
  let β := degreeStage n
  obtain ⟨⟨Z, hZ⟩, h⟩ := F.exists_categoricalEquivalence_factorizations_stageExtensions β
    (distinguished_endomorphism n) X ℓ hℓ ((F.isColimitDiagram_latchingIndex_iff β ℓ).1 cℓ)
    m hm ((F.isLimitDiagram_matchingIndex_iff β m).1 cm)
  obtain ⟨Φ, eΦ, hΦ⟩ := h Z hZ
  refine ⟨Z, hZ, Φ, eΦ, fun c ↦ ?_⟩
  let y := diagramExtensionsVertexEquiv _ X (yonedaEquiv (c ≫ Φ))
  refine ⟨y.val, rfl, y.property, ?_⟩
  exact (F.stageExtensionsEval_vertex β X _).symm.trans (by
    rw [Equiv.symm_apply_apply, Category.assoc, hΦ])

end SimplicialObjects

section Counterexample

private abbrev NatEnd := SingleObj (Multiplicative ℕ)

private def natEndReedy : ReedyCategory NatEnd where
  left := ⊤
  right := MorphismProperty.isomorphisms NatEnd
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom {a b} f h := by
    have eq := IsIso.hom_inv_id f
    change Multiplicative.toAdd (inv f : Multiplicative ℕ) + Multiplicative.toAdd f = 0 at eq
    cases a; cases b
    exact ⟨rfl, (Nat.add_eq_zero_iff.mp eq).2⟩
  wellFounded_step := ⟨fun X ↦ ⟨X, fun Y h ↦ ((reedyStep_iff.mp h).1 (Subsingleton.elim Y X)).elim⟩⟩

private def natEndFiltration : GoodFiltration natEndReedy where
  length := 1
  stage := Equiv.ofUnique _ _
  strictMono := by
    intro X Y h
    induction h with
    | single step => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim
    | tail _ step _ => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim

private abbrev stageZero : Set.Iio natEndFiltration.length :=
  ⟨0, show (0 : Ordinal) < 1 from zero_lt_one⟩

private theorem not_earlier (X : NatEnd) : ¬ natEndFiltration.earlier stageZero X := by
  intro h
  change (natEndFiltration.stage X).val < 0 at h
  exact not_lt_bot h

/-- The number that labels an edge of the nerve. -/
private def label (e : (nerve NatEnd) _⦋1⦌) : ℕ :=
  Multiplicative.toAdd (e.hom : Multiplicative ℕ)

private theorem label_face (s : (nerve NatEnd) _⦋2⦌) :
    label ((nerve NatEnd).δ 1 s) = label ((nerve NatEnd).δ 2 s) + label ((nerve NatEnd).δ 0 s) := by
  let s' : ComposableArrows NatEnd 2 := s
  have h : s'.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) =
      s'.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
        s'.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) := by
    rw [← Functor.map_comp]
    rfl
  exact (congrArg (fun x : Multiplicative ℕ ↦ Multiplicative.toAdd x) h).trans (Nat.add_comm _ _)

/-- The unique vertex of the point. -/
private def pt : (Δ[0] : SSet.{0}) _⦋0⦌ := yonedaEquiv (𝟙 _)

private theorem label_prism {Z : SSet.{0}} (H : (Δ[1] : SSet.{0}) ⊗ Z ⟶ nerve NatEnd)
    (t : Z _⦋1⦌) (ht : Z.δ 0 t = Z.δ 1 t) :
    label (((stdSimplex.δ (1 : Fin 2) ▷ Z) ≫ H).app _ ((Δ[0] : SSet.{0}).σ 0 pt, t)) =
      label (((stdSimplex.δ (0 : Fin 2) ▷ Z) ≫ H).app _ ((Δ[0] : SSet.{0}).σ 0 pt, t)) := by
  let D := (Δ[1] : SSet.{0})
  let ι : D _⦋1⦌ := yonedaEquiv (𝟙 _)
  let s₁ : (D ⊗ Z) _⦋2⦌ := (D.σ 0 ι, Z.σ 1 t)
  let s₂ : (D ⊗ Z) _⦋2⦌ := (D.σ 1 ι, Z.σ 0 t)
  have h₁ := label_face (H.app _ s₁)
  have h₂ := label_face (H.app _ s₂)
  simp only [← δ_naturality_apply] at h₁ h₂
  have e₁₁ : (D ⊗ Z).δ 1 s₁ = (ι, t) :=
    Prod.ext (D.δ_comp_σ_succ_apply 0 ι) (Z.δ_comp_σ_self_apply 1 t)
  have e₁₂ : (D ⊗ Z).δ 2 s₁ = (D.σ 0 (D.δ 1 ι), t) :=
    Prod.ext (D.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ι) (Z.δ_comp_σ_succ_apply 1 t)
  have e₁₀ : (D ⊗ Z).δ 0 s₁ = (ι, Z.σ 0 (Z.δ 0 t)) :=
    Prod.ext (D.δ_comp_σ_self_apply 0 ι) (Z.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) t)
  have e₂₁ : (D ⊗ Z).δ 1 s₂ = (ι, t) :=
    Prod.ext (D.δ_comp_σ_self_apply 1 ι) (Z.δ_comp_σ_succ_apply 0 t)
  have e₂₂ : (D ⊗ Z).δ 2 s₂ = (ι, Z.σ 0 (Z.δ 1 t)) :=
    Prod.ext (D.δ_comp_σ_succ_apply 1 ι) (Z.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) t)
  have e₂₀ : (D ⊗ Z).δ 0 s₂ = (D.σ 0 (D.δ 0 ι), t) :=
    Prod.ext (D.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) ι) (Z.δ_comp_σ_self_apply 0 t)
  rw [e₁₁, e₁₂, e₁₀] at h₁
  rw [e₂₁, e₂₂, e₂₀] at h₂
  rw [ht] at h₁
  have h := h₁.symm.trans (h₂.trans (Nat.add_comm _ _))
  exact Nat.add_right_cancel h

private abbrev stageInclusion : natEndFiltration.Stage stageZero ⥤ NatEnd :=
  (natEndFiltration.atStage stageZero).ι

private abbrev stageConstant : natEndFiltration.Stage stageZero ⥤ NatEnd :=
  (Functor.const _).obj (SingleObj.star _)

/-- The empty diagram on the earlier subcategory. -/
private abbrev emptyDiagram : nerve (natEndFiltration.Lower stageZero) ⟶ nerve NatEnd :=
  nerveMap (natEndFiltration.earlier stageZero).ι

private theorem lower_hom_ext {Z : SSet.{0}} (f g : nerve (natEndFiltration.Lower stageZero) ⟶ Z) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (not_earlier _ (s.obj 0).property).elim

private theorem join_functor_eq :
    natEndFiltration.stageJoinFunctor stageZero ⋙ stageInclusion =
      natEndFiltration.stageJoinFunctor stageZero ⋙ stageConstant := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b k ↦ ?_
  rcases a with (a | a) | a
  · exact (not_earlier _ a.property).elim
  · rcases b with (b | b) | b
    · exact (not_earlier _ b.property).elim
    · rfl
    · exact (not_earlier _ b.property).elim
  · exact (not_earlier _ a.property).elim

private theorem join_eq :
    natEndFiltration.stageJoinMap stageZero ≫ nerveMap stageInclusion =
      natEndFiltration.stageJoinMap stageZero ≫ nerveMap stageConstant := by
  have h := congrArg (fun G ↦ nerveMap G) join_functor_eq
  simp only [ReedyCategory.GoodFiltration.stageJoinMap, Category.assoc]
  congr 2

private theorem exists_edge_of_map_eq {A B : SSet.{0}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) {x y : A _⦋0⦌} (h : f.app _ x = f.app _ y) :
    Nonempty (A.Edge x y) := by
  have := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  let k : (mapHomotopyCategory f).obj (.mk x) ⟶ (mapHomotopyCategory f).obj (.mk y) :=
    eqToHom (congrArg HomotopyCategory.mk h)
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    ((mapHomotopyCategory f).preimage k)
  exact ⟨e⟩

/-- Without the hypothesis on endomorphisms, restriction to the join is not a categorical
equivalence, even with values in the nerve of a category. -/
theorem not_categoricalEquivalences_stageExtensionsRestrict :
    ¬ ∀ {J : Type} [SmallCategory J] {R : ReedyCategory J} (F : GoodFiltration R)
      (β : Set.Iio F.length) {C : SSet.{0}} [C.Quasicategory] (X : nerve (F.Lower β) ⟶ C),
        categoricalEquivalences (F.stageExtensionsRestrict β X) := by
  intro h
  let F := natEndFiltration
  let β := stageZero
  let e := diagramExtensionsVertexEquiv (nerveMap (F.lowerToStage β)) emptyDiagram
  let x₀ := e.symm ⟨nerveMap stageInclusion, lower_hom_ext _ _⟩
  let x₁ := e.symm ⟨nerveMap stageConstant, lower_hom_ext _ _⟩
  have hx : (F.stageExtensionsRestrict β emptyDiagram).app _ x₀ =
      (F.stageExtensionsRestrict β emptyDiagram).app _ x₁ := by
    apply (diagramExtensionsVertexEquiv _ _).injective
    apply Subtype.ext
    rw [F.stageExtensionsRestrict_vertex, F.stageExtensionsRestrict_vertex]
    change F.stageJoinMap β ≫ (e x₀).val = F.stageJoinMap β ≫ (e x₁).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact join_eq
  have := F.quasicategory_stageExtensions β emptyDiagram
  have := F.quasicategory_joinExtensions β (F.lowerJoinMap β ≫ emptyDiagram)
  obtain ⟨k⟩ := exists_edge_of_map_eq (h F β emptyDiagram) hx
  let H := (diagramExtensionsHomEquiv (nerveMap (F.lowerToStage β)) emptyDiagram Δ[1]
    (yonedaEquiv.symm k.edge)).val
  have hH (i : Fin 2) (x : (F.stageExtensions β emptyDiagram) _⦋0⦌)
      (hi : (F.stageExtensions β emptyDiagram).δ i k.edge = x) :
      (stdSimplex.δ i ▷ nerve (F.Stage β)) ≫ H = snd _ _ ≫ (e x).val := by
    rw [← diagramExtensionsHomEquiv_naturality, ← diagramExtensionsHomEquiv_vertex, ← hi]
    congr 2
    exact stdSimplex.δ_comp_yonedaEquiv_symm _ _
  let s : F.stageStar β ⟶ F.stageStar β := ObjectProperty.homMk (Multiplicative.ofAdd 1)
  let t : (nerve (F.Stage β)) _⦋1⦌ := ComposableArrows.mk₁ s
  have hp := label_prism H t (nerveEquiv.injective rfl)
  rw [hH 1 x₀ k.src_eq, hH 0 x₁ k.tgt_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hp
  exact Nat.one_ne_zero hp

end Counterexample

end

end HigherToposTheory.Examples.ReedyInfinityStageExtension
