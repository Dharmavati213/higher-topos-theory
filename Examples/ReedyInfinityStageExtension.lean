module

import HigherToposTheory.Chapter1.ReedyOpposite
import HigherToposTheory.Chapter1.ReedySimplexCategory
import HigherToposTheory.Chapter5.ReedyInfinityLatching
import HigherToposTheory.Chapter5.ReedyInfinityStageExtension
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Simplicial objects of an ∞-category up to a finite degree

The opposite of the simplex category has the good filtration by degree. The distinguished
endomorphisms of each object are identities, so the corrected HTT Remark A.2.9.16 applies. A
simplicial object up to degree `n` of an ∞-category is a simplicial object up to degree `n - 1`
with a factorization of the canonical edge from its `n`-th latching object to its `n`-th matching
object.

The hypothesis on endomorphisms cannot be dropped, even for diagrams of sets. For the additive
monoid of natural numbers as a category with one object, with every map on the left and the
identity on the right, restriction to the join is not a categorical equivalence. The trivial action
on a set with two elements and the action that exchanges them have the same restriction, but there
is no equivariant map from the first to the second.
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

/-- The additive monoid of natural numbers as a category with one object. -/
private def NatEnd : Type 1 := PUnit

private instance : Unique NatEnd := inferInstanceAs (Unique PUnit)

private instance : SmallCategory NatEnd where
  Hom _ _ := ULift.{1} ℕ
  id _ := ⟨0⟩
  comp f g := ⟨f.down + g.down⟩
  id_comp f := congrArg ULift.up (Nat.zero_add f.down)
  comp_id f := congrArg ULift.up (Nat.add_zero f.down)
  assoc f g h := congrArg ULift.up (Nat.add_assoc f.down g.down h.down)

private def natEndReedy : ReedyCategory NatEnd where
  left := ⊤
  right := MorphismProperty.isomorphisms NatEnd
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom {a b} f h := by
    have eq : f.down + (inv f).down = 0 := congrArg ULift.down (IsIso.hom_inv_id f)
    obtain rfl := Subsingleton.elim a b
    exact ⟨rfl, congrArg ULift.up (Nat.add_eq_zero_iff.mp eq).1⟩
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

/-- The category of sets, with its sets of maps lifted to the universe of its objects. -/
private abbrev Sets : Type 1 := ULiftHom.{1} Type

/-- The set with two elements on which the generator acts by `f`. -/
private def action (f : Bool → Bool) : NatEnd ⥤ Sets where
  obj _ := ULiftHom.objUp Bool
  map n := ⟨↾(f^[n.down])⟩
  map_id _ := rfl
  map_comp m n := by
    apply ULift.ext
    ext x
    change f^[m.down + n.down] x = f^[n.down] (f^[m.down] x)
    rw [Nat.add_comm]
    exact Function.iterate_add_apply f n.down m.down x

/-- The arrow of sets given by an edge of the nerve. -/
private def arrow (e : (nerve Sets) _⦋1⦌) : Arrow Type :=
  Arrow.mk (ULiftHom.down.map (ComposableArrows.hom e))

private theorem no_square {A B D A' B' D' : Type} (f : A ⟶ B) (g : B ⟶ D) (f' : A' ⟶ B')
    (g' : B' ⟶ D') (h₁ : Arrow.mk f = Arrow.mk (↾(id : Bool → Bool)))
    (h₂ : Arrow.mk g = Arrow.mk f') (h₃ : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g'))
    (h₄ : Arrow.mk g' = Arrow.mk (↾not)) : False := by
  cases h₁
  cases h₄
  cases h₂
  have h := (Arrow.mk_inj _ _).1 h₃
  have h' : f' true = !(f' true) := congrArg (fun k : Bool ⟶ Bool ↦ k true) h
  cases h'' : f' true <;> simp [h''] at h'

/-- A prism over an edge cannot have the identity and the exchange of two elements as its ends. -/
private theorem no_prism {Z : SSet.{1}} (H : (Δ[1] : SSet.{1}) ⊗ Z ⟶ nerve Sets)
    (t : Z _⦋1⦌) (ht : Z.δ 0 t = Z.δ 1 t)
    (h₀ : arrow (((stdSimplex.δ (1 : Fin 2) ▷ Z) ≫ H).app _
      ((Δ[0] : SSet.{1}).σ 0 (yonedaEquiv (𝟙 _)), t)) =
      Arrow.mk (↾(id : Bool → Bool)))
    (h₁ : arrow (((stdSimplex.δ (0 : Fin 2) ▷ Z) ≫ H).app _
      ((Δ[0] : SSet.{1}).σ 0 (yonedaEquiv (𝟙 _)), t)) =
      Arrow.mk (↾not)) : False := by
  let D := (Δ[1] : SSet.{1})
  let ι : D _⦋1⦌ := yonedaEquiv (𝟙 _)
  let s₁ : (D ⊗ Z) _⦋2⦌ := (D.σ 0 ι, Z.σ 1 t)
  let s₂ : (D ⊗ Z) _⦋2⦌ := (D.σ 1 ι, Z.σ 0 t)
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
  obtain ⟨A, B, E, f, g, h⟩ := ComposableArrows.mk₂_surjective (H.app _ s₁)
  obtain ⟨A', B', E', f', g', h'⟩ := ComposableArrows.mk₂_surjective (H.app _ s₂)
  have k (s : (D ⊗ Z) _⦋2⦌) (i : Fin 3) : (nerve Sets).δ i (H.app _ s) =
      H.app _ ((D ⊗ Z).δ i s) := (δ_naturality_apply H i s).symm
  refine no_square (ULiftHom.down.map f) (ULiftHom.down.map g) (ULiftHom.down.map f')
    (ULiftHom.down.map g') ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ h₀
    change arrow ((nerve Sets).δ 2 (ComposableArrows.mk₂ f g)) = _
    rw [← h, k, e₁₂]
    rfl
  · change arrow ((nerve Sets).δ 0 (ComposableArrows.mk₂ f g)) =
      arrow ((nerve Sets).δ 2 (ComposableArrows.mk₂ f' g'))
    rw [← h, ← h', k, k, e₁₀, e₂₂, ht]
  · change arrow ((nerve Sets).δ 1 (ComposableArrows.mk₂ f g)) =
      arrow ((nerve Sets).δ 1 (ComposableArrows.mk₂ f' g'))
    rw [← h, ← h', k, k, e₁₁, e₂₁]
  · refine Eq.trans ?_ h₁
    change arrow ((nerve Sets).δ 0 (ComposableArrows.mk₂ f' g')) = _
    rw [← h', k, e₂₀]
    rfl

private abbrev stageAction (f : Bool → Bool) : natEndFiltration.Stage stageZero ⥤ Sets :=
  (natEndFiltration.atStage stageZero).ι ⋙ action f

/-- The empty diagram on the earlier subcategory. -/
private abbrev emptyDiagram : nerve (natEndFiltration.Lower stageZero) ⟶ nerve Sets :=
  nerveMap ((natEndFiltration.earlier stageZero).ι ⋙ action id)

private theorem lower_hom_ext {Z : SSet.{1}} (f g : nerve (natEndFiltration.Lower stageZero) ⟶ Z) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (not_earlier _ (s.obj 0).property).elim

private theorem join_functor_eq (f g : Bool → Bool) :
    natEndFiltration.stageJoinFunctor stageZero ⋙ stageAction f =
      natEndFiltration.stageJoinFunctor stageZero ⋙ stageAction g := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b k ↦ ?_
  rcases a with (a | a) | a
  · exact (not_earlier _ a.property).elim
  · rcases b with (b | b) | b
    · exact (not_earlier _ b.property).elim
    · rfl
    · exact (not_earlier _ b.property).elim
  · exact (not_earlier _ a.property).elim

private theorem join_eq (f g : Bool → Bool) :
    natEndFiltration.stageJoinMap stageZero ≫ nerveMap (stageAction f) =
      natEndFiltration.stageJoinMap stageZero ≫ nerveMap (stageAction g) := by
  have h := congrArg (fun G ↦ nerveMap G) (join_functor_eq f g)
  simp only [ReedyCategory.GoodFiltration.stageJoinMap, Category.assoc]
  congr 2

private theorem exists_edge_of_map_eq {A B : SSet.{1}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) {x y : A _⦋0⦌} (h : f.app _ x = f.app _ y) :
    Nonempty (A.Edge x y) := by
  have := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  let k : (mapHomotopyCategory f).obj (.mk x) ⟶ (mapHomotopyCategory f).obj (.mk y) :=
    eqToHom (congrArg HomotopyCategory.mk h)
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    ((mapHomotopyCategory f).preimage k)
  exact ⟨e⟩

/-- Without the hypothesis on endomorphisms, restriction to the join is not a categorical
equivalence, even for diagrams with values in the category of sets, which has all small limits and
colimits. -/
theorem exists_not_categoricalEquivalences_stageExtensionsRestrict :
    ∃ (J : Type 1) (_ : SmallCategory J) (R : ReedyCategory J) (F : GoodFiltration R)
      (β : Set.Iio F.length) (X : nerve (F.Lower β) ⟶ nerve Sets),
        ¬ categoricalEquivalences (F.stageExtensionsRestrict β X) := by
  refine ⟨NatEnd, inferInstance, natEndReedy, natEndFiltration, stageZero, emptyDiagram, ?_⟩
  intro h
  let F := natEndFiltration
  let β := stageZero
  let e := diagramExtensionsVertexEquiv (nerveMap (F.lowerToStage β)) emptyDiagram
  let x₀ := e.symm ⟨nerveMap (stageAction id), lower_hom_ext _ _⟩
  let x₁ := e.symm ⟨nerveMap (stageAction not), lower_hom_ext _ _⟩
  have hx : (F.stageExtensionsRestrict β emptyDiagram).app _ x₀ =
      (F.stageExtensionsRestrict β emptyDiagram).app _ x₁ := by
    apply (diagramExtensionsVertexEquiv _ _).injective
    apply Subtype.ext
    rw [F.stageExtensionsRestrict_vertex, F.stageExtensionsRestrict_vertex]
    change F.stageJoinMap β ≫ (e x₀).val = F.stageJoinMap β ≫ (e x₁).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact join_eq id not
  have := F.quasicategory_stageExtensions β emptyDiagram
  have := F.quasicategory_joinExtensions β (F.lowerJoinMap β ≫ emptyDiagram)
  obtain ⟨k⟩ := exists_edge_of_map_eq h hx
  let H := (diagramExtensionsHomEquiv (nerveMap (F.lowerToStage β)) emptyDiagram Δ[1]
    (yonedaEquiv.symm k.edge)).val
  have hH (i : Fin 2) (x : (F.stageExtensions β emptyDiagram) _⦋0⦌)
      (hi : (F.stageExtensions β emptyDiagram).δ i k.edge = x) :
      (stdSimplex.δ i ▷ nerve (F.Stage β)) ≫ H = snd _ _ ≫ (e x).val := by
    rw [← diagramExtensionsHomEquiv_naturality, ← diagramExtensionsHomEquiv_vertex, ← hi]
    congr 2
    exact stdSimplex.δ_comp_yonedaEquiv_symm _ _
  let s : F.stageStar β ⟶ F.stageStar β := ObjectProperty.homMk (ULift.up 1)
  let t : (nerve (F.Stage β)) _⦋1⦌ := ComposableArrows.mk₁ s
  refine no_prism H t (nerveEquiv.injective rfl) ?_ ?_
  · rw [hH 1 x₀ k.src_eq, Equiv.apply_symm_apply]
    rfl
  · rw [hH 0 x₁ k.tgt_eq, Equiv.apply_symm_apply]
    rfl

end Counterexample

end

end HigherToposTheory.Examples.ReedyInfinityStageExtension
