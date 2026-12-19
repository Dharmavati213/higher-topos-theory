module

public import HigherToposTheory.Chapter2.RightMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

import all HigherToposTheory.Chapter2.RightMappingComparison
import all HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter4.CategoricalIntervals

/-!
# Right mapping spaces in ordinary nerves

The right mapping simplicial set described in
[HTT §1.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=45) is discrete
on the ordinary hom set when the ambient simplicial set is a category nerve.
-/

public section

open CategoryTheory Opposite SimplexCategory AugmentedSimplexCategory SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev joinPointMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :=
  tensorHomOf f (𝟙 ⦋0⦌)

private abbrev ordinalFunctor {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    Fin (m + 1) ⥤ Fin (n + 1) :=
  (SimplexCategory.toCat.map f).toFunctor

private lemma joinPointMap_comp {l m n : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    joinPointMap f ≫ joinPointMap g = joinPointMap (f ≫ g) := by
  have h := tensorHom_comp_tensorHom (x₁ := .of ⦋l⦌) (y₁ := .of ⦋m⦌) (z₁ := .of ⦋n⦌)
    (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) (z₂ := .of ⦋0⦌) f (𝟙 ⦋0⦌) g (𝟙 ⦋0⦌)
  change joinPointMap f ≫ joinPointMap g =
    tensorHomOf (f ≫ g) (𝟙 ⦋0⦌ ≫ 𝟙 ⦋0⦌) at h
  simpa only [Category.id_comp] using h

private lemma inl_point_apply (n : ℕ) (i : Fin (n + 1)) :
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom i = i.castSucc := by
  rw [inl'_eval]
  rfl

private lemma inr_point_apply (n : ℕ) (i : Fin 1) :
    (inr' ⦋n⦌ ⦋0⦌).toOrderHom i = Fin.last (n + 1) := by
  rw [inr'_eval]
  apply Fin.ext
  simp [Subsingleton.elim i 0]

private lemma joinPointMap_castSucc {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (joinPointMap f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  have h : inl' ⦋m⦌ ⦋0⦌ ≫ joinPointMap f = f ≫ inl' ⦋n⦌ ⦋0⦌ :=
    inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 ⦋0⦌)
  have hi := congrArg (fun q : ⦋m⦌ ⟶ ⦋n + 1⦌ ↦ q.toOrderHom i) h
  change (joinPointMap f).toOrderHom ((inl' ⦋m⦌ ⦋0⦌).toOrderHom i) =
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom (f.toOrderHom i) at hi
  simpa only [inl_point_apply] using hi

private lemma joinPointMap_last {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (joinPointMap f).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
  have h : inr' ⦋m⦌ ⦋0⦌ ≫ joinPointMap f = 𝟙 ⦋0⦌ ≫ inr' ⦋n⦌ ⦋0⦌ :=
    inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 ⦋0⦌)
  rw [Category.id_comp] at h
  have hi := congrArg (fun q : ⦋0⦌ ⟶ ⦋n + 1⦌ ↦ q.toOrderHom 0) h
  change (joinPointMap f).toOrderHom ((inr' ⦋m⦌ ⦋0⦌).toOrderHom 0) =
    (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 at hi
  simpa only [inr_point_apply] using hi

private lemma map_heq_of_thin {J C : Type*} [Category* J] [Category* C]
    [Quiver.IsThin J] (F : J ⥤ C) {i j i' j' : J} (hi : i = i') (hj : j = j')
    (f : i ⟶ j) (g : i' ⟶ j') : F.map f ≍ F.map g := by
  subst i' j'
  rw [Subsingleton.elim f g]

private lemma fold_initial_block {C : Type u} [Category.{v} C] {x : C} {n : ℕ}
    (F : ComposableArrows C (n + 1))
    (hF : ordinalFunctor (inl' ⦋n⦌ ⦋0⦌) ⋙ F = (Functor.const _).obj x) :
    ordinalFunctor (joinPointMap (SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n))) ⋙ F = F := by
  let c := joinPointMap (SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n))
  let K := ordinalFunctor c
  let l := ordinalFunctor (inl' ⦋n⦌ ⦋0⦌)
  have hcast (i : Fin (n + 1)) : K.obj i.castSucc = (Fin.last n).castSucc :=
    joinPointMap_castSucc (SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n)) i
  have hlast : K.obj (Fin.last (n + 1)) = Fin.last (n + 1) :=
    joinPointMap_last (SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n))
  have hObj (i : Fin (n + 2)) : (K ⋙ F).obj i = F.obj i := by
    refine Fin.lastCases (congrArg F.obj hlast) (fun j ↦ ?_) i
    change F.obj (K.obj j.castSucc) = F.obj j.castSucc
    rw [hcast]
    exact (CategoryTheory.Functor.congr_obj hF (Fin.last n)).trans
      (CategoryTheory.Functor.congr_obj hF j).symm
  refine ComposableArrows.ext hObj (fun i hi ↦
    (conj_eqToHom_iff_heq _ _ (hObj _) (hObj _)).2 ?_)
  change i < n + 1 at hi
  let a : Fin (n + 2) := ⟨i, by omega⟩
  let b : Fin (n + 2) := ⟨i + 1, by omega⟩
  let g : a ⟶ b := homOfLE (by exact Nat.le_add_right i 1)
  change F.map (K.map g) ≍ F.map g
  by_cases h : i < n
  · let a' : Fin (n + 1) := ⟨i, by omega⟩
    let b' : Fin (n + 1) := ⟨i + 1, by omega⟩
    let g' : a' ⟶ b' := homOfLE (by exact Nat.le_add_right i 1)
    have ha : K.obj a = l.obj (Fin.last n) := by
      change K.obj a'.castSucc = (inl' ⦋n⦌ ⦋0⦌).toOrderHom (Fin.last n)
      rw [hcast, inl_point_apply]
    have hb : K.obj b = l.obj (Fin.last n) := by
      change K.obj b'.castSucc = (inl' ⦋n⦌ ⦋0⦌).toOrderHom (Fin.last n)
      rw [hcast, inl_point_apply]
    exact (map_heq_of_thin F ha hb (K.map g) (l.map (𝟙 (Fin.last n)))).trans
      ((CategoryTheory.Functor.hcongr_hom hF (𝟙 (Fin.last n))).trans
        (CategoryTheory.Functor.hcongr_hom hF g').symm)
  · have hi' : i = n := by omega
    subst i
    exact map_heq_of_thin F (hcast (Fin.last n)) hlast _ _

private lemma nerve_const_chain {C : Type u} [Category.{v} C] (x : C) (n : ℕ) :
    yonedaEquiv (SSet.const (nerveEquiv.symm x) :
      (Δ[n] : SSet.{max u v}) ⟶ nerve C) = (Functor.const (Fin (n + 1))).obj x :=
  rfl

/-- The Book's right mapping space on two vertices of an ordinary nerve. -/
abbrev ordinaryNerveRightMappingSpace {C : Type u} [Category.{v} C] (x y : C) : SSet.{max u v} :=
  rightMappingSpace (C := nerve C) (nerveEquiv.symm x) (nerveEquiv.symm y)

/-- Collapsing the first block onto its last vertex leaves an ordinary nerve probe unchanged. -/
private lemma ordinaryRightMappingSpace_probe_collapse {C : Type u} [Category.{v} C]
    (x y : C) (n : ℕ) (f : (Δ[n] : SSet.{max u v}) ⟶ ordinaryNerveRightMappingSpace x y) :
    stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n)) ≫ f = f := by
  let x₀ : (nerve C) _⦋0⦌ := nerveEquiv.symm x
  let y₀ : (nerve C) _⦋0⦌ := nerveEquiv.symm y
  let a := rightMappingSpaceStdSimplexEquiv x₀ y₀ n f
  let k := SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n)
  apply (rightMappingSpaceStdSimplexEquiv x₀ y₀ n).injective
  apply Subtype.ext
  rw [rightMappingSpaceStdSimplexEquiv_naturality]
  change stdSimplex.map (joinPointMap k) ≫ a.val = a.val
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality]
  have h := congrArg (fun g ↦ yonedaEquiv g) a.property.1
  rw [← yonedaEquiv_naturality, nerve_const_chain] at h
  exact fold_initial_block _ h

private lemma ordinaryRightMappingSpace_simplex_collapse {C : Type u} [Category.{v} C]
    (x y : C) (n : ℕ) (s : (ordinaryNerveRightMappingSpace x y) _⦋n⦌) :
    (ordinaryNerveRightMappingSpace x y).map
      (SimplexCategory.const ⦋n⦌ ⦋n⦌ (Fin.last n)).op s = s := by
  rw [← yonedaEquiv.apply_symm_apply s, yonedaEquiv_naturality,
    ordinaryRightMappingSpace_probe_collapse]

private def ordinaryEdgeEquiv {C : Type u} [Category.{v} C] (x y : C) :
    {a : ComposableArrows C 1 // a.left = x ∧ a.right = y} ≃ (x ⟶ y) where
  toFun a := eqToHom a.property.1.symm ≫ a.val.hom ≫ eqToHom a.property.2
  invFun f := ⟨ComposableArrows.mk₁ f, rfl, rfl⟩
  left_inv a := by
    apply Subtype.ext
    symm
    apply ComposableArrows.ext₁ a.property.1 a.property.2
    simp [Category.assoc]
  right_inv f := by simp

set_option backward.isDefEq.respectTransparency false in
private lemma ordinaryEdge_endpoints {C : Type u} [Category.{v} C] (x y : C)
    (a : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    (stdSimplex.map (inl' ⦋0⦌ ⦋0⦌) ≫ a = SSet.const (nerveEquiv.symm x) ∧
      stdSimplex.map (inr' ⦋0⦌ ⦋0⦌) ≫ a = SSet.const (nerveEquiv.symm y)) ↔
      (yonedaEquiv a).left = x ∧ (yonedaEquiv a).right = y := by
  have h₀ (z : C) (l : ⦋0⦌ ⟶ ⦋1⦌) :
      stdSimplex.map l ≫ a = SSet.const (nerveEquiv.symm z) ↔
        (yonedaEquiv a).obj (l.toOrderHom 0) = z := by
    rw [← SSet.yonedaEquiv.injective.eq_iff, ← yonedaEquiv_naturality,
      yonedaEquiv_const (X := nerve C),
      ← nerveEquiv.injective.eq_iff, nerveEquiv.apply_symm_apply]
    rfl
  rw [h₀, h₀]
  rfl

/-- A vertex of the actual ordinary nerve right mapping space is an ordinary morphism. -/
def ordinaryNerveRightMappingVertexEquiv {C : Type u} [Category.{v} C] (x y : C) :
    (ordinaryNerveRightMappingSpace x y) _⦋0⦌ ≃ (x ⟶ y) :=
  SSet.yonedaEquiv.symm.trans ((rightMappingSpaceStdSimplexEquiv (C := nerve C) (nerveEquiv.symm x)
    (nerveEquiv.symm y) 0).trans ((SSet.yonedaEquiv.subtypeEquiv (ordinaryEdge_endpoints x y)).trans
      (ordinaryEdgeEquiv x y)))

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary nerve edge induced by a morphism is its one-arrow chain. -/
theorem ordinaryNerveRightMappingVertexEquiv_symm_edge {C : Type u} [Category.{v} C]
    {x y : C} (f : x ⟶ y) :
    SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv (C := nerve C) (nerveEquiv.symm x)
      (nerveEquiv.symm y) 0 (SSet.yonedaEquiv.symm
        ((ordinaryNerveRightMappingVertexEquiv x y).symm f))).val) =
      ComposableArrows.mk₁ f := by
  simp only [ordinaryNerveRightMappingVertexEquiv, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val
    (((SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).subtypeEquiv
      (ordinaryEdge_endpoints x y)).apply_symm_apply
      ((ordinaryEdgeEquiv x y).symm f))

private def ordinaryNerveRightMappingSimplexEquiv {C : Type u} [Category.{v} C]
    (x y : C) (n : ℕ) :
    (ordinaryNerveRightMappingSpace x y) _⦋n⦌ ≃ ULift.{u} (x ⟶ y) where
  toFun s := ⟨ordinaryNerveRightMappingVertexEquiv x y
    ((ordinaryNerveRightMappingSpace x y).map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s)⟩
  invFun f := (ordinaryNerveRightMappingSpace x y).map
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op ((ordinaryNerveRightMappingVertexEquiv x y).symm f.down)
  left_inv s := by
    dsimp only
    rw [Equiv.symm_apply_apply, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
      ← op_comp, SimplexCategory.const_comp]
    exact ordinaryRightMappingSpace_simplex_collapse x y n s
  right_inv f := by
    apply ULift.ext
    dsimp only
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n) ≫
        SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    exact (ordinaryNerveRightMappingVertexEquiv x y).apply_symm_apply f.down

/-- The constant simplicial set on the ordinary hom set, in the universe of the nerve. -/
abbrev ordinaryNerveHomConstant {C : Type u} [Category.{v} C] (x y : C) : SSet.{max u v} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (x ⟶ y))

/-- The right mapping simplicial set in an ordinary nerve is constant on the hom set. -/
def ordinaryNerveRightMappingIso {C : Type u} [Category.{v} C] (x y : C) :
    ordinaryNerveRightMappingSpace x y ≅ ordinaryNerveHomConstant x y :=
  (NatIso.ofComponents (fun d ↦ Equiv.toIso (ordinaryNerveRightMappingSimplexEquiv x y d.unop.len).symm)
    (by
      rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ k
      apply ConcreteCategory.hom_ext
      intro f
      change (ordinaryNerveRightMappingSpace x y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          ((ordinaryNerveRightMappingVertexEquiv x y).symm f.down) =
        (ordinaryNerveRightMappingSpace x y).map k
          ((ordinaryNerveRightMappingSpace x y).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
            ((ordinaryNerveRightMappingVertexEquiv x y).symm f.down))
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
      have hk : (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op ≫ k =
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op := by
        apply Quiver.Hom.unop_inj
        exact Subsingleton.elim _ _
      rw [hk])).symm

/-- Under the comparison, every simplex operator acts by the identity on the ordinary hom. -/
theorem ordinaryNerveRightMappingIso_hom_map {C : Type u} [Category.{v} C] (x y : C)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (s : (ordinaryNerveRightMappingSpace x y).obj m) :
    (ordinaryNerveRightMappingIso x y).hom.app n
      ((ordinaryNerveRightMappingSpace x y).map f s) =
        (ordinaryNerveRightMappingIso x y).hom.app m s := by
  have h := ConcreteCategory.congr_hom ((ordinaryNerveRightMappingIso x y).hom.naturality f) s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

/-- The simplex representing an ordinary morphism is constant at its edge vertex. -/
theorem ordinaryNerveRightMappingIso_inv_app {C : Type u} [Category.{v} C] (x y : C)
    (n : ℕ) (f : x ⟶ y) :
    (ordinaryNerveRightMappingIso x y).inv.app (op ⦋n⦌) (ULift.up f) =
      (ordinaryNerveRightMappingSpace x y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        ((ordinaryNerveRightMappingVertexEquiv x y).symm f) := by
  unfold ordinaryNerveRightMappingIso
  rfl

/-- The vertex of the comparison representing a morphism is its induced edge vertex. -/
theorem ordinaryNerveRightMappingIso_inv_app_zero {C : Type u} [Category.{v} C]
    (x y : C) (f : x ⟶ y) :
    (ordinaryNerveRightMappingIso x y).inv.app (op ⦋0⦌) (ULift.up f) =
      (ordinaryNerveRightMappingVertexEquiv x y).symm f := by
  rw [ordinaryNerveRightMappingIso_inv_app,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id]
  rfl

/-- An ordinary functor acts on the Book mapping spaces through its nerve map. -/
def ordinaryNerveRightMappingMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (x y : C) :
    ordinaryNerveRightMappingSpace x y ⟶ ordinaryNerveRightMappingSpace (F.obj x) (F.obj y) :=
  rightMappingSpaceMapOfEq (nerveMap F) (nerveMap_app_mk₀ F x) (nerveMap_app_mk₀ F y)

set_option backward.isDefEq.respectTransparency false in
private lemma rightMappingSpaceStdSimplexEquiv_mapOfEq {X Y : SSet.{u}}
    (g : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : g.app (op ⦋0⦌) x = x') (hy : g.app (op ⦋0⦌) y = y') (n : ℕ)
    (a : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    (rightMappingSpaceStdSimplexEquiv x' y' n
      (a ≫ rightMappingSpaceMapOfEq g hx hy)).val =
        (rightMappingSpaceStdSimplexEquiv x y n a).val ≫ g := by
  change (simplicialJoinStdIso n 0).inv ≫
      (rightMappingSpaceHomEquiv Δ[n] x' y' (a ≫ rightMappingSpaceMapOfEq g hx hy)).val ≫ 𝟙 Y =
    ((simplicialJoinStdIso n 0).inv ≫ (rightMappingSpaceHomEquiv Δ[n] x y a).val ≫ 𝟙 X) ≫ g
  rw [rightMappingSpaceMapOfEq_homEquiv]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- At vertices the ordinary nerve right mapping map is the functor's ordinary hom map. -/
theorem ordinaryNerveRightMappingMap_app_vertex {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    (ordinaryNerveRightMappingMap F x y).app (op ⦋0⦌)
        ((ordinaryNerveRightMappingVertexEquiv x y).symm f) =
      (ordinaryNerveRightMappingVertexEquiv (F.obj x) (F.obj y)).symm (F.map f) := by
  apply SSet.yonedaEquiv.symm.injective
  apply (rightMappingSpaceStdSimplexEquiv (C := nerve D) (nerveEquiv.symm (F.obj x))
    (nerveEquiv.symm (F.obj y)) 0).injective
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_symm_comp, ordinaryNerveRightMappingMap,
    rightMappingSpaceStdSimplexEquiv_mapOfEq, SSet.yonedaEquiv_comp,
    ordinaryNerveRightMappingVertexEquiv_symm_edge, ordinaryNerveRightMappingVertexEquiv_symm_edge,
    nerveMap_app_mk₁]

/-- The ordinary hom map, regarded as a map of constant simplicial sets. -/
def ordinaryNerveHomConstantMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (x y : C) :
    ordinaryNerveHomConstant x y ⟶ ordinaryNerveHomConstant (F.obj x) (F.obj y) :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾fun f ↦ ULift.up (F.map f.down))

/-- In every degree the map of constant simplicial sets acts by the ordinary hom map. -/
theorem ordinaryNerveHomConstantMap_app {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {x y : C} (d : SimplexCategoryᵒᵖ) (f : x ⟶ y) :
    (ordinaryNerveHomConstantMap F x y).app d (ULift.up f) = ULift.up (F.map f) := by
  unfold ordinaryNerveHomConstantMap
  rfl

/-- The constant-space comparison intertwines the actual nerve mapping-space maps
and the ordinary hom maps of functors. -/
theorem ordinaryNerveRightMappingIso_naturality {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (x y : C) :
    ordinaryNerveRightMappingMap F x y ≫ (ordinaryNerveRightMappingIso (F.obj x) (F.obj y)).hom =
      (ordinaryNerveRightMappingIso x y).hom ≫ ordinaryNerveHomConstantMap F x y := by
  have h : (ordinaryNerveRightMappingIso x y).inv ≫ ordinaryNerveRightMappingMap F x y =
      ordinaryNerveHomConstantMap F x y ≫
        (ordinaryNerveRightMappingIso (F.obj x) (F.obj y)).inv := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    rw [SSet.comp_app, SSet.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ordinaryNerveRightMappingIso_inv_app]
    change _ = (ordinaryNerveRightMappingIso (F.obj x) (F.obj y)).inv.app (op ⦋n⦌)
      (ULift.up (F.map f))
    rw [ordinaryNerveRightMappingIso_inv_app]
    have hn := ConcreteCategory.congr_hom ((ordinaryNerveRightMappingMap F x y).naturality
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) ((ordinaryNerveRightMappingVertexEquiv x y).symm f)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ordinaryNerveRightMappingMap_app_vertex] at hn
    exact hn
  apply (cancel_epi (ordinaryNerveRightMappingIso x y).inv).1
  rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

end

end HigherToposTheory
