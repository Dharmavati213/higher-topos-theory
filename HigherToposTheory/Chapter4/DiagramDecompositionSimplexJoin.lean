module

public import HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin
public import HigherToposTheory.Chapter4.InitialSimplexUndercategory
public import LeanFormalizations.Quasicategories.NerveJoin

/-!
# The join of the decomposition simplicial set with a simplex

[HTT Proposition 4.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=267), printed
pp. 249–251 (April 9, 2017). The Book's variant route for the second assertion turns a lifting
problem against `C_{q/} → C_{p/}` into an extension problem on `K_F ⋆ Δ[m]`, and identifies this
join with the decomposition simplicial set `K_{F′}` of the diagram `F′ = joinDiagram m F` on
`I ⋆ [m]` of `HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin`. This module proves the
identification: `joinComparison m F : K_F ⋆ Δ[m] → K_{F′}` is an isomorphism
(`isIso_joinComparison`, `simplexJoinIso`). It extends the inclusion of `K_F`
(`joinDiagramHom m F`) and the inclusion `ordinalInclusion m F : Δ[m] → K_{F′}` of the simplices
of the chain `0 → ⋯ → m`.

The proof uses the recognition criterion for joins in lean-formalizations.

* Chains of `I` and of `[m]` concatenate uniquely to chains of `I ⋆ [m]`
  (`existsUnique_joinChain`), by the comparison of the nerve of a join with the join of the
  nerves in lean-formalizations.
* A simplex of `K_F` and a simplex of `Δ[m]` extend uniquely to a simplex of `K_{F′}` across the
  ordered sum (`existsUnique_splice`, `uniqueMixedSimplices_joinDiagram`). The faces of a mixed
  simplex along a block of its suffix are computed for every cut family
  (`CutFamily.Simplex.restrict_inl_splitSuffix`, `CutFamily.Simplex.restrict_inr_splitSuffix`).
* The coordinate `joinCoordinate m F : K_{F′} → Δ¹` sends `K` and `N(I)` to `0` and `N([m])` to
  `1`. It is read off the vertices (`joinVertex`, `joinVertexLabel`), and differs from the
  projection of `K_{F′}`, which sends `N(I)` to `1`. Its fibres are `K_F` and `Δ[m]`
  (`exists_eq_comp_joinDiagramHom_map`, `exists_eq_comp_ordinalInclusion`), and both inclusions
  are monomorphisms (`mono_joinDiagramHom_map`, `mono_ordinalInclusion`).

The splice of a simplex `x` of `K_F` and a simplex `y` of `Δ[m]` (`splice`) is the chain of `x`
followed by `y`. It lies in `K′_{X₀}` exactly when `x` lies in `K` or `y` misses a vertex of `[m]`
(`splice_mem_joinBoundary_iff`). On `K ⋆ Δ[m]` the comparison is the cell of `0 → ⋯ → m`
(`map_prefixInclusion_joinComparison`). The second assertion is proved from these facts in
`HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory Limits
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator reindex)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices uniqueMixedSimplices_nerveJoin)
open AugmentedSimplexCategory (inl' inr' inl'_eval inr'_eval)

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

/-! ### Chains of `I ⋆ [m]` -/

section Chains

variable {I : Type u} [SmallCategory I] (m : ℕ)

private theorem inl'_val {a b : ℕ} (i : Fin (a + 1)) :
    ((inl' ⦋a⦌ ⦋b⦌).toOrderHom i).val = i.val := by
  rw [inl'_eval]
  rfl

private theorem inr'_val {a b : ℕ} (j : Fin (b + 1)) :
    ((inr' ⦋a⦌ ⦋b⦌).toOrderHom j).val = a + 1 + j.val := by
  rw [inr'_eval]
  rfl

/-- `[m]` lifted to the universe of `I`. -/
abbrev ordinalULift : Fin (m + 1) ⥤ ULift.{u} (Fin (m + 1)) :=
  Monotone.functor (f := ULift.up) (fun _ _ h ↦ h)

/-- The chain `0 → 1 → ⋯ → m` of `[m] ⊆ I ⋆ [m]`. -/
def ordinalChain : ComposableArrows (JoinOrdinal I m) m :=
  ordinalULift m ⋙ Join.inclRight _ _

/-- The coordinate of `I ⋆ [m]` in `[1]`: `0` on `I` and `1` on `[m]`. -/
def joinLabel (x : JoinOrdinal I m) : Fin 2 :=
  match x with
  | Join.left _ => 0
  | Join.right _ => 1

variable {m}

theorem joinLabel_mono {x y : JoinOrdinal I m} (f : x ⟶ y) : joinLabel m x ≤ joinLabel m y := by
  cases x <;> cases y
  · exact le_rfl
  · exact Fin.zero_le _
  · exact (Join.false_of_right_to_left f).elim
  · exact le_rfl

/-- A chain of `I ⋆ [m]` in `I` comes from a chain of `I`. -/
theorem exists_comp_inclLeft {n : ℕ} (σ : ComposableArrows (JoinOrdinal I m) n)
    (h : ∀ k, joinLabel m (σ.obj k) = 0) :
    ∃ c : ComposableArrows I n, c ⋙ Join.inclLeft _ _ = σ := by
  have h' : ∀ k, ∃ i, (Join.inclLeft I (ULift.{u} (Fin (m + 1)))).obj i = σ.obj k := fun k ↦ by
    have := h k
    revert this
    cases σ.obj k with
    | left i => exact fun _ ↦ ⟨i, rfl⟩
    | right _ => exact fun h ↦ absurd h (by simp [joinLabel])
  choose o ho using h'
  let e := Join.inclLeftFullyFaithful I (ULift.{u} (Fin (m + 1)))
  let c : ComposableArrows I n :=
    { obj := o
      map := fun f ↦ e.preimage (eqToHom (ho _) ≫ σ.map f ≫ eqToHom (ho _).symm)
      map_id := fun _ ↦ e.map_injective (by simp)
      map_comp := fun _ _ ↦ e.map_injective (by simp) }
  exact ⟨c, CategoryTheory.Functor.ext ho fun _ _ _ ↦ by simp [c]⟩

/-- A chain of `I ⋆ [m]` in `[m]` is a reindexing of `0 → ⋯ → m`. -/
theorem exists_reindex_ordinalChain {n : ℕ} (σ : ComposableArrows (JoinOrdinal I m) n)
    (h : ∀ k, joinLabel m (σ.obj k) = 1) :
    ∃ α : Fin (n + 1) →o Fin (m + 1), reindex (ordinalChain m) α = σ := by
  have h' : ∀ k, ∃ j : Fin (m + 1), Join.right (ULift.up j) = σ.obj k := fun k ↦ by
    have := h k
    revert this
    cases σ.obj k with
    | left _ => exact fun h ↦ absurd h (by simp [joinLabel])
    | right j => exact fun _ ↦ ⟨j.down, rfl⟩
  choose o ho using h'
  let e := Join.inclRightFullyFaithful I (ULift.{u} (Fin (m + 1)))
  have mono : Monotone o := fun k k' hk ↦
    (leOfHom (e.preimage (eqToHom (ho k) ≫ σ.map (homOfLE hk) ≫ eqToHom (ho k').symm)) :)
  exact ⟨⟨o, mono⟩, CategoryTheory.Functor.ext ho fun _ _ _ ↦
    Subsingleton.elim (α := ULift (_ ⟶ _)) _ _⟩

/-- A face of a simplex `t : Δ[n] → X` agrees with `z ≫ g` exactly when the simplices do. -/
private theorem face_eq_iff {X Y : SSet.{u}} {n b : ℕ}
    (t : (Δ[n] : SSet.{u}) ⟶ X) (f : ⦋b⦌ ⟶ ⦋n⦌) (g : Y ⟶ X) (z : (Δ[b] : SSet.{u}) ⟶ Y) :
    SSet.stdSimplex.map f ≫ t = z ≫ g ↔
      X.map f.op (SSet.yonedaEquiv t) = g.app _ (SSet.yonedaEquiv z) := by
  rw [← SSet.yonedaEquiv.apply_eq_iff_eq, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]

variable (m) in
/-- Two chains of `I` and `[m]` concatenate uniquely to a chain of `I ⋆ [m]`. -/
theorem existsUnique_joinChain {a q : ℕ} (c : ComposableArrows I a)
    (d : ComposableArrows (ULift.{u} (Fin (m + 1))) q) :
    ∃! σ : ComposableArrows (JoinOrdinal I m) (a + q + 1),
      reindex σ (inl' ⦋a⦌ ⦋q⦌).toOrderHom = c ⋙ Join.inclLeft _ _ ∧
        reindex σ (inr' ⦋a⦌ ⦋q⦌).toOrderHom = d ⋙ Join.inclRight _ _ := by
  obtain ⟨t, ⟨h₁, h₂⟩, hu⟩ := uniqueMixedSimplices_nerveJoin I (ULift.{u} (Fin (m + 1)))
    (SSet.yonedaEquiv.symm c) (SSet.yonedaEquiv.symm d)
  refine ⟨SSet.yonedaEquiv t, ⟨(face_eq_iff _ _ _ _).1 h₁, (face_eq_iff _ _ _ _).1 h₂⟩,
    fun σ ⟨h₁', h₂'⟩ ↦ ?_⟩
  obtain ⟨τ, rfl⟩ :=
    (SSet.yonedaEquiv (X := nerve (JoinOrdinal I m)) (n := ⦋a + q + 1⦌)).surjective σ
  rw [hu τ ⟨(face_eq_iff _ _ _ _).2 h₁', (face_eq_iff _ _ _ _).2 h₂'⟩]

variable (m) in
/-- The concatenation of a chain of `I` and a chain of `[m]`. -/
def joinChain {a q : ℕ} (c : ComposableArrows I a)
    (d : ComposableArrows (ULift.{u} (Fin (m + 1))) q) :
    ComposableArrows (JoinOrdinal I m) (a + q + 1) :=
  (existsUnique_joinChain m c d).exists.choose

theorem reindex_inl'_joinChain {a q : ℕ} (c : ComposableArrows I a)
    (d : ComposableArrows (ULift.{u} (Fin (m + 1))) q) :
    reindex (joinChain m c d) (inl' ⦋a⦌ ⦋q⦌).toOrderHom = c ⋙ Join.inclLeft _ _ :=
  (existsUnique_joinChain m c d).exists.choose_spec.1

theorem reindex_inr'_joinChain {a q : ℕ} (c : ComposableArrows I a)
    (d : ComposableArrows (ULift.{u} (Fin (m + 1))) q) :
    reindex (joinChain m c d) (inr' ⦋a⦌ ⦋q⦌).toOrderHom = d ⋙ Join.inclRight _ _ :=
  (existsUnique_joinChain m c d).exists.choose_spec.2

theorem eq_joinChain {a q : ℕ} {c : ComposableArrows I a}
    {d : ComposableArrows (ULift.{u} (Fin (m + 1))) q} (σ : ComposableArrows (JoinOrdinal I m) _)
    (h₁ : reindex σ (inl' ⦋a⦌ ⦋q⦌).toOrderHom = c ⋙ Join.inclLeft _ _)
    (h₂ : reindex σ (inr' ⦋a⦌ ⦋q⦌).toOrderHom = d ⋙ Join.inclRight _ _) : σ = joinChain m c d :=
  (existsUnique_joinChain m c d).unique ⟨h₁, h₂⟩ (existsUnique_joinChain m c d).exists.choose_spec

theorem joinChain_obj_zero {a q : ℕ} (c : ComposableArrows I a)
    (d : ComposableArrows (ULift.{u} (Fin (m + 1))) q) :
    (joinChain m c d).obj 0 = .left (c.obj 0) := by
  have h := Functor.congr_obj (reindex_inl'_joinChain c d) 0
  change (joinChain m c d).obj ((inl' ⦋a⦌ ⦋q⦌).toOrderHom 0) = _ at h
  rwa [show (inl' ⦋a⦌ ⦋q⦌).toOrderHom 0 = 0 from Fin.ext (inl'_val _)] at h

end Chains

/-! ### Faces of mixed simplices along a block of the suffix -/

namespace CutFamily

variable {D : CutFamily.{u}}

/-- The face of a mixed simplex along `inl'`, when the cut lies before the end of `inl'`. -/
theorem Simplex.restrict_inl_splitSuffix {a b q : ℕ} (x : D.Data (.mixed a (b + q + 1)))
    (h : (Shape.mixed a (b + q + 1)).total = a + b + 1 + q + 1 + 1) :
    (⟨.mixed a (b + q + 1), h, x⟩ : D.Simplex (a + b + 1 + q + 1)).restrict
      (inl' ⦋a + b + 1⦌ ⦋q⦌).toOrderHom =
        ⟨.mixed a b, by simp only [Shape.total, Shape.frontCount, Shape.backCount]; omega,
          D.act (⟨OrderHom.id, (inl' ⦋b⦌ ⦋q⦌).toOrderHom⟩ :
            BlockOperator (.mixed a b) (.mixed a (b + q + 1))) x⟩ :=
  Simplex.restrict_of_operator (⟨.mixed a (b + q + 1), h, x⟩ : D.Simplex _) (new := .mixed a b)
    ⟨OrderHom.id, (inl' ⦋b⦌ ⦋q⦌).toOrderHom⟩
    (by simp only [Shape.total, Shape.frontCount, Shape.backCount]; omega) _ fun i ↦ by
      induction i using Fin.addCases with
      | left i =>
        rw [BlockOperator.toOrderHom_front, inl'_val]
        rfl
      | right j =>
        rw [BlockOperator.toOrderHom_back, inl'_val]
        dsimp only
        rw [Fin.val_natAdd, inl'_val]
        simp only [Fin.val_cast, Fin.val_natAdd]

/-- The face of a mixed simplex along `inr'`, when the cut lies before the start of `inr'`. -/
theorem Simplex.restrict_inr_splitSuffix {a b q : ℕ} (x : D.Data (.mixed a (b + q + 1)))
    (h : (Shape.mixed a (b + q + 1)).total = a + b + 1 + q + 1 + 1) :
    (⟨.mixed a (b + q + 1), h, x⟩ : D.Simplex (a + b + 1 + q + 1)).restrict
      (inr' ⦋a + b + 1⦌ ⦋q⦌).toOrderHom = ⟨.rightOnly q, Nat.zero_add _,
        D.act (⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, (inr' ⦋b⦌ ⦋q⦌).toOrderHom⟩ :
          BlockOperator (.rightOnly q) (.mixed a (b + q + 1))) x⟩ :=
  Simplex.restrict_of_operator (⟨.mixed a (b + q + 1), h, x⟩ : D.Simplex _) (new := .rightOnly q)
    ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, (inr' ⦋b⦌ ⦋q⦌).toOrderHom⟩ (Nat.zero_add _) _ fun i ↦ by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right j =>
        rw [BlockOperator.toOrderHom_back, inr'_val]
        dsimp only
        rw [Fin.val_natAdd, inr'_val]
        simp only [Fin.val_cast, Fin.val_natAdd, Shape.frontCount]
        omega

end CutFamily

/-! ### The comparison `K_F ⋆ Δ[m] → K_{F′}` -/

section Comparison

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

/-- The inclusion `Δ[m] → K_{F′}` of the simplices of the chain `[m]`. -/
def ordinalInclusion : (Δ[m] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F) :=
  concreteJoinInr ≫ cellMap (joinDiagram m F) (ordinalChain m)

/-- The vertex `v` of a simplex of `K_{F′}`. -/
abbrev joinVertex {n : ℕ} (t : (decompositionSSet (joinDiagram m F)) _⦋n⦌) (v : Fin (n + 1)) :
    (decompositionSSet (joinDiagram m F)) _⦋0⦌ :=
  (decompositionSSet (joinDiagram m F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op t

/-- The coordinate in `[1]` of a vertex of `K_{F′}`: `0` on `K` and on `I`, `1` on `[m]`. -/
def joinVertexLabel (z : (decompositionSSet (joinDiagram m F)) _⦋0⦌) : Fin 2 :=
  match z with
  | ⟨.rightOnly _, _, c⟩ => joinLabel m ((c : ComposableArrows (JoinOrdinal I m) _).obj 0)
  | _ => 0

variable {m F}

theorem joinVertex_map {n n' : ℕ} (t : (decompositionSSet (joinDiagram m F)) _⦋n⦌)
    (f : ⦋n'⦌ ⟶ ⦋n⦌) (v : Fin (n' + 1)) :
    joinVertex m F ((decompositionSSet (joinDiagram m F)).map f.op t) v =
      joinVertex m F t (f.toOrderHom v) := by
  change (decompositionSSet _).map _ ((decompositionSSet _).map _ t) =
    (decompositionSSet _).map _ t
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem joinVertex_rightOnly {n : ℕ} (σ : (cutFamily (joinDiagram m F)).Data (.rightOnly n))
    (v : Fin (n + 1)) :
    joinVertex m F ⟨.rightOnly n, Nat.zero_add _, σ⟩ v =
      vertex (joinDiagram m F) ((σ : ComposableArrows (JoinOrdinal I m) n).obj v) :=
  (CutFamily.Simplex.restrict_rightOnly (D := cutFamily (joinDiagram m F)) σ _).trans
    (congrArg (CutFamily.Simplex.mk _ _) (ComposableArrows.ext₀ rfl))

theorem joinVertexLabel_vertex (x : JoinOrdinal I m) :
    joinVertexLabel m F (vertex (joinDiagram m F) x) = joinLabel m x := rfl

theorem joinVertexLabel_leftOnly {n : ℕ} (e : (cutFamily (joinDiagram m F)).Data (.leftOnly n))
    (v : Fin (n + 1)) : joinVertexLabel m F (joinVertex m F ⟨.leftOnly n, rfl, e⟩ v) = 0 :=
  congrArg (joinVertexLabel m F) (CutFamily.Simplex.restrict_leftOnly (D := cutFamily _) e _)

/-- Every vertex of `[a] ⋆ [b]` lies in one of the two blocks. -/
theorem exists_inl'_or_inr' {a b : ℕ} (v : Fin (a + b + 1 + 1)) :
    (∃ i, (inl' ⦋a⦌ ⦋b⦌).toOrderHom i = v) ∨ ∃ j, (inr' ⦋a⦌ ⦋b⦌).toOrderHom j = v := by
  by_cases h : v.val < a + 1
  · exact Or.inl ⟨⟨v, h⟩, Fin.ext (inl'_val _)⟩
  · refine Or.inr ⟨⟨v.val - (a + 1), by change _ < b + 1; omega⟩, Fin.ext ?_⟩
    rw [inr'_val]
    change a + 1 + (v.val - (a + 1)) = v.val
    omega

theorem joinVertexLabel_mixed_inl {a b : ℕ}
    (x : (cutFamily (joinDiagram m F)).Data (.mixed a b))
    (h : (Shape.mixed a b).total = a + b + 1 + 1) (i : Fin (a + 1)) :
    joinVertexLabel m F (joinVertex m F ⟨.mixed a b, h, x⟩ ((inl' ⦋a⦌ ⦋b⦌).toOrderHom i)) = 0 :=
  (congrArg (joinVertexLabel m F) (joinVertex_map _ (inl' ⦋a⦌ ⦋b⦌) i)).symm.trans
    ((congrArg (fun z ↦ joinVertexLabel m F (joinVertex m F z i))
      (restrict_inl_mixed (joinDiagram m F) x h)).trans (joinVertexLabel_leftOnly _ _))

theorem joinVertex_mixed_inr {a b : ℕ} (x : (cutFamily (joinDiagram m F)).Data (.mixed a b))
    (h : (Shape.mixed a b).total = a + b + 1 + 1) (j : Fin (b + 1)) :
    joinVertex m F ⟨.mixed a b, h, x⟩ ((inr' ⦋a⦌ ⦋b⦌).toOrderHom j) =
      vertex (joinDiagram m F) ((x : MixedData (joinDiagram m F) a b).chain.obj j) :=
  (joinVertex_map _ (inr' ⦋a⦌ ⦋b⦌) j).symm.trans
    ((congrArg (fun z ↦ joinVertex m F z j) (restrict_inr_mixed (joinDiagram m F) x h)).trans
      (joinVertex_rightOnly _ j))

theorem joinVertexLabel_mono {n : ℕ} (t : (decompositionSSet (joinDiagram m F)) _⦋n⦌)
    {v w : Fin (n + 1)} (hvw : v ≤ w) :
    joinVertexLabel m F (joinVertex m F t v) ≤ joinVertexLabel m F (joinVertex m F t w) := by
  obtain ⟨s, hs, d⟩ := t
  cases s with
  | leftOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    rw [joinVertexLabel_leftOnly]
    exact Fin.zero_le _
  | rightOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    rw [joinVertex_rightOnly, joinVertex_rightOnly]
    exact joinLabel_mono ((d : ComposableArrows (JoinOrdinal I m) n).map (homOfLE hvw))
  | mixed a b =>
    obtain rfl : n = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    rcases exists_inl'_or_inr' v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [joinVertexLabel_mixed_inl]
      exact Fin.zero_le _
    rcases exists_inl'_or_inr' w with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · have := Fin.le_def.1 hvw
      rw [inl'_val, inr'_val] at this
      omega
    · rw [joinVertex_mixed_inr, joinVertex_mixed_inr]
      refine joinLabel_mono ((d : MixedData (joinDiagram m F) a b).chain.map (homOfLE ?_))
      have := Fin.le_def.1 hvw
      rw [inr'_val, inr'_val] at this
      exact Fin.le_def.2 (by omega)

variable (m F) in
/-- The coordinate `K_{F′} → Δ¹`, with `K` and `N(I)` over the vertex `0` and `N([m])` over the
vertex `1`. It differs from the projection of `K_{F′}`, which sends `N(I)` to `1`. -/
def joinCoordinate : decompositionSSet (joinDiagram m F) ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun t ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun v ↦ joinVertexLabel m F (joinVertex m F t v), fun _ _ h ↦ joinVertexLabel_mono t h⟩)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t ↦ SSet.stdSimplex.ext _ _ fun v ↦
    congrArg (joinVertexLabel m F) (joinVertex_map t f.unop v)

theorem joinVertexLabel_of_comp_joinCoordinate {n : ℕ}
    (w : (Δ[n] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F)) {i : Fin 2}
    (hw : w ≫ joinCoordinate m F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
    (v : Fin (n + 1)) : joinVertexLabel m F (joinVertex m F (SSet.yonedaEquiv w) v) = i :=
  congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z v) (congrArg SSet.yonedaEquiv hw)

theorem joinDiagramHom_map_comp_joinCoordinate :
    (joinDiagramHom m F).map ≫ joinCoordinate m F =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    SSet.stdSimplex.ext _ _ fun v ↦ ?_)
  change joinVertexLabel m F ((decompositionSSet (joinDiagram m F)).map _
    ((joinDiagramHom m F).map.app _ x)) = 0
  rw [← NatTrans.naturality_apply]
  generalize (decompositionSSet F).map _ x = z
  obtain ⟨s, hs, d⟩ := z
  cases s with
  | leftOnly _ => rfl
  | rightOnly _ => rfl
  | mixed _ _ => simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega

theorem ordinalInclusion_comp_joinCoordinate :
    ordinalInclusion m F ≫ joinCoordinate m F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    SSet.stdSimplex.ext _ _ fun v ↦ congrArg (joinVertexLabel m F) (joinVertex_rightOnly _ v))

/-- A map `Δⁿ → Y` factors through `f : X → Y` when its simplex is in the image of `f`. -/
private theorem exists_eq_comp_of_app {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (w : (Δ[n] : SSet.{u}) ⟶ Y)
    (h : ∃ x, f.app _ x = SSet.yonedaEquiv w) : ∃ x, w = x ≫ f := by
  obtain ⟨x, hx⟩ := h
  exact ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx])⟩

/-- A simplex of `K_{F′}` over the vertex `0` of `Δ¹` lies in `K_F`. -/
theorem exists_eq_comp_joinDiagramHom_map {n : ℕ}
    (w : (Δ[n] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F))
    (hw : w ≫ joinCoordinate m F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x, w = x ≫ (joinDiagramHom m F).map := by
  have hv := joinVertexLabel_of_comp_joinCoordinate w hw
  refine exists_eq_comp_of_app _ w ?_
  generalize SSet.yonedaEquiv w = t at hv
  obtain ⟨s, hs, d⟩ := t
  cases s with
  | leftOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact ⟨⟨.leftOnly n, rfl, d⟩, rfl⟩
  | rightOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, rfl⟩ := exists_comp_inclLeft d fun v ↦ by
      rw [← hv v, joinVertex_rightOnly]
      rfl
    exact ⟨⟨.rightOnly n, hs, c⟩, rfl⟩
  | mixed a b =>
    obtain rfl : n = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, hc⟩ := exists_comp_inclLeft (d : MixedData (joinDiagram m F) a b).chain fun j ↦ by
      rw [← hv ((inr' ⦋a⦌ ⦋b⦌).toOrderHom j), joinVertex_mixed_inr]
      rfl
    obtain ⟨σ, e⟩ := d
    change c ⋙ _ = σ at hc
    subst hc
    exact ⟨⟨.mixed a b, hs, ⟨c, e⟩⟩, rfl⟩

/-- A simplex of `K_{F′}` over the vertex `1` of `Δ¹` lies in `Δ[m]`. -/
theorem exists_eq_comp_ordinalInclusion {n : ℕ}
    (w : (Δ[n] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F))
    (hw : w ≫ joinCoordinate m F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    ∃ y, w = y ≫ ordinalInclusion m F := by
  have hv := joinVertexLabel_of_comp_joinCoordinate w hw
  refine exists_eq_comp_of_app _ w ?_
  generalize SSet.yonedaEquiv w = t at hv
  obtain ⟨s, hs, d⟩ := t
  cases s with
  | leftOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact absurd ((joinVertexLabel_leftOnly d 0).symm.trans (hv 0)) (by decide)
  | rightOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨α, rfl⟩ := exists_reindex_ordinalChain d fun v ↦ by
      rw [← hv v, joinVertex_rightOnly]
      rfl
    exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom α), rfl⟩
  | mixed a b =>
    obtain rfl : n = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact absurd ((joinVertexLabel_mixed_inl d hs 0).symm.trans (hv _)) (by decide)

theorem comp_inclLeft_injective {n : ℕ} {c c' : ComposableArrows I n}
    (h : c ⋙ Join.inclLeft I (ULift.{u} (Fin (m + 1))) = c' ⋙ Join.inclLeft _ _) : c = c' := by
  have ho : ∀ k, c.obj k = c'.obj k := fun k ↦ Join.left.inj (Functor.congr_obj h k)
  refine CategoryTheory.Functor.ext ho fun k k' f ↦
    (Join.inclLeftFullyFaithful I (ULift.{u} (Fin (m + 1)))).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

instance mono_joinDiagramHom_map : Mono (joinDiagramHom m F).map := by
  refine (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  rintro ⟨s, hs, d⟩ ⟨s', hs', d'⟩ h
  obtain ⟨rfl, hd⟩ := CutFamily.Simplex.mk.inj h
  refine congrArg (CutFamily.Simplex.mk (D := cutFamily F) s hs) ?_
  cases s with
  | leftOnly _ => exact eq_of_heq hd
  | rightOnly _ => exact comp_inclLeft_injective (eq_of_heq hd)
  | mixed _ _ =>
    obtain ⟨c, e⟩ := d
    obtain ⟨c', e'⟩ := d'
    obtain ⟨hc, he⟩ := MixedData.mk.inj (eq_of_heq hd)
    obtain rfl := comp_inclLeft_injective hc
    exact congrArg (MixedData.mk c) (eq_of_heq he)

instance mono_ordinalInclusion : Mono (ordinalInclusion m F) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  intro y y' h
  have hc := eq_of_heq (CutFamily.Simplex.mk.inj h).2
  exact SSet.stdSimplex.ext _ _ fun k ↦ ULift.up_injective (Join.right.inj
    (Functor.congr_obj (hc : reindex (ordinalChain m) _ = reindex (ordinalChain m) _) k))

end Comparison

/-! ### The mixed simplices of `K_{F′}` -/

section Splice

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] {m : ℕ} {F : I ⥤ Over K}

/-- The splice of a simplex `x` of `K_F` and a simplex `y` of `Δ[m]`: the simplex of `K_{F′}`
across their ordered sum. Its chain is the chain of `x`, if any, followed by `y`. -/
def splice {p q : ℕ} (x : (cutFamily F).Simplex p) (y : Fin (q + 1) →o Fin (m + 1)) :
    (cutFamily (joinDiagram m F)).Simplex (p + q + 1) :=
  match x with
  | ⟨.leftOnly k, h, e⟩ =>
    ⟨.mixed k q, by simp only [Shape.total, Shape.frontCount, Shape.backCount] at h ⊢; omega,
      (⟨reindex (ordinalChain m) y, e⟩ : MixedData (joinDiagram m F) k q)⟩
  | ⟨.rightOnly k, h, c⟩ =>
    ⟨.rightOnly (k + q + 1), by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at h ⊢; omega,
      joinChain m c (y.monotone.functor ⋙ ordinalULift m)⟩
  | ⟨.mixed a b, h, ⟨c, e⟩⟩ =>
    ⟨.mixed a (b + q + 1), by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at h ⊢; omega,
      ⟨joinChain m c (y.monotone.functor ⋙ ordinalULift m),
        cast (congrArg (fun z ↦ ((joinDiagram m F).obj z).left _⦋a⦌)
          (joinChain_obj_zero c (y.monotone.functor ⋙ ordinalULift m)).symm) e⟩⟩

/-- Restricting a lift along the prefix block of a split suffix does not change it. -/
private theorem chainMap_restrict_heq {a b q : ℕ}
    (σ : ComposableArrows (JoinOrdinal I m) (b + q + 1))
    (e : ((joinDiagram m F).obj (σ.obj 0)).left _⦋a⦌) :
    HEq ((chainMap (joinDiagram m F) σ (Fin.zero_le ((inl' ⦋b⦌ ⦋q⦌).toOrderHom 0))).app _
      (((joinDiagram m F).obj (σ.obj 0)).left.map (mkHom OrderHom.id).op e)) e :=
  (chainMap_app_heq σ (Fin.ext (inl'_val 0)) _).trans (heq_of_eq (by
    change ((joinDiagram m F).obj (σ.obj 0)).left.map (𝟙 ⦋a⦌).op e = e
    rw [op_id, Functor.map_id_apply]))

/-- The face of the splice of `x` and `y` on its first `p + 1` vertices is `x`, included in
`K_{F′}`. -/
theorem splice_restrict_inl {p q : ℕ} (x : (cutFamily F).Simplex p)
    (y : Fin (q + 1) →o Fin (m + 1)) :
    (splice x y).restrict (inl' ⦋p⦌ ⦋q⦌).toOrderHom = (joinDiagramHom m F).map.app (op ⦋p⦌) x := by
  obtain ⟨s, hs, dat⟩ := x
  cases s with
  | leftOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact restrict_inl_mixed _ _ _
  | rightOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact (CutFamily.Simplex.restrict_rightOnly (D := cutFamily _) _ _).trans
      (congrArg (CutFamily.Simplex.mk _ _) (reindex_inl'_joinChain dat _))
  | mixed a b =>
    obtain rfl : p = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, e⟩ := dat
    exact (CutFamily.Simplex.restrict_inl_splitSuffix (D := cutFamily (joinDiagram m F)) _ _).trans
      (congrArg (CutFamily.Simplex.mk _ _) (MixedData.ext_of_heq _ (reindex_inl'_joinChain c _)
        ((chainMap_restrict_heq _ _).trans (cast_heq _ _))))

/-- The face of the splice of `x` and `y` on its last `q + 1` vertices is `y`, read as the
chain `0 → ⋯ → m` reindexed along `y`. -/
theorem splice_restrict_inr {p q : ℕ} (x : (cutFamily F).Simplex p)
    (y : Fin (q + 1) →o Fin (m + 1)) :
    (splice x y).restrict (inr' ⦋p⦌ ⦋q⦌).toOrderHom =
      ⟨.rightOnly q, Nat.zero_add _, reindex (ordinalChain m) y⟩ := by
  obtain ⟨s, hs, dat⟩ := x
  cases s with
  | leftOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact restrict_inr_mixed _ _ _
  | rightOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact (CutFamily.Simplex.restrict_rightOnly (D := cutFamily _) _ _).trans
      (congrArg (CutFamily.Simplex.mk _ _) (reindex_inr'_joinChain dat _))
  | mixed a b =>
    obtain rfl : p = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, e⟩ := dat
    exact (CutFamily.Simplex.restrict_inr_splitSuffix (D := cutFamily (joinDiagram m F)) _ _).trans
      (congrArg (CutFamily.Simplex.mk _ _) (reindex_inr'_joinChain c _))

/-- A simplex of `K_{F′}` with the two faces of a splice is the splice. -/
theorem eq_splice {p q : ℕ} (x : (cutFamily F).Simplex p) (y : Fin (q + 1) →o Fin (m + 1))
    (t : (cutFamily (joinDiagram m F)).Simplex (p + q + 1))
    (h₁ : t.restrict (inl' ⦋p⦌ ⦋q⦌).toOrderHom = (joinDiagramHom m F).map.app (op ⦋p⦌) x)
    (h₂ : t.restrict (inr' ⦋p⦌ ⦋q⦌).toOrderHom =
      ⟨.rightOnly q, Nat.zero_add _, reindex (ordinalChain m) y⟩) : t = splice x y := by
  let d : ComposableArrows (ULift.{u} (Fin (m + 1))) q := y.monotone.functor ⋙ ordinalULift m
  obtain ⟨s, hs, dat⟩ := x
  obtain ⟨s', hs', dat'⟩ := t
  cases s with
  | leftOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain rfl : s' = .mixed p q := CutFamily.Simplex.shape_eq_mixed _
      (congrArg CutFamily.Simplex.shape h₁) (congrArg CutFamily.Simplex.shape h₂)
    rw [CutFamily.Simplex.restrict_inr_mixed] at h₂
    rw [CutFamily.Simplex.restrict_inl_mixed] at h₁
    obtain ⟨σ', e'⟩ := dat'
    obtain rfl : σ' = reindex (ordinalChain m) y := eq_of_heq (CutFamily.Simplex.mk.inj h₂).2
    have he := eq_of_heq (CutFamily.Simplex.mk.inj h₁).2
    change K.map (𝟙 ⦋p⦌).op e' = dat at he
    rw [op_id, K.map_id] at he
    obtain rfl : e' = dat := he
    rfl
  | rightOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    have h0 := mt (CutFamily.Simplex.lt_frontCount_iff_of_restrict h₁ 0).2 (Nat.lt_irrefl 0)
    rw [inl'_val, Fin.val_zero] at h0
    dsimp only at h0
    obtain rfl : s' = .rightOnly (p + q + 1) := Shape.eq_of_counts (show s'.frontCount = 0 by omega)
      (show s'.backCount = p + q + 1 + 1 by simp only [Shape.total] at hs'; omega)
    rw [CutFamily.Simplex.restrict_rightOnly] at h₁ h₂
    exact congrArg (CutFamily.Simplex.mk _ _) (eq_joinChain (c := dat) (d := d) _
      (eq_of_heq (CutFamily.Simplex.mk.inj h₁).2) (eq_of_heq (CutFamily.Simplex.mk.inj h₂).2))
  | mixed a b =>
    obtain rfl : p = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, e⟩ := dat
    have ha := (CutFamily.Simplex.lt_frontCount_iff_of_restrict h₁
      ⟨a, by change a < a + b + 1 + 1; omega⟩).1 (Nat.lt_succ_self a)
    have hb := mt (CutFamily.Simplex.lt_frontCount_iff_of_restrict h₁
      ⟨a + 1, by change a + 1 < a + b + 1 + 1; omega⟩).2 (Nat.lt_irrefl _)
    rw [inl'_val] at ha hb
    dsimp only at ha hb
    obtain rfl : s' = .mixed a (b + q + 1) := Shape.eq_of_counts
      (show s'.frontCount = a + 1 by omega)
      (show s'.backCount = b + q + 1 + 1 by simp only [Shape.total] at hs'; omega)
    rw [CutFamily.Simplex.restrict_inl_splitSuffix] at h₁
    rw [CutFamily.Simplex.restrict_inr_splitSuffix] at h₂
    obtain ⟨σ', e'⟩ := dat'
    obtain ⟨hc, he⟩ := MixedData.mk.inj (eq_of_heq (CutFamily.Simplex.mk.inj h₁).2)
    have hσ : σ' = joinChain m c d :=
      eq_joinChain (c := c) (d := d) σ' hc (eq_of_heq (CutFamily.Simplex.mk.inj h₂).2)
    subst hσ
    exact congrArg (CutFamily.Simplex.mk _ _) (congrArg (MixedData.mk _)
      (eq_of_heq (((chainMap_restrict_heq _ e').symm.trans he).trans (cast_heq _ _).symm)))

variable (m F) in
/-- A simplex of `K_F` and a simplex of `Δ[m]` extend uniquely across the ordered sum to a
simplex of `K_{F′}`, their splice. -/
theorem existsUnique_splice {p q : ℕ} (x : (cutFamily F).Simplex p)
    (y : Fin (q + 1) →o Fin (m + 1)) :
    ∃! t : (cutFamily (joinDiagram m F)).Simplex (p + q + 1),
      t.restrict (inl' ⦋p⦌ ⦋q⦌).toOrderHom = (joinDiagramHom m F).map.app (op ⦋p⦌) x ∧
        t.restrict (inr' ⦋p⦌ ⦋q⦌).toOrderHom =
          ⟨.rightOnly q, Nat.zero_add _, reindex (ordinalChain m) y⟩ :=
  ⟨splice x y, ⟨splice_restrict_inl x y, splice_restrict_inr x y⟩,
    fun t ⟨h₁, h₂⟩ ↦ eq_splice x y t h₁ h₂⟩

/-- The concatenation of a chain of `I` with a chain `y` of `[m]` lies in `X₀` exactly when `y`
misses a vertex of `[m]`. -/
theorem joinChain_mem_joinBoundary_iff {a q : ℕ} (c : ComposableArrows I a)
    (y : Fin (q + 1) →o Fin (m + 1)) :
    joinChain m c (y.monotone.functor ⋙ ordinalULift m) ∈
      (joinBoundary I m).obj (op ⦋a + q + 1⦌) ↔ ¬ Function.Surjective y := by
  have hl := Functor.congr_obj (reindex_inl'_joinChain c (y.monotone.functor ⋙ ordinalULift m))
  have hr := Functor.congr_obj (reindex_inr'_joinChain c (y.monotone.functor ⋙ ordinalULift m))
  constructor
  · rintro (h | ⟨j, h⟩) hs
    · obtain ⟨j, hj⟩ := h ((inl' ⦋a⦌ ⦋q⦌).toOrderHom 0)
      exact absurd ((hl 0).symm.trans hj) (by simp)
    · obtain ⟨k, hk⟩ := hs j.down
      exact h _ ((hr k).trans (congrArg (fun z ↦ Join.right (ULift.up z)) hk))
  · intro hs
    obtain ⟨j, hj⟩ : ∃ j, ∀ k, y k ≠ j := by
      by_contra h
      push Not at h
      exact hs h
    refine Or.inr ⟨⟨j⟩, fun v hv ↦ ?_⟩
    rcases exists_inl'_or_inr' v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact absurd ((hl i).symm.trans hv) (by simp)
    · exact hj k (congrArg ULift.down (Join.right.inj ((hr k).symm.trans hv)))

/-- The splice of `x` and `y` lies in `K′_{X₀}` exactly when `x` lies in `K` or `y` misses a
vertex of `[m]`. -/
theorem splice_mem_joinBoundary_iff {p q : ℕ} (x : (cutFamily F).Simplex p)
    (y : Fin (q + 1) →o Fin (m + 1)) :
    splice x y ∈ (decompositionSubcomplex (joinDiagram m F) (joinBoundary I m)).obj
      (op ⦋p + q + 1⦌) ↔ x.shape = .leftOnly p ∨ ¬ Function.Surjective y := by
  obtain ⟨s, hs, dat⟩ := x
  cases s with
  | leftOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact iff_of_true (Or.inl fun _ ↦ ⟨_, rfl⟩) (Or.inl rfl)
  | rightOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact (joinChain_mem_joinBoundary_iff (dat : ComposableArrows I p) y).trans (by simp)
  | mixed a b =>
    obtain rfl : p = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, e⟩ := dat
    exact (joinChain_mem_joinBoundary_iff c y).trans (by simp)

end Splice

/-! ### `K_F ⋆ Δ[m] ≅ K_{F′}` -/

section Iso

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (m : ℕ) (F : I ⥤ Over K)

/-- The pairs of a simplex of `K_F` and a simplex of `Δ[m]` extend uniquely to simplices of
`K_{F′}`: the recognition criterion for the join `K_F ⋆ Δ[m]`. -/
theorem uniqueMixedSimplices_joinDiagram :
    UniqueMixedSimplices (joinDiagramHom m F).map (ordinalInclusion m F) := by
  intro p q x y
  obtain ⟨t, ⟨h₁, h₂⟩, hu⟩ := existsUnique_splice m F (SSet.yonedaEquiv x)
    (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv y))
  let e := SSet.yonedaEquiv (X := decompositionSSet (joinDiagram m F)) (n := ⦋p + q + 1⦌)
  have ht : e (e.symm t) = t := e.apply_symm_apply t
  refine ⟨e.symm t, ⟨(face_eq_iff _ _ _ _).2 ?_, (face_eq_iff _ _ _ _).2 ?_⟩,
    fun t' ⟨h₁', h₂'⟩ ↦ e.injective ?_⟩
  · change (e (e.symm t)).restrict _ = _
    rw [ht]
    exact h₁
  · change (e (e.symm t)).restrict _ = _
    rw [ht]
    exact h₂
  · rw [ht]
    exact hu _ ⟨(face_eq_iff _ _ _ _).1 h₁', (face_eq_iff _ _ _ _).1 h₂'⟩

/-- The comparison `K_F ⋆ Δ[m] → K_{F′}`, extending the inclusions of `K_F` and of `Δ[m]`. -/
def joinComparison :
    simplicialJoin (decompositionSSet F) Δ[m] ⟶ decompositionSSet (joinDiagram m F) :=
  Classical.choose (uniqueMixedSimplices_joinDiagram m F).existsUnique.exists

theorem simplicialJoinInl_joinComparison :
    simplicialJoinInl _ _ ≫ joinComparison m F = (joinDiagramHom m F).map :=
  (Classical.choose_spec (uniqueMixedSimplices_joinDiagram m F).existsUnique.exists).1

theorem simplicialJoinInr_joinComparison :
    simplicialJoinInr _ _ ≫ joinComparison m F = ordinalInclusion m F :=
  (Classical.choose_spec (uniqueMixedSimplices_joinDiagram m F).existsUnique.exists).2

/-- `K_F ⋆ Δ[m]` is the decomposition simplicial set of the diagram `F′` on `I ⋆ [m]`. -/
instance isIso_joinComparison : IsIso (joinComparison m F) :=
  (uniqueMixedSimplices_joinDiagram m F).isIso (joinCoordinate m F)
    joinDiagramHom_map_comp_joinCoordinate ordinalInclusion_comp_joinCoordinate
    (fun _ w hw ↦ exists_eq_comp_joinDiagramHom_map w hw)
    (fun _ w hw ↦ exists_eq_comp_ordinalInclusion w hw) _
    (simplicialJoinInl_joinComparison m F) (simplicialJoinInr_joinComparison m F)

/-- `K_F ⋆ Δ[m] ≅ K_{F′}`. -/
def simplexJoinIso :
    simplicialJoin (decompositionSSet F) Δ[m] ≅ decompositionSSet (joinDiagram m F) :=
  asIso (joinComparison m F)

/-- On `K ⋆ Δ[m]` the comparison is the cell of the chain `0 → ⋯ → m` of `I ⋆ [m]`. -/
theorem map_prefixInclusion_joinComparison :
    simplicialJoinBifunctor.map (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ joinComparison m F =
      concreteJoinComparison K Δ[m] ≫ cellMap (joinDiagram m F) (ordinalChain m) := by
  have hu : UniqueMixedSimplices (prefixInclusion F ≫ (joinDiagramHom m F).map)
      (ordinalInclusion m F) := fun _ _ x y ↦ by
    simpa only [Category.assoc] using uniqueMixedSimplices_joinDiagram m F (x ≫ prefixInclusion F) y
  have h₁ : simplicialJoinInl K Δ[m] ≫ simplicialJoinBifunctor.map
      (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ joinComparison m F =
        prefixInclusion F ≫ (joinDiagramHom m F).map := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_joinComparison]
  have h₂ : simplicialJoinInr K Δ[m] ≫ simplicialJoinBifunctor.map
      (prefixInclusion F ×ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ joinComparison m F = ordinalInclusion m F := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinInr_joinComparison]
  exact hu.existsUnique.unique ⟨h₁, h₂⟩
    ⟨(congrArg (· ≫ cellMap (joinDiagram m F) (ordinalChain m))
      (simplicialJoinInl_concreteJoinComparison (L := K) (Y := Δ[m]))).trans rfl,
    congrArg (· ≫ cellMap (joinDiagram m F) (ordinalChain m))
      (simplicialJoinInr_concreteJoinComparison (L := K) (Y := Δ[m]))⟩

end Iso

end

end HigherToposTheory.DiagramDecomposition
