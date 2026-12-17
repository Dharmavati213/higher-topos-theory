module

public import HigherToposTheory.Chapter4.DiagramDecompositionOrdinalJoin
public import HigherToposTheory.Chapter4.InitialSimplexUndercategory
public import LeanFormalizations.Quasicategories.NerveJoin

/-!
# The join of the decomposition simplicial set with a simplex

[HTT Proposition 4.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=267), printed
pp. 249–250 (April 9, 2017). The Book's variant route for the second assertion turns a lifting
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
  (`CutFamily.Simplex.restrict_mixed_inl'`, `CutFamily.Simplex.restrict_mixed_inr'`).
* The coordinate `joinCoordinate m F : K_{F′} → Δ¹` sends `K` and `N(I)` to `0` and `N([m])` to
  `1`. It is read off the vertices (`vertexAt`, `vertexLabel`), and differs from the projection
  of `K_{F′}`, which sends `N(I)` to `1`. Its fibres are `K_F` and `Δ[m]`
  (`exists_eq_comp_joinDiagramHom_map`, `exists_eq_comp_ordinalInclusion`), and both inclusions
  are monomorphisms (`mono_joinDiagramHom_map`, `mono_ordinalInclusion`).

The second assertion itself is not proved here. It remains to show that the isomorphism carries
`(K_F ⋆ ∂Δ[m]) ∪ (K ⋆ Δ[m])` onto `K′_{X₀}`, to reduce the lifting problem to the extension
problem, and to conclude with `exists_joinDiagram_extension`.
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

theorem inl'_val {a b : ℕ} (i : Fin (a + 1)) : ((inl' ⦋a⦌ ⦋b⦌).toOrderHom i).val = i.val := by
  rw [inl'_eval]
  rfl

theorem inr'_val {a b : ℕ} (j : Fin (b + 1)) :
    ((inr' ⦋a⦌ ⦋b⦌).toOrderHom j).val = a + 1 + j.val := by
  rw [inr'_eval]
  rfl

/-- `[m]` lifted to the universe of `I`. -/
abbrev ulUp : Fin (m + 1) ⥤ ULift.{u} (Fin (m + 1)) :=
  Monotone.functor (f := ULift.up) (fun _ _ h ↦ h)

/-- The chain `0 → 1 → ⋯ → m` of `[m] ⊆ I ⋆ [m]`. -/
def ordinalChain : ComposableArrows (JoinOrdinal I m) m :=
  ulUp m ⋙ Join.inclRight _ _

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

variable (m) in
/-- Two chains of `I` and `[m]` concatenate uniquely to a chain of `I ⋆ [m]`. -/
theorem existsUnique_joinChain {a q : ℕ} (c : ComposableArrows I a)
    (d : ComposableArrows (ULift.{u} (Fin (m + 1))) q) :
    ∃! σ : ComposableArrows (JoinOrdinal I m) (a + q + 1),
      reindex σ (inl' ⦋a⦌ ⦋q⦌).toOrderHom = c ⋙ Join.inclLeft _ _ ∧
        reindex σ (inr' ⦋a⦌ ⦋q⦌).toOrderHom = d ⋙ Join.inclRight _ _ := by
  obtain ⟨t, ⟨h₁, h₂⟩, hu⟩ := uniqueMixedSimplices_nerveJoin I (ULift.{u} (Fin (m + 1)))
    (SSet.yonedaEquiv.symm c) (SSet.yonedaEquiv.symm d)
  have key : ∀ (t : (Δ[a + q + 1] : SSet.{u}) ⟶ nerve (JoinOrdinal I m)) {b : ℕ}
      (f : ⦋b⦌ ⟶ ⦋a + q + 1⦌) {C : Type u} [SmallCategory C] (G : C ⥤ JoinOrdinal I m)
      (x : (nerve C) _⦋b⦌),
      SSet.stdSimplex.map f ≫ t = SSet.yonedaEquiv.symm x ≫ nerveMap G ↔
        reindex (SSet.yonedaEquiv t) f.toOrderHom = x ⋙ G := fun t b f C _ G x ↦ by
    rw [← SSet.yonedaEquiv.apply_eq_iff_eq, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  refine ⟨SSet.yonedaEquiv t, ⟨(key _ _ _ _).1 h₁, (key _ _ _ _).1 h₂⟩, fun σ ⟨h₁', h₂'⟩ ↦ ?_⟩
  obtain ⟨τ, rfl⟩ :=
    (SSet.yonedaEquiv (X := nerve (JoinOrdinal I m)) (n := ⦋a + q + 1⦌)).surjective σ
  rw [hu τ ⟨(key _ _ _ _).2 h₁', (key _ _ _ _).2 h₂'⟩]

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
theorem Simplex.restrict_mixed_inl' {a b q : ℕ} (x : D.Data (.mixed a (b + q + 1)))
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
theorem Simplex.restrict_mixed_inr' {a b q : ℕ} (x : D.Data (.mixed a (b + q + 1)))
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
abbrev vertexAt {n : ℕ} (t : (decompositionSSet (joinDiagram m F)) _⦋n⦌) (v : Fin (n + 1)) :
    (decompositionSSet (joinDiagram m F)) _⦋0⦌ :=
  (decompositionSSet (joinDiagram m F)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op t

/-- The coordinate in `[1]` of a vertex of `K_{F′}`: `0` on `K` and on `I`, `1` on `[m]`. -/
def vertexLabel (z : (decompositionSSet (joinDiagram m F)) _⦋0⦌) : Fin 2 :=
  match z with
  | ⟨.rightOnly _, _, c⟩ => joinLabel m ((c : ComposableArrows (JoinOrdinal I m) _).obj 0)
  | _ => 0

variable {m F}

theorem vertexAt_map {n n' : ℕ} (t : (decompositionSSet (joinDiagram m F)) _⦋n⦌)
    (f : ⦋n'⦌ ⟶ ⦋n⦌) (v : Fin (n' + 1)) :
    vertexAt m F ((decompositionSSet (joinDiagram m F)).map f.op t) v =
      vertexAt m F t (f.toOrderHom v) := by
  change (decompositionSSet _).map _ ((decompositionSSet _).map _ t) =
    (decompositionSSet _).map _ t
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vertexAt_rightOnly {n : ℕ} (σ : (cutFamily (joinDiagram m F)).Data (.rightOnly n))
    (v : Fin (n + 1)) :
    vertexAt m F ⟨.rightOnly n, Nat.zero_add _, σ⟩ v =
      vertex (joinDiagram m F) ((σ : ComposableArrows (JoinOrdinal I m) n).obj v) :=
  (CutFamily.Simplex.restrict_rightOnly (D := cutFamily (joinDiagram m F)) σ _).trans
    (congrArg (CutFamily.Simplex.mk _ _) (ComposableArrows.ext₀ rfl))

theorem vertexLabel_vertex (x : JoinOrdinal I m) :
    vertexLabel m F (vertex (joinDiagram m F) x) = joinLabel m x := rfl

theorem vertexLabel_vertexAt_leftOnly {n : ℕ} (e : (cutFamily (joinDiagram m F)).Data (.leftOnly n))
    (v : Fin (n + 1)) : vertexLabel m F (vertexAt m F ⟨.leftOnly n, rfl, e⟩ v) = 0 :=
  congrArg (vertexLabel m F) (CutFamily.Simplex.restrict_leftOnly (D := cutFamily _) e _)

/-- Every vertex of `[a] ⋆ [b]` lies in one of the two blocks. -/
theorem exists_inl'_or_inr' {a b : ℕ} (v : Fin (a + b + 1 + 1)) :
    (∃ i, (inl' ⦋a⦌ ⦋b⦌).toOrderHom i = v) ∨ ∃ j, (inr' ⦋a⦌ ⦋b⦌).toOrderHom j = v := by
  by_cases h : v.val < a + 1
  · exact Or.inl ⟨⟨v, h⟩, Fin.ext (inl'_val _)⟩
  · refine Or.inr ⟨⟨v.val - (a + 1), by change _ < b + 1; omega⟩, Fin.ext ?_⟩
    rw [inr'_val]
    change a + 1 + (v.val - (a + 1)) = v.val
    omega

theorem vertexLabel_vertexAt_mixed_inl {a b : ℕ}
    (x : (cutFamily (joinDiagram m F)).Data (.mixed a b))
    (h : (Shape.mixed a b).total = a + b + 1 + 1) (i : Fin (a + 1)) :
    vertexLabel m F (vertexAt m F ⟨.mixed a b, h, x⟩ ((inl' ⦋a⦌ ⦋b⦌).toOrderHom i)) = 0 :=
  (congrArg (vertexLabel m F) (vertexAt_map _ (inl' ⦋a⦌ ⦋b⦌) i)).symm.trans
    ((congrArg (fun z ↦ vertexLabel m F (vertexAt m F z i))
      (restrict_inl_mixed (joinDiagram m F) x h)).trans (vertexLabel_vertexAt_leftOnly _ _))

theorem vertexAt_mixed_inr {a b : ℕ} (x : (cutFamily (joinDiagram m F)).Data (.mixed a b))
    (h : (Shape.mixed a b).total = a + b + 1 + 1) (j : Fin (b + 1)) :
    vertexAt m F ⟨.mixed a b, h, x⟩ ((inr' ⦋a⦌ ⦋b⦌).toOrderHom j) =
      vertex (joinDiagram m F) ((x : MixedData (joinDiagram m F) a b).chain.obj j) :=
  (vertexAt_map _ (inr' ⦋a⦌ ⦋b⦌) j).symm.trans
    ((congrArg (fun z ↦ vertexAt m F z j) (restrict_inr_mixed (joinDiagram m F) x h)).trans
      (vertexAt_rightOnly _ j))

theorem vertexLabel_mono {n : ℕ} (t : (decompositionSSet (joinDiagram m F)) _⦋n⦌)
    {v w : Fin (n + 1)} (hvw : v ≤ w) :
    vertexLabel m F (vertexAt m F t v) ≤ vertexLabel m F (vertexAt m F t w) := by
  obtain ⟨s, hs, d⟩ := t
  cases s with
  | leftOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    rw [vertexLabel_vertexAt_leftOnly]
    exact Fin.zero_le _
  | rightOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    rw [vertexAt_rightOnly, vertexAt_rightOnly]
    exact joinLabel_mono ((d : ComposableArrows (JoinOrdinal I m) n).map (homOfLE hvw))
  | mixed a b =>
    obtain rfl : n = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    rcases exists_inl'_or_inr' v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [vertexLabel_vertexAt_mixed_inl]
      exact Fin.zero_le _
    rcases exists_inl'_or_inr' w with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · have := Fin.le_def.1 hvw
      rw [inl'_val, inr'_val] at this
      omega
    · rw [vertexAt_mixed_inr, vertexAt_mixed_inr]
      refine joinLabel_mono ((d : MixedData (joinDiagram m F) a b).chain.map (homOfLE ?_))
      have := Fin.le_def.1 hvw
      rw [inr'_val, inr'_val] at this
      exact Fin.le_def.2 (by omega)

variable (m F) in
/-- The coordinate `K_{F′} → Δ¹`, with `K` and `N(I)` over the vertex `0` and `N([m])` over the
vertex `1`. It differs from the projection of `K_{F′}`, which sends `N(I)` to `1`. -/
def joinCoordinate : decompositionSSet (joinDiagram m F) ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun t ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun v ↦ vertexLabel m F (vertexAt m F t v), fun _ _ h ↦ vertexLabel_mono t h⟩)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t ↦ SSet.stdSimplex.ext _ _ fun v ↦
    congrArg (vertexLabel m F) (vertexAt_map t f.unop v)

theorem vertexLabel_of_comp_joinCoordinate {n : ℕ}
    (w : (Δ[n] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F)) {i : Fin 2}
    (hw : w ≫ joinCoordinate m F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
    (v : Fin (n + 1)) : vertexLabel m F (vertexAt m F (SSet.yonedaEquiv w) v) = i :=
  congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z v) (congrArg SSet.yonedaEquiv hw)

theorem joinDiagramHom_map_comp_joinCoordinate :
    (joinDiagramHom m F).map ≫ joinCoordinate m F =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    SSet.stdSimplex.ext _ _ fun v ↦ ?_)
  change vertexLabel m F ((decompositionSSet (joinDiagram m F)).map _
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
    SSet.stdSimplex.ext _ _ fun v ↦ congrArg (vertexLabel m F) (vertexAt_rightOnly _ v))

/-- A map `Δⁿ → Y` factors through `f : X → Y` when its simplex is in the image of `f`. -/
theorem exists_eq_comp_of_app {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (w : (Δ[n] : SSet.{u}) ⟶ Y)
    (h : ∃ x, f.app _ x = SSet.yonedaEquiv w) : ∃ x, w = x ≫ f := by
  obtain ⟨x, hx⟩ := h
  exact ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx])⟩

/-- A simplex of `K_{F′}` over the vertex `0` of `Δ¹` lies in `K_F`. -/
theorem exists_eq_comp_joinDiagramHom_map {n : ℕ}
    (w : (Δ[n] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F))
    (hw : w ≫ joinCoordinate m F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x, w = x ≫ (joinDiagramHom m F).map := by
  have hv := vertexLabel_of_comp_joinCoordinate w hw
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
      rw [← hv v, vertexAt_rightOnly]
      rfl
    exact ⟨⟨.rightOnly n, hs, c⟩, rfl⟩
  | mixed a b =>
    obtain rfl : n = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨c, hc⟩ := exists_comp_inclLeft (d : MixedData (joinDiagram m F) a b).chain fun j ↦ by
      rw [← hv ((inr' ⦋a⦌ ⦋b⦌).toOrderHom j), vertexAt_mixed_inr]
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
  have hv := vertexLabel_of_comp_joinCoordinate w hw
  refine exists_eq_comp_of_app _ w ?_
  generalize SSet.yonedaEquiv w = t at hv
  obtain ⟨s, hs, d⟩ := t
  cases s with
  | leftOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact absurd ((vertexLabel_vertexAt_leftOnly d 0).symm.trans (hv 0)) (by decide)
  | rightOnly k =>
    obtain rfl : n = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    obtain ⟨α, rfl⟩ := exists_reindex_ordinalChain d fun v ↦ by
      rw [← hv v, vertexAt_rightOnly]
      rfl
    exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom α), rfl⟩
  | mixed a b =>
    obtain rfl : n = a + b + 1 := by
      simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    exact absurd ((vertexLabel_vertexAt_mixed_inl d hs 0).symm.trans (hv _)) (by decide)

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

/-- Transport along a chain to a vertex equal to `0` does not change a lift. -/
theorem chainMap_app_heq {J : Type u} [SmallCategory J] (G : J ⥤ Over K) {l : ℕ}
    (c : ComposableArrows J l) {j : Fin (l + 1)} (hj : j = 0) (h : 0 ≤ j) {d : SimplexCategoryᵒᵖ}
    (y : (G.obj (c.obj 0)).left.obj d) : HEq ((chainMap G c h).app d y) y := by
  subst hj
  rw [chainMap_self]
  rfl

/-- The number of vertices before the cut of a simplex, read through a face. -/
theorem lt_frontCount_iff_of_restrict {D : CutFamily.{u}} {n l : ℕ} {t : D.Simplex n}
    {α : Fin (l + 1) →o Fin (n + 1)} {s : Shape} {hs : s.total = l + 1} {d : D.Data s}
    (h : t.restrict α = ⟨s, hs, d⟩) (i : Fin (l + 1)) :
    i.val < s.frontCount ↔ (α i).val < t.shape.frontCount := by
  rw [← t.lt_frontCount_restrict α i, h]

variable (m F) in
/-- A simplex of `K_F` and a simplex of `Δ[m]` extend uniquely to a simplex of `K_{F′}` across
the ordered sum. -/
theorem existsUnique_splice {p q : ℕ} (x : (cutFamily F).Simplex p)
    (y : Fin (q + 1) →o Fin (m + 1)) :
    ∃! t : (cutFamily (joinDiagram m F)).Simplex (p + q + 1),
      t.restrict (inl' ⦋p⦌ ⦋q⦌).toOrderHom = (joinDiagramHom m F).map.app (op ⦋p⦌) x ∧
        t.restrict (inr' ⦋p⦌ ⦋q⦌).toOrderHom =
          ⟨.rightOnly q, Nat.zero_add _, reindex (ordinalChain m) y⟩ := by
  let d : ComposableArrows (ULift.{u} (Fin (m + 1))) q := y.monotone.functor ⋙ ulUp m
  obtain ⟨s, hs, dat⟩ := x
  cases s with
  | leftOnly k =>
    obtain rfl : p = k := by simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs; omega
    refine ⟨⟨.mixed p q, by simp only [Shape.total, Shape.frontCount, Shape.backCount]; omega,
      (⟨reindex (ordinalChain m) y, dat⟩ : MixedData (joinDiagram m F) p q)⟩,
      ⟨restrict_inl_mixed _ _ _, restrict_inr_mixed _ _ _⟩, ?_⟩
    rintro ⟨s', hs', dat'⟩ ⟨h₁, h₂⟩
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
    refine ⟨⟨.rightOnly (p + q + 1), Nat.zero_add _, joinChain m dat d⟩,
      ⟨(CutFamily.Simplex.restrict_rightOnly (D := cutFamily _) _ _).trans
        (congrArg (CutFamily.Simplex.mk _ _) (reindex_inl'_joinChain dat d)),
      (CutFamily.Simplex.restrict_rightOnly (D := cutFamily _) _ _).trans
        (congrArg (CutFamily.Simplex.mk _ _) (reindex_inr'_joinChain dat d))⟩, ?_⟩
    rintro ⟨s', hs', σ'⟩ ⟨h₁, h₂⟩
    have h0 := mt (lt_frontCount_iff_of_restrict h₁ 0).2 (Nat.lt_irrefl 0)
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
    have h0 := joinChain_obj_zero (m := m) c d
    let e₁ : ((joinDiagram m F).obj ((joinChain m c d).obj 0)).left _⦋a⦌ :=
      cast (congrArg (fun z ↦ ((joinDiagram m F).obj z).left _⦋a⦌) h0.symm) e
    have lift_heq : ∀ (σ : ComposableArrows (JoinOrdinal I m) (b + q + 1))
        (e' : ((joinDiagram m F).obj (σ.obj 0)).left _⦋a⦌),
        HEq ((chainMap (joinDiagram m F) σ (Fin.zero_le ((inl' ⦋b⦌ ⦋q⦌).toOrderHom 0))).app _
          (((joinDiagram m F).obj (σ.obj 0)).left.map (mkHom OrderHom.id).op e')) e' :=
      fun σ e' ↦ (chainMap_app_heq _ σ (Fin.ext (inl'_val 0)) _ _).trans
        (heq_of_eq (by
          change ((joinDiagram m F).obj (σ.obj 0)).left.map (𝟙 ⦋a⦌).op e' = e'
          rw [op_id, Functor.map_id_apply]))
    refine ⟨⟨.mixed a (b + q + 1),
      by simp only [Shape.total, Shape.frontCount, Shape.backCount]; omega,
      (⟨joinChain m c d, e₁⟩ : MixedData (joinDiagram m F) a (b + q + 1))⟩, ⟨?_, ?_⟩, ?_⟩
    · refine (CutFamily.Simplex.restrict_mixed_inl' (D := cutFamily (joinDiagram m F)) _ _).trans
        (congrArg (CutFamily.Simplex.mk _ _) (MixedData.ext_of_heq _ (reindex_inl'_joinChain c d)
          ((lift_heq _ e₁).trans (cast_heq _ _))))
    · exact (CutFamily.Simplex.restrict_mixed_inr' (D := cutFamily (joinDiagram m F)) _ _).trans
        (congrArg (CutFamily.Simplex.mk _ _) (reindex_inr'_joinChain c d))
    rintro ⟨s', hs', dat'⟩ ⟨h₁, h₂⟩
    have ha := (lt_frontCount_iff_of_restrict h₁ ⟨a, by change a < a + b + 1 + 1; omega⟩).1
      (Nat.lt_succ_self a)
    have hb := mt (lt_frontCount_iff_of_restrict h₁
      ⟨a + 1, by change a + 1 < a + b + 1 + 1; omega⟩).2 (Nat.lt_irrefl _)
    rw [inl'_val] at ha hb
    dsimp only at ha hb
    obtain rfl : s' = .mixed a (b + q + 1) := Shape.eq_of_counts
      (show s'.frontCount = a + 1 by omega)
      (show s'.backCount = b + q + 1 + 1 by simp only [Shape.total] at hs'; omega)
    rw [CutFamily.Simplex.restrict_mixed_inl'] at h₁
    rw [CutFamily.Simplex.restrict_mixed_inr'] at h₂
    obtain ⟨σ', e'⟩ := dat'
    obtain ⟨hc, he⟩ := MixedData.mk.inj (eq_of_heq (CutFamily.Simplex.mk.inj h₁).2)
    have hσ : σ' = joinChain m c d :=
      eq_joinChain (c := c) (d := d) σ' hc (eq_of_heq (CutFamily.Simplex.mk.inj h₂).2)
    subst hσ
    exact congrArg (CutFamily.Simplex.mk _ _) (congrArg (MixedData.mk _)
      (eq_of_heq (((lift_heq _ e').symm.trans he).trans (cast_heq _ _).symm)))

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
  have key : ∀ (t : (Δ[p + q + 1] : SSet.{u}) ⟶ decompositionSSet (joinDiagram m F)) {b : ℕ}
      (f : ⦋b⦌ ⟶ ⦋p + q + 1⦌) {X : SSet.{u}} (g : X ⟶ decompositionSSet (joinDiagram m F))
      (z : (Δ[b] : SSet.{u}) ⟶ X),
      SSet.stdSimplex.map f ≫ t = z ≫ g ↔
        (SSet.yonedaEquiv t).restrict f.toOrderHom = g.app _ (SSet.yonedaEquiv z) :=
    fun t b f X g z ↦ by
      rw [← SSet.yonedaEquiv.apply_eq_iff_eq, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]
      rfl
  let e := SSet.yonedaEquiv (X := decompositionSSet (joinDiagram m F)) (n := ⦋p + q + 1⦌)
  have ht : e (e.symm t) = t := e.apply_symm_apply t
  refine ⟨e.symm t, ⟨(key _ _ _ _).2 ?_, (key _ _ _ _).2 ?_⟩, fun t' ⟨h₁', h₂'⟩ ↦ e.injective ?_⟩
  · change (e (e.symm t)).restrict _ = _
    rw [ht]
    exact h₁
  · change (e (e.symm t)).restrict _ = _
    rw [ht]
    exact h₂
  · rw [ht]
    exact hu _ ⟨(key _ _ _ _).1 h₁', (key _ _ _ _).1 h₂'⟩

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

end Iso

end

end HigherToposTheory.DiagramDecomposition
