module

public import HigherToposTheory.Chapter4.DiagramDecompositionRetraction
public import HigherToposTheory.Chapter1.SimplicialCones
public import LeanFormalizations.Quasicategories.SimplicialJoinRecognition
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.PUnit

/-!
# The decomposition simplicial set of a diagram

[HTT Notation 4.2.3.1 and Remark 4.2.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=266),
April 2017 IAS edition, printed pp. 248–249. Fix a simplicial set `K`, a small category `I` and a
functor `F : I ⥤ Over K`. We build the simplicial set `K_F` with explicit simplices. A simplex is
a cut of its vertices with, according to the cut, a simplex of `K`, a chain in `I`, or a chain in
`I` with one lift of the prefix into the first object of the chain. The last case is the normal
form of Remark 4.2.3.2, and `printedSimplexEquiv` identifies the simplices with the data printed
in Notation 4.2.3.1.

After Remark 4.2.3.2 the text makes three further assertions, all proved here.
* `projection F : K_F ⟶ Δ[1]` has fibre `K` over `0` and fibre `N(I)` over `1`
  (`projection_app_eq_const_zero_iff`, `projection_app_eq_const_one_iff`). The inclusions
  `prefixInclusion F` and `nerveInclusion F` are monomorphisms.
* `vertex F i` is the vertex `X_I` of `N(I) ⊆ K_F` for an object `i` of `I`.
* `coneMap F i : K_I^▷ ⟶ K_F` makes the square with `π_I : K_I → K` commute and sends the
  cone point to `X_I`.

To build `coneMap` we make `K_F` functorial in maps of diagrams (`DiagramHom.map`, with
`DiagramHom.map_id` and `DiagramHom.map_comp`). We also show
that for `K` over itself, indexed by the terminal category, `K_F` is the right cone `K^▷`
(`isIso_coneComparison`), using the recognition criterion for joins in lean-formalizations.

This generalizes ochachacha's canonical construction in
`HigherToposTheory.DiagramDecompositionRetraction`, which treats the category-of-simplices
diagram. We reuse its cut shapes, block operators and pulled-back cuts, and our restriction
follows its `CutSimplex.restrict`.

The restrictions of simplices with one empty block, the two faces of a mixed simplex
(`CutFamily.Simplex.restrict_inl_mixed`, `CutFamily.Simplex.restrict_inr_mixed`) and the fibres
of the projection to `Δ¹` are stated once for every cut family. The join with explicit simplices
in `HigherToposTheory.Chapter4.ConcreteJoin` uses them as well.
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial
open HigherToposTheory.DiagramDecompositionRetraction.Assembly
  (Shape BlockOperator PulledCut castOrdinal reindex)

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

/-- Cut-shaped data with a functorial action of the cut-preserving operators. -/
structure CutFamily where
  /-- The data of a simplex with a given cut shape. -/
  Data : Shape → Type u
  /-- Restriction along a cut-preserving operator. -/
  act : ∀ {a b : Shape}, BlockOperator a b → Data b → Data a
  act_id : ∀ {s : Shape} (x : Data s), act (BlockOperator.id s) x = x
  act_comp : ∀ {a b c : Shape} (f : BlockOperator a b) (g : BlockOperator b c) (x : Data c),
    act f (act g x) = act (f.comp g) x

namespace CutFamily

variable {D E : CutFamily.{u}}

/-- An `n`-simplex: a cut of `[n]` together with data of that shape. -/
structure Simplex (D : CutFamily.{u}) (n : ℕ) where
  shape : Shape
  size : shape.total = n + 1
  data : D.Data shape

/-- Restriction along a witnessed pulled-back cut. -/
def Simplex.pull {m n : ℕ} (x : D.Simplex n) {α : Fin (m + 1) →o Fin (n + 1)}
    (p : PulledCut ((castOrdinal x.size.symm).comp α)) : D.Simplex m :=
  ⟨p.shape, p.total, D.act p.operator x.data⟩

/-- Restriction along an arbitrary ordinal map, using the pulled-back cut. -/
def Simplex.restrict {m n : ℕ} (x : D.Simplex n) (α : Fin (m + 1) →o Fin (n + 1)) :
    D.Simplex m :=
  x.pull (PulledCut.canonical ((castOrdinal x.size.symm).comp α) (Nat.zero_lt_succ m))

/-- Restriction may be computed with any witness of the pulled-back cut. -/
theorem Simplex.restrict_eq {m n : ℕ} (x : D.Simplex n) (α : Fin (m + 1) →o Fin (n + 1))
    (p : PulledCut ((castOrdinal x.size.symm).comp α)) :
    x.restrict α = ⟨p.shape, p.total, D.act p.operator x.data⟩ := by
  unfold Simplex.restrict
  rw [PulledCut.unique (PulledCut.canonical _ _) p]
  rfl

/-- Restriction along an ordinal map realized by a given block operator. -/
theorem Simplex.restrict_of_operator {m n : ℕ} (x : D.Simplex n) {new : Shape}
    (o : BlockOperator new x.shape) (hnew : new.total = m + 1) (α : Fin (m + 1) →o Fin (n + 1))
    (hα : ∀ i, (o.toOrderHom i).val = (α (Fin.cast hnew i)).val) :
    x.restrict α = ⟨new, hnew, D.act o x.data⟩ :=
  x.restrict_eq α ⟨new, hnew, o, DFunLike.ext _ _ fun i ↦ Fin.ext (hα i)⟩

/-- The pulled-back cut: a vertex lies before it exactly when its image does. -/
theorem Simplex.lt_frontCount_restrict {m n : ℕ} (x : D.Simplex n)
    (α : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    i.val < (x.restrict α).shape.frontCount ↔ (α i).val < x.shape.frontCount := by
  unfold Simplex.restrict
  generalize PulledCut.canonical _ _ = p
  change i.val < p.shape.frontCount ↔ _
  have h := p.operator.prefixReflection (Fin.cast p.total.symm i)
  rw [p.realizes] at h
  exact h

/-- The number of vertices before the cut of a simplex, read through a face. -/
theorem Simplex.lt_frontCount_iff_of_restrict {n l : ℕ} {t : D.Simplex n}
    {α : Fin (l + 1) →o Fin (n + 1)} {s : Shape} {hs : s.total = l + 1} {d : D.Data s}
    (h : t.restrict α = ⟨s, hs, d⟩) (i : Fin (l + 1)) :
    i.val < s.frontCount ↔ (α i).val < t.shape.frontCount := by
  rw [← t.lt_frontCount_restrict α i, h]

theorem Simplex.restrict_id {n : ℕ} (x : D.Simplex n) : x.restrict OrderHom.id = x :=
  (x.restrict_of_operator (BlockOperator.id x.shape) x.size _ fun i ↦ by
    rw [BlockOperator.toOrderHom_id]; rfl).trans (by rw [D.act_id])

theorem Simplex.restrict_comp {l m n : ℕ} (x : D.Simplex n) (f : Fin (m + 1) →o Fin (n + 1))
    (g : Fin (l + 1) →o Fin (m + 1)) : (x.restrict f).restrict g = x.restrict (f.comp g) := by
  let p := PulledCut.canonical ((castOrdinal x.size.symm).comp f) (Nat.zero_lt_succ m)
  let q := PulledCut.canonical ((castOrdinal p.total.symm).comp g) (Nat.zero_lt_succ l)
  rw [x.restrict_eq (f.comp g) (p.comp g q)]
  change Simplex.mk q.shape q.total (D.act q.operator (D.act p.operator x.data)) = _
  rw [D.act_comp]
  rfl

/-- A simplex with empty suffix restricts within its prefix block. -/
theorem Simplex.restrict_leftOnly {m n : ℕ} (x : D.Data (.leftOnly n))
    (α : Fin (m + 1) →o Fin (n + 1)) :
    (⟨.leftOnly n, rfl, x⟩ : D.Simplex n).restrict α =
      ⟨.leftOnly m, rfl, D.act (⟨α, OrderHom.id⟩ : BlockOperator (.leftOnly m) (.leftOnly n)) x⟩ :=
  Simplex.restrict_of_operator (⟨.leftOnly n, rfl, x⟩ : D.Simplex n) (new := .leftOnly m)
    ⟨α, OrderHom.id⟩ rfl _ fun i ↦ by
      induction i using Fin.addCases with
      | left i => rw [BlockOperator.toOrderHom_front]; rfl
      | right i => exact i.elim0

/-- A simplex with empty prefix restricts within its suffix block. -/
theorem Simplex.restrict_rightOnly {m n : ℕ} (x : D.Data (.rightOnly n))
    (α : Fin (m + 1) →o Fin (n + 1)) :
    (⟨.rightOnly n, Nat.zero_add _, x⟩ : D.Simplex n).restrict α =
      ⟨.rightOnly m, Nat.zero_add _,
        D.act (⟨OrderHom.id, α⟩ : BlockOperator (.rightOnly m) (.rightOnly n)) x⟩ :=
  Simplex.restrict_of_operator (⟨.rightOnly n, Nat.zero_add _, x⟩ : D.Simplex n)
    (new := .rightOnly m) ⟨OrderHom.id, α⟩ (Nat.zero_add _) _ fun i ↦ by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i =>
        rw [BlockOperator.toOrderHom_back]
        change 0 + (α i).val = (α (Fin.cast _ (Fin.natAdd 0 i))).val
        rw [Nat.zero_add]
        exact congrArg (fun j ↦ (α j).val) (Fin.ext (Nat.zero_add _).symm)

/-- The block operator of the prefix face of a mixed shape. -/
def inlOperator (p q : ℕ) : BlockOperator (.leftOnly p) (.mixed p q) :=
  ⟨OrderHom.id, ⟨Fin.elim0, fun a ↦ a.elim0⟩⟩

/-- The block operator of the suffix face of a mixed shape. -/
def inrOperator (p q : ℕ) : BlockOperator (.rightOnly q) (.mixed p q) :=
  ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, OrderHom.id⟩

/-- The face of a mixed simplex spanned by its prefix. -/
theorem Simplex.restrict_inl_mixed {p q : ℕ} (x : D.Data (.mixed p q))
    (h : (Shape.mixed p q).total = p + q + 2) :
    (⟨.mixed p q, h, x⟩ : D.Simplex (p + q + 1)).restrict
      (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.leftOnly p, rfl, D.act (inlOperator p q) x⟩ :=
  Simplex.restrict_of_operator (⟨.mixed p q, h, x⟩ : D.Simplex _) (new := .leftOnly p)
    (inlOperator p q) rfl _ fun i ↦ by
      induction i using Fin.addCases with
      | left i =>
        rw [BlockOperator.toOrderHom_front, AugmentedSimplexCategory.inl'_eval]
        rfl
      | right i => exact i.elim0

/-- The face of a mixed simplex spanned by its suffix. -/
theorem Simplex.restrict_inr_mixed {p q : ℕ} (x : D.Data (.mixed p q))
    (h : (Shape.mixed p q).total = p + q + 2) :
    (⟨.mixed p q, h, x⟩ : D.Simplex (p + q + 1)).restrict
      (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.rightOnly q, Nat.zero_add _, D.act (inrOperator p q) x⟩ :=
  Simplex.restrict_of_operator (⟨.mixed p q, h, x⟩ : D.Simplex _) (new := .rightOnly q)
    (inrOperator p q) (Nat.zero_add _) _ fun i ↦ by
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i =>
        rw [BlockOperator.toOrderHom_back, AugmentedSimplexCategory.inr'_eval]
        change (p + 1) + i.val = (p + 1) + (0 + i.val)
        rw [Nat.zero_add]

/-- A simplex whose face along `inl'` has an empty suffix and whose face along `inr'` has an empty
prefix is mixed, with its cut between the two blocks. -/
theorem Simplex.shape_eq_mixed {p q : ℕ} (t : D.Simplex (p + q + 1))
    (h₁ : (t.restrict (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom).shape = .leftOnly p)
    (h₂ : (t.restrict (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom).shape = .rightOnly q) :
    t.shape = .mixed p q := by
  have hp := (t.lt_frontCount_restrict _ (Fin.last p)).1 (by rw [h₁]; exact Nat.lt_succ_self p)
  have hq := mt (t.lt_frontCount_restrict _ 0).2 (by rw [h₂]; exact Nat.lt_irrefl 0)
  rw [AugmentedSimplexCategory.inl'_eval] at hp
  rw [AugmentedSimplexCategory.inr'_eval] at hq
  change p < t.shape.frontCount at hp
  change ¬ p + 1 + 0 < t.shape.frontCount at hq
  have hsz : t.shape.frontCount + t.shape.backCount = p + q + 2 := t.size
  exact Shape.eq_of_counts (show t.shape.frontCount = p + 1 by omega)
    (show t.shape.backCount = q + 1 by omega)

/-- The simplicial set of a cut family. -/
def toSSet (D : CutFamily.{u}) : SSet.{u} where
  obj n := D.Simplex n.unop.len
  map f := TypeCat.ofHom fun x ↦ x.restrict f.unop.toOrderHom
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Simplex.restrict_id x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (Simplex.restrict_comp x f.unop.toOrderHom g.unop.toOrderHom).symm

theorem toSSet_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : D.Simplex n) :
    D.toSSet.map f.op x = x.restrict f.toOrderHom := rfl

/-- The number of vertices before the cut, as a vertex count for `Δ¹`. -/
def Simplex.cut {n : ℕ} (x : D.Simplex n) : Fin (n + 2) :=
  ⟨x.shape.frontCount, by
    have h : x.shape.frontCount + x.shape.backCount = n + 1 := x.size
    omega⟩

theorem Simplex.castSucc_lt_cut_restrict {m n : ℕ} (x : D.Simplex n)
    (α : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    j.castSucc < (x.restrict α).cut ↔ (α j).castSucc < x.cut :=
  x.lt_frontCount_restrict α j

variable (D) in
/-- The map to `Δ¹` recording the cut of each simplex. -/
def projection : D.toSSet ⟶ (Δ[1] : SSet.{u}) where
  app n := TypeCat.ofHom fun x ↦ SSet.stdSimplex.objMk₁.{u} x.cut
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.ext
    intro j
    change SSet.stdSimplex.objMk₁.{u} (x.restrict f.unop.toOrderHom).cut j =
      SSet.stdSimplex.objMk₁.{u} x.cut (f.unop.toOrderHom j)
    rw [SSet.stdSimplex.objMk₁_apply, SSet.stdSimplex.objMk₁_apply]
    exact if_congr (x.castSucc_lt_cut_restrict _ j) rfl rfl

theorem Simplex.cut_eq_last_iff {n : ℕ} (x : D.Simplex n) :
    x.cut = Fin.last (n + 1) ↔ x.shape = .leftOnly n := by
  obtain ⟨s, h, d⟩ := x
  have h' : s.frontCount + s.backCount = n + 1 := h
  rw [Fin.ext_iff, Fin.val_last]
  change s.frontCount = n + 1 ↔ _
  refine ⟨fun hf ↦ Shape.eq_of_counts hf (show s.backCount = 0 by omega), ?_⟩
  rintro (rfl : s = _)
  rfl

theorem Simplex.cut_eq_zero_iff {n : ℕ} (x : D.Simplex n) :
    x.cut = 0 ↔ x.shape = .rightOnly n := by
  obtain ⟨s, h, d⟩ := x
  have h' : s.frontCount + s.backCount = n + 1 := h
  rw [Fin.ext_iff, Fin.val_zero]
  change s.frontCount = 0 ↔ _
  refine ⟨fun hf ↦ Shape.eq_of_counts hf (show s.backCount = n + 1 by omega), ?_⟩
  rintro (rfl : s = _)
  rfl

private theorem objMk₁_last_eq_const (n : ℕ) :
    SSet.stdSimplex.objMk₁.{u} (Fin.last (n + 1)) = SSet.stdSimplex.const 1 0 (op ⦋n⦌) := by
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (Fin.castSucc_lt_last j)]
  rfl

private theorem objMk₁_zero_eq_const (n : ℕ) :
    SSet.stdSimplex.objMk₁.{u} (0 : Fin (n + 2)) = SSet.stdSimplex.const 1 1 (op ⦋n⦌) := by
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (Fin.zero_le _)]
  rfl

/-- A simplex lies over the vertex `0` of `Δ¹` exactly when its suffix is empty. -/
theorem projection_app_eq_const_zero_iff {n : ℕ} (x : D.Simplex n) :
    D.projection.app (op ⦋n⦌) x = SSet.stdSimplex.const 1 0 (op ⦋n⦌) ↔
      x.shape = .leftOnly n := by
  rw [← x.cut_eq_last_iff, ← objMk₁_last_eq_const]
  exact SSet.stdSimplex.objMk₁_bijective.injective.eq_iff

/-- A simplex lies over the vertex `1` of `Δ¹` exactly when its prefix is empty. -/
theorem projection_app_eq_const_one_iff {n : ℕ} (x : D.Simplex n) :
    D.projection.app (op ⦋n⦌) x = SSet.stdSimplex.const 1 1 (op ⦋n⦌) ↔
      x.shape = .rightOnly n := by
  rw [← x.cut_eq_zero_iff, ← objMk₁_zero_eq_const]
  exact SSet.stdSimplex.objMk₁_bijective.injective.eq_iff

/-- A simplex with empty suffix lies over the vertex `0` of `Δ¹`. -/
theorem projection_app_leftOnly {n : ℕ} (x : D.Data (.leftOnly n)) :
    D.projection.app (op ⦋n⦌) ⟨.leftOnly n, rfl, x⟩ = SSet.stdSimplex.const 1 0 (op ⦋n⦌) :=
  (projection_app_eq_const_zero_iff _).2 rfl

/-- A simplex with empty prefix lies over the vertex `1` of `Δ¹`. -/
theorem projection_app_rightOnly {n : ℕ} (x : D.Data (.rightOnly n)) :
    D.projection.app (op ⦋n⦌) ⟨.rightOnly n, Nat.zero_add _, x⟩ =
      SSet.stdSimplex.const 1 1 (op ⦋n⦌) :=
  (projection_app_eq_const_one_iff _).2 rfl

/-- A simplex `Δⁿ → D.toSSet` over the vertex `0` of `Δ¹` has an empty suffix. -/
theorem exists_leftOnly_of_comp_projection {n : ℕ} (w : Δ[n] ⟶ D.toSSet)
    (hw : w ≫ D.projection = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x : D.Data (.leftOnly n), SSet.yonedaEquiv w = ⟨.leftOnly n, rfl, x⟩ := by
  have h := (projection_app_eq_const_zero_iff (SSet.yonedaEquiv w)).1
    (congrArg SSet.yonedaEquiv hw)
  generalize SSet.yonedaEquiv w = y at h ⊢
  obtain ⟨s, hs, x⟩ := y
  change s = _ at h
  subst h
  exact ⟨x, rfl⟩

/-- A simplex `Δⁿ → D.toSSet` over the vertex `1` of `Δ¹` has an empty prefix. -/
theorem exists_rightOnly_of_comp_projection {n : ℕ} (w : Δ[n] ⟶ D.toSSet)
    (hw : w ≫ D.projection = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    ∃ x : D.Data (.rightOnly n), SSet.yonedaEquiv w = ⟨.rightOnly n, Nat.zero_add _, x⟩ := by
  have h := (projection_app_eq_const_one_iff (SSet.yonedaEquiv w)).1
    (congrArg SSet.yonedaEquiv hw)
  generalize SSet.yonedaEquiv w = y at h ⊢
  obtain ⟨s, hs, x⟩ := y
  change s = _ at h
  subst h
  exact ⟨x, rfl⟩

/-- A shapewise map of cut families commuting with every block operator. -/
structure Hom (D E : CutFamily.{u}) where
  /-- The map on the data of each shape. -/
  app : ∀ s, D.Data s → E.Data s
  comm : ∀ {a b : Shape} (f : BlockOperator a b) (x : D.Data b),
    app a (D.act f x) = E.act f (app b x)

/-- The induced map of simplicial sets keeps every cut. -/
def Hom.toSSetHom (φ : D.Hom E) : D.toSSet ⟶ E.toSSet where
  app n := TypeCat.ofHom fun x ↦ ⟨x.shape, x.size, φ.app _ x.data⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Simplex.mk _ _) (φ.comm _ x.data)

end CutFamily

section Diagram

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- Transport of a lift along the arrow `I(j) → I(j')` of a chain. -/
abbrev chainMap {l : ℕ} (c : ComposableArrows I l) {j j' : Fin (l + 1)} (h : j ≤ j') :
    (F.obj (c.obj j)).left ⟶ (F.obj (c.obj j')).left :=
  (F.map (c.map (homOfLE h))).left

variable {F}

theorem chainMap_self {l : ℕ} (c : ComposableArrows I l) (j : Fin (l + 1)) :
    chainMap F c (le_refl j) = 𝟙 _ := by
  rw [chainMap, show homOfLE (le_refl j) = 𝟙 j from rfl, c.map_id, F.map_id, Over.id_left]

/-- Transport along a chain to a vertex equal to `0` does not change a lift. -/
theorem chainMap_app_heq {l : ℕ} (c : ComposableArrows I l) {j : Fin (l + 1)} (hj : j = 0)
    {d : SimplexCategoryᵒᵖ} (y : (F.obj (c.obj 0)).left.obj d) :
    HEq ((chainMap F c (Fin.zero_le j)).app d y) y := by
  subst hj
  rw [chainMap_self]
  rfl

theorem chainMap_comp {l : ℕ} (c : ComposableArrows I l) {i j k : Fin (l + 1)} (h₁ : i ≤ j)
    (h₂ : j ≤ k) : chainMap F c h₁ ≫ chainMap F c h₂ = chainMap F c (h₁.trans h₂) := by
  rw [chainMap, chainMap, chainMap, ← Over.comp_left, ← F.map_comp, ← c.map_comp]
  rfl

theorem chainMap_hom {l : ℕ} (c : ComposableArrows I l) {j j' : Fin (l + 1)} (h : j ≤ j') :
    chainMap F c h ≫ (F.obj (c.obj j')).hom = (F.obj (c.obj j)).hom :=
  Over.w _

theorem chainMap_app_comp {l : ℕ} (c : ComposableArrows I l) {i j k : Fin (l + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ k) {d : SimplexCategoryᵒᵖ} (y : (F.obj (c.obj i)).left.obj d) :
    (chainMap F c h₂).app d ((chainMap F c h₁).app d y) = (chainMap F c (h₁.trans h₂)).app d y := by
  rw [← chainMap_comp c h₁ h₂]
  rfl

theorem chainMap_hom_app {l : ℕ} (c : ComposableArrows I l) {j j' : Fin (l + 1)} (h : j ≤ j')
    {d : SimplexCategoryᵒᵖ} (y : (F.obj (c.obj j)).left.obj d) :
    (F.obj (c.obj j')).hom.app d ((chainMap F c h).app d y) = (F.obj (c.obj j)).hom.app d y := by
  rw [← chainMap_hom c h]
  rfl

private theorem map_mkHom_map_mkHom (X : SSet.{u}) {m n p : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (b : Fin (n + 1) →o Fin (p + 1)) (x : X _⦋p⦌) :
    X.map (mkHom a).op (X.map (mkHom b).op x) = X.map (mkHom (b.comp a)).op x :=
  (Functor.map_comp_apply X _ _ x).symm

variable (F)

/-- Remark 4.2.3.2's normal form of a simplex with prefix `{0, …, k}` and a suffix of
`l + 1` vertices: the chain and the single lift `e_{k+1}`. -/
structure MixedData (k l : ℕ) where
  /-- The chain `I(k+1) → ⋯ → I(n)` of clause (iii). -/
  chain : ComposableArrows I l
  /-- The lift `e_{k+1}` of clause (iv). -/
  lift : (F.obj (chain.obj 0)).left _⦋k⦌

variable {F}

/-- The prefix simplex `e₋ = π ∘ e_{k+1}`. -/
def MixedData.base {k l : ℕ} (x : MixedData F k l) : K _⦋k⦌ :=
  (F.obj (x.chain.obj 0)).hom.app _ x.lift

/-- Restriction of a mixed simplex along its two block maps. The new first lift is the old
one restricted and then transported along the chain. -/
def MixedData.restrict {k l k' l' : ℕ} (x : MixedData F k l) (a : Fin (k' + 1) →o Fin (k + 1))
    (β : Fin (l' + 1) →o Fin (l + 1)) : MixedData F k' l' where
  chain := reindex x.chain β
  lift := (chainMap F x.chain (Fin.zero_le (β 0))).app _
    ((F.obj (x.chain.obj 0)).left.map (mkHom a).op x.lift)

theorem MixedData.base_restrict {k l k' l' : ℕ} (x : MixedData F k l)
    (a : Fin (k' + 1) →o Fin (k + 1)) (β : Fin (l' + 1) →o Fin (l + 1)) :
    (x.restrict a β).base = K.map (mkHom a).op x.base := by
  change (F.obj (x.chain.obj (β 0))).hom.app _ ((chainMap F x.chain _).app _ _) = _
  rw [chainMap_hom_app]
  exact NatTrans.naturality_apply (F.obj (x.chain.obj 0)).hom _ x.lift

theorem MixedData.restrict_id {k l : ℕ} (x : MixedData F k l) :
    x.restrict OrderHom.id OrderHom.id = x := by
  obtain ⟨c, e⟩ := x
  change MixedData.mk c ((chainMap F c (le_refl 0)).app _
    ((F.obj (c.obj 0)).left.map (𝟙 ⦋k⦌).op e)) = _
  rw [chainMap_self, op_id, Functor.map_id_apply]
  rfl

theorem MixedData.restrict_restrict {k l k' l' k'' l'' : ℕ} (x : MixedData F k l)
    (a : Fin (k' + 1) →o Fin (k + 1)) (β : Fin (l' + 1) →o Fin (l + 1))
    (a' : Fin (k'' + 1) →o Fin (k' + 1)) (β' : Fin (l'' + 1) →o Fin (l' + 1)) :
    (x.restrict a β).restrict a' β' = x.restrict (a.comp a') (β.comp β') := by
  obtain ⟨c, e⟩ := x
  refine congrArg (MixedData.mk (reindex c (β.comp β'))) ?_
  change (chainMap F c (β.monotone (Fin.zero_le (β' 0)))).app _
      ((F.obj (c.obj (β 0))).left.map (mkHom a').op ((chainMap F c (Fin.zero_le (β 0))).app _
        ((F.obj (c.obj 0)).left.map (mkHom a).op e))) = _
  rw [← NatTrans.naturality_apply, chainMap_app_comp, map_mkHom_map_mkHom]
  rfl

variable (F)

/-- The data of Notation 4.2.3.1 for each cut shape. A cut with empty prefix carries only
the chain, since the maps out of the empty simplex are unique. -/
abbrev CutData (s : Shape) : Type u :=
  match s with
  | .leftOnly k => K _⦋k⦌
  | .rightOnly l => ComposableArrows I l
  | .mixed k l => MixedData F k l

variable {F}

/-- Restriction of the data along a cut-preserving operator. Impossible block maps would
send a vertex into an empty block. -/
def cutAct {new old : Shape} (f : BlockOperator new old) (x : CutData F old) : CutData F new :=
  match new, old with
  | .leftOnly _, .leftOnly _ => K.map (mkHom f.front).op x
  | .rightOnly _, .rightOnly _ => reindex x f.back
  | .leftOnly _, .mixed _ _ => K.map (mkHom f.front).op x.base
  | .rightOnly _, .mixed _ _ => reindex x.chain f.back
  | .mixed _ _, .mixed _ _ => x.restrict f.front f.back
  | .leftOnly _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .mixed _ _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .rightOnly _, .leftOnly _ => Fin.elim0 (f.back 0)
  | .mixed _ _, .leftOnly _ => Fin.elim0 (f.back 0)

theorem cutAct_id {s : Shape} (x : CutData F s) : cutAct (BlockOperator.id s) x = x := by
  cases s with
  | leftOnly n =>
    change K.map (𝟙 ⦋n⦌).op x = x
    rw [op_id, Functor.map_id_apply]
  | rightOnly _ => rfl
  | mixed _ _ => exact MixedData.restrict_id x

theorem cutAct_comp {a b c : Shape} (f : BlockOperator a b) (g : BlockOperator b c)
    (x : CutData F c) : cutAct f (cutAct g x) = cutAct (f.comp g) x := by
  cases a <;> cases b <;> cases c
  all_goals
    first
    | exact Fin.elim0 (f.front 0)
    | exact Fin.elim0 (f.back 0)
    | exact Fin.elim0 (g.front 0)
    | exact Fin.elim0 (g.back 0)
    | rfl
    | exact map_mkHom_map_mkHom K _ _ _
    | exact MixedData.restrict_restrict x _ _ _ _
    | exact (congrArg (K.map _) (MixedData.base_restrict x _ _)).trans (map_mkHom_map_mkHom K _ _ _)

variable (F)

/-- The cut family of Notation 4.2.3.1. -/
def cutFamily : CutFamily.{u} where
  Data := CutData F
  act := cutAct
  act_id := cutAct_id
  act_comp := cutAct_comp

/-- The simplicial set `K_F` of HTT Notation 4.2.3.1. -/
abbrev decompositionSSet : SSet.{u} := (cutFamily F).toSSet

/-- The printed data (ii)–(iv) of Notation 4.2.3.1 for the cut
`{0, …, k} ∪ {k + 1, …, k + l + 1}` with both blocks nonempty. -/
structure PrintedMixed (k l : ℕ) where
  /-- The map `e₋` of clause (ii). -/
  base : K _⦋k⦌
  /-- The chain `I(k+1) → ⋯ → I(n)` of clause (iii). -/
  chain : ComposableArrows I l
  /-- The lifts `e_j` of clause (iv), indexed by the suffix. -/
  lifts : ∀ j, (F.obj (chain.obj j)).left _⦋k⦌
  lifts_hom : ∀ j, (F.obj (chain.obj j)).hom.app _ (lifts j) = base
  lifts_map : ∀ {j j'} (h : j ≤ j'), (chainMap F chain h).app _ (lifts j) = lifts j'

/-- HTT Remark 4.2.3.2: when the suffix is nonempty, the data `e₋` and `{e_j}` are
determined by the first lift `e_{k+1}`, which can be arbitrary. -/
def printedMixedEquiv (k l : ℕ) : PrintedMixed F k l ≃ MixedData F k l where
  toFun e := ⟨e.chain, e.lifts 0⟩
  invFun x := ⟨x.base, x.chain, fun j ↦ (chainMap F x.chain (Fin.zero_le j)).app _ x.lift,
    fun _ ↦ chainMap_hom_app _ _ _, fun _ ↦ chainMap_app_comp _ _ _ _⟩
  left_inv e := by
    obtain ⟨b, c, e, hb, he⟩ := e
    change PrintedMixed.mk ((F.obj (c.obj 0)).hom.app _ (e 0)) c
      (fun j ↦ (chainMap F c (Fin.zero_le j)).app _ (e 0)) _ _ = _
    rw [PrintedMixed.mk.injEq]
    exact ⟨hb 0, rfl, heq_of_eq (funext fun j ↦ he _)⟩
  right_inv x := by
    obtain ⟨c, e⟩ := x
    change MixedData.mk c ((chainMap F c (le_refl 0)).app _ e) = _
    rw [chainMap_self]
    rfl

/-- Restriction of the normal form restricts every printed lift `e_{β(j)}` along the prefix map.
With `MixedData.base_restrict` for `e₋` and `reindex` for the chain, the simplicial operators act
on the printed data of Notation 4.2.3.1 by precomposition. -/
theorem printedMixedEquiv_symm_restrict_lifts {k l k' l' : ℕ} (x : MixedData F k l)
    (a : Fin (k' + 1) →o Fin (k + 1)) (β : Fin (l' + 1) →o Fin (l + 1)) (j : Fin (l' + 1)) :
    ((printedMixedEquiv F k' l').symm (x.restrict a β)).lifts j =
      (F.obj (x.chain.obj (β j))).left.map (mkHom a).op
        (((printedMixedEquiv F k l).symm x).lifts (β j)) := by
  change (chainMap F x.chain (β.monotone (Fin.zero_le j))).app _
      ((chainMap F x.chain (Fin.zero_le (β 0))).app _
        ((F.obj (x.chain.obj 0)).left.map (mkHom a).op x.lift)) =
    (F.obj (x.chain.obj (β j))).left.map (mkHom a).op
      ((chainMap F x.chain (Fin.zero_le (β j))).app _ x.lift)
  rw [← NatTrans.naturality_apply]
  exact chainMap_app_comp x.chain _ _ _

/-- The printed data of Notation 4.2.3.1 for each cut shape. For an empty prefix the maps
`e₋` and `e_j` have the empty simplex as domain, so only the chain remains. -/
abbrev PrintedData (s : Shape) : Type u :=
  match s with
  | .leftOnly k => K _⦋k⦌
  | .rightOnly l => ComposableArrows I l
  | .mixed k l => PrintedMixed F k l

/-- Printed data and the normal form agree on each shape. -/
def printedDataEquiv (s : Shape) : PrintedData F s ≃ CutData F s :=
  match s with
  | .leftOnly _ => Equiv.refl _
  | .rightOnly _ => Equiv.refl _
  | .mixed k l => printedMixedEquiv F k l

/-- An `n`-simplex of `K_F` as printed in Notation 4.2.3.1: a cut of `[n]` with clause (i),
and the data (ii)–(iv) for it. -/
structure PrintedSimplex (n : ℕ) where
  /-- The cut of clause (i). -/
  shape : Shape
  size : shape.total = n + 1
  /-- The data of clauses (ii)–(iv). -/
  data : PrintedData F shape

/-- The `n`-simplices of `K_F` are the printed data of Notation 4.2.3.1. -/
def printedSimplexEquiv (n : ℕ) : PrintedSimplex F n ≃ (decompositionSSet F) _⦋n⦌ where
  toFun x := ⟨x.shape, x.size, printedDataEquiv F x.shape x.data⟩
  invFun x := ⟨x.shape, x.size, (printedDataEquiv F x.shape).symm x.data⟩
  left_inv x := by simp
  right_inv x := by
    obtain ⟨s, h, d⟩ := x
    exact congrArg (CutFamily.Simplex.mk s h) ((printedDataEquiv F s).apply_symm_apply d)

/-- The map `K_F → Δ¹`, sending a simplex to its cut. -/
abbrev projection : decompositionSSet F ⟶ (Δ[1] : SSet.{u}) := (cutFamily F).projection

/-- The inclusion `K ⊆ K_F` of the simplices with empty suffix. -/
def prefixInclusion : K ⟶ decompositionSSet F where
  app n := TypeCat.ofHom fun x ↦ (⟨.leftOnly n.unop.len, rfl, x⟩ : (cutFamily F).Simplex _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (CutFamily.Simplex.restrict_leftOnly (D := cutFamily F) x f.unop.toOrderHom).symm

/-- The inclusion `N(I) ⊆ K_F` of the simplices with empty prefix. -/
def nerveInclusion : nerve I ⟶ decompositionSSet F where
  app n := TypeCat.ofHom fun c ↦
    (⟨.rightOnly n.unop.len, Nat.zero_add _, c⟩ : (cutFamily F).Simplex _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun c ↦
    (CutFamily.Simplex.restrict_rightOnly (D := cutFamily F) c f.unop.toOrderHom).symm

/-- The vertex `X_I` of `N(I) ⊆ K_F`. -/
def vertex (i : I) : (decompositionSSet F) _⦋0⦌ :=
  (nerveInclusion F).app _ (ComposableArrows.mk₀ i)

instance mono_prefixInclusion : Mono (prefixInclusion F) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ h ↦ eq_of_heq (CutFamily.Simplex.mk.inj h).2

instance mono_nerveInclusion : Mono (nerveInclusion F) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ h ↦ eq_of_heq (CutFamily.Simplex.mk.inj h).2

/-- The fibre of `K_F → Δ¹` over the vertex `0` is `K`. -/
theorem projection_app_eq_const_zero_iff {n : ℕ} (x : (decompositionSSet F) _⦋n⦌) :
    (projection F).app (op ⦋n⦌) x = SSet.stdSimplex.const 1 0 (op ⦋n⦌) ↔
      ∃ y, (prefixInclusion F).app (op ⦋n⦌) y = x := by
  refine (CutFamily.projection_app_eq_const_zero_iff (D := cutFamily F) x).trans ?_
  constructor
  · obtain ⟨s, h, d⟩ := x
    rintro (rfl : s = _)
    exact ⟨d, rfl⟩
  · rintro ⟨y, rfl⟩
    rfl

/-- The fibre of `K_F → Δ¹` over the vertex `1` is `N(I)`. -/
theorem projection_app_eq_const_one_iff {n : ℕ} (x : (decompositionSSet F) _⦋n⦌) :
    (projection F).app (op ⦋n⦌) x = SSet.stdSimplex.const 1 1 (op ⦋n⦌) ↔
      ∃ c, (nerveInclusion F).app (op ⦋n⦌) c = x := by
  refine (CutFamily.projection_app_eq_const_one_iff (D := cutFamily F) x).trans ?_
  constructor
  · obtain ⟨s, h, d⟩ := x
    rintro (rfl : s = _)
    exact ⟨d, rfl⟩
  · rintro ⟨c, rfl⟩
    rfl

end Diagram

section Faces

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- The face of a mixed simplex spanned by its prefix is `e₋`. -/
theorem restrict_inl_mixed {p q : ℕ} (x : MixedData F p q)
    (h : (Shape.mixed p q).total = p + q + 2) :
    (⟨.mixed p q, h, x⟩ : (cutFamily F).Simplex (p + q + 1)).restrict
      (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom = ⟨.leftOnly p, rfl, x.base⟩ := by
  refine (CutFamily.Simplex.restrict_inl_mixed (D := cutFamily F) x h).trans ?_
  change (⟨.leftOnly p, rfl, K.map (𝟙 ⦋p⦌).op x.base⟩ : (cutFamily F).Simplex p) = _
  rw [op_id, Functor.map_id_apply]

/-- The face of a mixed simplex spanned by its suffix is its chain. -/
theorem restrict_inr_mixed {p q : ℕ} (x : MixedData F p q)
    (h : (Shape.mixed p q).total = p + q + 2) :
    (⟨.mixed p q, h, x⟩ : (cutFamily F).Simplex (p + q + 1)).restrict
      (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.rightOnly q, Nat.zero_add _, x.chain⟩ :=
  CutFamily.Simplex.restrict_inr_mixed (D := cutFamily F) x h

/-- Every restriction of a vertex `X_I` keeps the empty prefix. -/
theorem vertex_restrict (i : I) {n : ℕ} (α : Fin (n + 1) →o Fin 1) :
    (vertex F i).restrict α =
      ⟨.rightOnly n, Nat.zero_add _, reindex (ComposableArrows.mk₀ i) α⟩ :=
  CutFamily.Simplex.restrict_rightOnly (D := cutFamily F) _ α

theorem prefixInclusion_comp_projection :
    prefixInclusion F ≫ projection F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    CutFamily.projection_app_leftOnly (D := cutFamily F) x)

theorem nerveInclusion_comp_projection :
    nerveInclusion F ≫ projection F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    CutFamily.projection_app_rightOnly (D := cutFamily F) c)

/-- A simplex `Δⁿ → K_F` over the vertex `0` of `Δ¹` factors through `K`. -/
theorem exists_eq_comp_prefixInclusion {n : ℕ} (w : Δ[n] ⟶ decompositionSSet F)
    (hw : w ≫ projection F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ∃ x, w = x ≫ prefixInclusion F := by
  obtain ⟨y, hy⟩ := (projection_app_eq_const_zero_iff F (SSet.yonedaEquiv w)).1
    (congrArg SSet.yonedaEquiv hw)
  refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp, hy, Equiv.symm_apply_apply]

/-- A simplex `Δⁿ → K_F` over the vertex `1` of `Δ¹` factors through `N(I)`. -/
theorem exists_eq_comp_nerveInclusion {n : ℕ} (w : Δ[n] ⟶ decompositionSSet F)
    (hw : w ≫ projection F = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    ∃ c, w = c ≫ nerveInclusion F := by
  obtain ⟨y, hy⟩ := (projection_app_eq_const_one_iff F (SSet.yonedaEquiv w)).1
    (congrArg SSet.yonedaEquiv hw)
  refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp, hy, Equiv.symm_apply_apply]

end Faces

section Functoriality

variable {K K' : SSet.{u}} {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- A map from a diagram `F' : J → (Set_Δ)_{/K'}` to `F : I → (Set_Δ)_{/K}` over `K' → K`. -/
structure DiagramHom (F' : J ⥤ Over K') (F : I ⥤ Over K) where
  /-- The map of base simplicial sets. -/
  base : K' ⟶ K
  /-- The map of index categories. -/
  index : J ⥤ I
  /-- The maps `F'(j) → F(index j)`. -/
  lift : ∀ j, (F'.obj j).left ⟶ (F.obj (index.obj j)).left
  lift_hom : ∀ j, lift j ≫ (F.obj (index.obj j)).hom = (F'.obj j).hom ≫ base
  lift_naturality : ∀ {j j' : J} (g : j ⟶ j'),
    (F'.map g).left ≫ lift j' = lift j ≫ (F.map (index.map g)).left

namespace DiagramHom

variable {F' : J ⥤ Over K'} {F : I ⥤ Over K} (h : DiagramHom F' F)

/-- The induced map on mixed simplices in normal form. -/
def mixed {k l : ℕ} (x : MixedData F' k l) : MixedData F k l :=
  ⟨x.chain ⋙ h.index, (h.lift _).app _ x.lift⟩

theorem base_mixed {k l : ℕ} (x : MixedData F' k l) :
    (h.mixed x).base = h.base.app _ x.base := by
  change (F.obj (h.index.obj (x.chain.obj 0))).hom.app _ ((h.lift _).app _ x.lift) = _
  rw [← NatTrans.comp_app_apply, h.lift_hom]
  rfl

theorem mixed_restrict {k l k' l' : ℕ} (x : MixedData F' k l)
    (a : Fin (k' + 1) →o Fin (k + 1)) (β : Fin (l' + 1) →o Fin (l + 1)) :
    h.mixed (x.restrict a β) = (h.mixed x).restrict a β := by
  obtain ⟨c, e⟩ := x
  refine congrArg (MixedData.mk (reindex (c ⋙ h.index) β)) ?_
  change (h.lift _).app _ ((F'.map (c.map _)).left.app _ ((F'.obj (c.obj 0)).left.map _ e)) =
    (F.map (h.index.map (c.map _))).left.app _
      ((F.obj (h.index.obj (c.obj 0))).left.map _ ((h.lift _).app _ e))
  rw [← NatTrans.comp_app_apply, h.lift_naturality, NatTrans.comp_app_apply,
    NatTrans.naturality_apply]

/-- The induced map of cut families. -/
def cutHom : (cutFamily F').Hom (cutFamily F) where
  app s := match s with
    | .leftOnly _ => fun x ↦ h.base.app _ x
    | .rightOnly _ => fun c ↦ c ⋙ h.index
    | .mixed _ _ => fun x ↦ h.mixed x
  comm {a b} f x := by
    cases a <;> cases b
    all_goals
      first
      | exact Fin.elim0 (f.front 0)
      | exact Fin.elim0 (f.back 0)
      | rfl
      | exact NatTrans.naturality_apply h.base _ x
      | exact h.mixed_restrict x _ _
      | exact (NatTrans.naturality_apply h.base _ _).trans
          (congrArg (K.map _) (h.base_mixed x).symm)

/-- The induced map `K'_{F'} → K_F`. -/
def map : decompositionSSet F' ⟶ decompositionSSet F := h.cutHom.toSSetHom

variable (F) in
/-- The identity map of a diagram. -/
def id : DiagramHom F F where
  base := 𝟙 K
  index := 𝟭 I
  lift _ := 𝟙 _
  lift_hom _ := by simp
  lift_naturality _ := by simp

/-- The composite of two maps of diagrams. -/
def comp {K'' : SSet.{u}} {L : Type u} [SmallCategory L] {F'' : L ⥤ Over K''}
    (h' : DiagramHom F'' F') : DiagramHom F'' F where
  base := h'.base ≫ h.base
  index := h'.index ⋙ h.index
  lift j := h'.lift j ≫ h.lift (h'.index.obj j)
  lift_hom j := by
    change h'.lift j ≫ h.lift (h'.index.obj j) ≫ (F.obj (h.index.obj (h'.index.obj j))).hom = _
    rw [h.lift_hom, ← Category.assoc, h'.lift_hom, Category.assoc]
  lift_naturality {j j'} g := by
    change (F''.map g).left ≫ h'.lift j' ≫ h.lift (h'.index.obj j') =
      (h'.lift j ≫ h.lift (h'.index.obj j)) ≫ (F.map (h.index.map (h'.index.map g))).left
    rw [← Category.assoc, h'.lift_naturality, Category.assoc, h.lift_naturality, Category.assoc]

theorem prefixInclusion_comp_map : prefixInclusion F' ≫ h.map = h.base ≫ prefixInclusion F :=
  rfl

theorem nerveInclusion_comp_map :
    nerveInclusion F' ≫ h.map = nerveMap h.index ≫ nerveInclusion F :=
  rfl

theorem map_comp_projection : h.map ≫ projection F = projection F' :=
  rfl

variable (F) in
theorem map_id : (DiagramHom.id F).map = 𝟙 (decompositionSSet F) := by
  have e : ∀ s d, (DiagramHom.id F).cutHom.app s d = d := by
    intro s
    cases s <;> exact fun _ ↦ rfl
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) s hs) (e s d)

theorem map_comp {K'' : SSet.{u}} {L : Type u} [SmallCategory L] {F'' : L ⥤ Over K''}
    (h' : DiagramHom F'' F') : (h.comp h').map = h'.map ≫ h.map := by
  have e : ∀ s d, (h.comp h').cutHom.app s d = h.cutHom.app s (h'.cutHom.app s d) := by
    intro s
    cases s <;> exact fun _ ↦ rfl
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) s hs) (e s d)

theorem map_vertex (j : J) : h.map.app _ (vertex F' j) = vertex F (h.index.obj j) := by
  exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) (.rightOnly 0) (Nat.zero_add _))
    (ComposableArrows.ext₀ rfl)

end DiagramHom

end Functoriality

section Cone

open LeanFormalizations.Quasicategories (UniqueMixedSimplices)

variable (K : SSet.{u})

/-- `K` over itself, indexed by the terminal category. -/
abbrev pointDiagram : Discrete PUnit.{u + 1} ⥤ Over K :=
  Functor.fromPUnit (Over.mk (𝟙 K))

/-- The vertex of `K_F` for the one-object diagram. -/
abbrev conePoint : (Δ[0] : SSet.{u}) ⟶ decompositionSSet (pointDiagram K) :=
  SSet.const (vertex (pointDiagram K) ⟨⟨⟩⟩)

instance mono_conePoint : Mono (conePoint K) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ _ ↦ SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦
        @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _)))

variable {K}

/-- For the one-object diagram, a simplex with empty prefix is unique. -/
theorem pointDiagram_eq_of_rightOnly {n : ℕ} (x y : (decompositionSSet (pointDiagram K)) _⦋n⦌)
    (hx : x.shape = .rightOnly n) (hy : y.shape = .rightOnly n) : x = y := by
  obtain ⟨_, _, c⟩ := x
  obtain ⟨_, _, c'⟩ := y
  cases hx
  cases hy
  exact congrArg _ (Functor.punit_ext' c c')

theorem conePoint_shape {n : ℕ} (y : Δ[n] ⟶ (Δ[0] : SSet.{u})) :
    (SSet.yonedaEquiv (y ≫ conePoint K)).shape = .rightOnly n :=
  congrArg CutFamily.Simplex.shape (vertex_restrict (pointDiagram K) ⟨⟨⟩⟩ _)

/-- For the one-object diagram `K`, each pair of simplices of `K` and of the cone point extends
uniquely to a mixed simplex. This is the recognition criterion for the join `K ⋆ Δ⁰`. -/
theorem uniqueMixedSimplices_pointDiagram :
    UniqueMixedSimplices (prefixInclusion (pointDiagram K)) (conePoint K) := by
  intro p q x y
  have size : (Shape.mixed p q).total = p + q + 1 + 1 := by
    simp only [Shape.total, Shape.frontCount, Shape.backCount]
    omega
  let s : (decompositionSSet (pointDiagram K)) _⦋p + q + 1⦌ :=
    ⟨.mixed p q, size, ⟨(Functor.const _).obj ⟨⟨⟩⟩, SSet.yonedaEquiv x⟩⟩
  have hl : (decompositionSSet (pointDiagram K)).map
      (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).op s =
        (prefixInclusion (pointDiagram K)).app _ (SSet.yonedaEquiv x) :=
    restrict_inl_mixed _ _ size
  refine ⟨SSet.yonedaEquiv.symm s, ⟨?_, ?_⟩, fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  · rw [SSet.yonedaEquiv_symm_naturality_left, hl, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_eq]
    exact pointDiagram_eq_of_rightOnly _ _
      (congrArg CutFamily.Simplex.shape (restrict_inr_mixed _ _ size)) (conePoint_shape y)
  · rw [Equiv.eq_symm_apply]
    have h₁ := congrArg SSet.yonedaEquiv ht₁
    have h₂ := congrArg
      (fun w : Δ[q] ⟶ decompositionSSet (pointDiagram K) ↦ (SSet.yonedaEquiv w).shape) ht₂
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h₁
    simp only [← SSet.yonedaEquiv_naturality, conePoint_shape] at h₂
    generalize SSet.yonedaEquiv t = σ at h₁ h₂
    obtain ⟨sh, hs, d⟩ := σ
    let σ : (cutFamily (pointDiagram K)).Simplex (p + q + 1) := ⟨sh, hs, d⟩
    have h₁' : σ.restrict (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.leftOnly p, rfl, SSet.yonedaEquiv x⟩ := h₁
    have h₂' : (σ.restrict (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom).shape =
        .rightOnly q := h₂
    obtain rfl : sh = .mixed p q := σ.shape_eq_mixed (congrArg CutFamily.Simplex.shape h₁') h₂'
    obtain ⟨c, e⟩ := d
    rw [restrict_inl_mixed] at h₁'
    have he : e = SSet.yonedaEquiv x := eq_of_heq (CutFamily.Simplex.mk.inj h₁').2
    subst he
    exact congrArg (fun c ↦ (⟨.mixed p q, hs, ⟨c, _⟩⟩ : (cutFamily _).Simplex _))
      (Functor.punit_ext' _ _)

variable (K)

/-- The comparison `K^▷ → K_F` for the one-object diagram `K`, extending the inclusion of `K`
and sending the cone point to the vertex. -/
def coneComparison : simplicialRightCone K ⟶ decompositionSSet (pointDiagram K) :=
  Classical.choose uniqueMixedSimplices_pointDiagram.existsUnique.exists

theorem simplicialJoinInl_coneComparison :
    simplicialJoinInl K Δ[0] ≫ coneComparison K = prefixInclusion (pointDiagram K) :=
  (Classical.choose_spec uniqueMixedSimplices_pointDiagram.existsUnique.exists).1

theorem simplicialJoinInr_coneComparison :
    simplicialJoinInr K Δ[0] ≫ coneComparison K = conePoint K :=
  (Classical.choose_spec uniqueMixedSimplices_pointDiagram.existsUnique.exists).2

/-- For the one-object diagram `K` over itself, `K_F` is the right cone `K^▷`. -/
instance isIso_coneComparison : IsIso (coneComparison K) :=
  uniqueMixedSimplices_pointDiagram.isIso (projection (pointDiagram K))
    (prefixInclusion_comp_projection _)
    (by
      rw [SSet.const_comp]
      exact congrArg SSet.const (CutFamily.objMk₁_zero_eq_const 0))
    (fun _ w hw ↦ exists_eq_comp_prefixInclusion _ w hw)
    (fun n w hw ↦ ⟨SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0), by
      apply SSet.yonedaEquiv.injective
      refine pointDiagram_eq_of_rightOnly _ _ ?_ (conePoint_shape _)
      obtain ⟨c, rfl⟩ := exists_eq_comp_nerveInclusion _ w hw
      rfl⟩)
    _ (simplicialJoinInl_coneComparison K) (simplicialJoinInr_coneComparison K)

end Cone

section ConeMap

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)

/-- The map from `K_I` over itself, indexed by the terminal category, to the diagram `F` at
the object `I`. -/
def pointHom (i : I) : DiagramHom (pointDiagram (F.obj i).left) F where
  base := (F.obj i).hom
  index := Functor.fromPUnit i
  lift _ := 𝟙 _
  lift_hom _ := by simp
  lift_naturality _ := by simp

/-- The map `π'_I : K_I^▷ → K_F` of HTT §4.2.3. -/
def coneMap (i : I) : simplicialRightCone (F.obj i).left ⟶ decompositionSSet F :=
  coneComparison (F.obj i).left ≫ (pointHom F i).map

/-- The square of HTT §4.2.3 commutes: `K_I → K_I^▷ → K_F` is `K_I → K ⊆ K_F`. -/
theorem simplicialRightConeDiagram_coneMap (i : I) :
    simplicialRightConeDiagram.app (F.obj i).left ≫ coneMap F i =
      (F.obj i).hom ≫ prefixInclusion F := by
  have h : simplicialRightConeDiagram.app (F.obj i).left ≫ coneComparison (F.obj i).left =
      prefixInclusion _ := simplicialJoinInl_coneComparison _
  rw [coneMap, ← Category.assoc, h]
  exact (pointHom F i).prefixInclusion_comp_map

/-- `π'_I` carries the cone point of `K_I^▷` to the vertex `X_I`. -/
theorem coneMap_vertex (i : I) :
    (coneMap F i).app _ (simplicialRightConeVertex (F.obj i).left) = vertex F i := by
  have h : simplicialRightConePoint.app (F.obj i).left ≫ coneComparison (F.obj i).left =
      conePoint _ := simplicialJoinInr_coneComparison _
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ coneMap F i) = _
  rw [coneMap, ← Category.assoc, h, SSet.const_comp, SSet.yonedaEquiv_const]
  exact (pointHom F i).map_vertex _

variable (K) in
/-- For `K` over itself, indexed by the terminal category, `π'` is the comparison `K^▷ → K_F`. -/
theorem coneMap_pointDiagram : coneMap (pointDiagram K) ⟨⟨⟩⟩ = coneComparison K := by
  have e : (pointHom (pointDiagram K) ⟨⟨⟩⟩).map = 𝟙 (decompositionSSet (pointDiagram K)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly _ => rfl
    | rightOnly _ =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (pointDiagram K)) _ hs)
        (Functor.punit_ext' _ _)
    | mixed _ _ =>
      exact congrArg (fun c ↦ (⟨.mixed _ _, hs, ⟨c, d.lift⟩⟩ : (cutFamily _).Simplex _))
        (Functor.punit_ext' _ _)
  rw [coneMap, e]
  exact Category.comp_id _

end ConeMap

end

end HigherToposTheory.DiagramDecomposition
