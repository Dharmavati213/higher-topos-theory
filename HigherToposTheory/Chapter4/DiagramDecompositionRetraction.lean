module

public import HigherToposTheory.Chapter4.LastVertexMap
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.Data.Nat.Find

/-!
# Canonical decomposition of a simplicial diagram

[HTT Notation 4.2.3.1 and Lemma 4.2.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=272),
April 2017 IAS edition. We specialize the construction to the category-of-simplices
diagram of an arbitrary simplicial set K. We give the global simplicial set K_F,
a pure-prefix inclusion, and a retraction using the source evaluation formula.
The actual Book category of simplices is isomorphic to our canonical
costructured-arrow presentation, and evaluation on its suffix endpoint is
the existing Book last-vertex map. The general diagram construction and its
source cofinality proof remain separate.

Keima Akasaka supplied the [checked Book candidate](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1957#issuecomment-7774636601).
-/

public section
universe u

local notation "⦋" n "⦌" => SimplexCategory.mk n
local notation3 "Δ[" n "]" => SSet.stdSimplex.obj (SimplexCategory.mk n)

namespace HigherToposTheory.DiagramDecompositionRetraction

/-- The finite-ordinal splice specified by the cut in HTT 4.2.3.1. -/
@[expose] def ordSplice {k l m : ℕ} (a : Fin k →o Fin m) (b : Fin l →o Fin m)
    (cross : ∀ i j, a i ≤ b j) : Fin (k+l) →o Fin m where
  toFun := Fin.addCases a b
  monotone' := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · intro h
      simp only [Fin.addCases_left]
      apply a.monotone
      exact h
    · intro _
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact cross _ _
    · intro h
      have hbad : _ := h
      simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hbad
      omega
    · intro h
      simp only [Fin.addCases_right]
      apply b.monotone
      have h' : _ := h
      simp only [Fin.le_def, Fin.val_natAdd] at h' ⊢
      omega

/-- In a mixed simplex, the transported prefix is bounded by the image of the
last vertex of the first suffix simplex, hence by every selected suffix vertex. -/
@[expose] def retractionOrderMap {k l d₀ d : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : Fin (d₀+1) →o Fin (d+1))
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p (Fin.last d₀)) :
    Fin (k+(l+1)) →o Fin (d+1) :=
  ordSplice (p.comp a) tail fun i j ↦
    (p.monotone (Fin.le_last (a i))).trans
      (htail ▸ tail.monotone (Fin.zero_le j))

/-- Transporting to a new final simplex commutes with this mixed selection,
including the degenerate surviving-tail case. -/
theorem retractionOrderMap_postcomp {k l d₀ d e : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : Fin (d₀+1) →o Fin (d+1))
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p (Fin.last d₀))
    (q : Fin (d+1) →o Fin (e+1)) :
    q.comp (retractionOrderMap a p tail htail) =
      retractionOrderMap a (q.comp p) (q.comp tail) (congrArg q htail) := by
  ext i
  induction i using Fin.addCases
  · simp [retractionOrderMap, ordSplice]
  · simp [retractionOrderMap, ordSplice, Fin.addCases_right]

open CategoryTheory SimplexCategory

/-- The actual simplex-category morphism used by the mixed retraction formula. -/
@[expose] def retractionOrdinal {k l d₀ d : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : ⦋d₀⦌ ⟶ ⦋d⦌)
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p.toOrderHom (Fin.last d₀)) :
    ⦋k+l⦌ ⟶ ⦋d⦌ := mkHom (retractionOrderMap (k := k) (l := l) a p.toOrderHom tail htail)

theorem retractionOrdinal_tail {k l d₀ d : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : ⦋d₀⦌ ⟶ ⦋d⦌)
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p.toOrderHom (Fin.last d₀))
    (j : Fin (l+1)) :
    (retractionOrdinal a p tail htail).toOrderHom (Fin.natAdd k j) = tail j := by
  simp [retractionOrdinal, retractionOrderMap, ordSplice, Fin.addCases_right]

theorem retractionOrdinal_postcomp {k l d₀ d e : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : ⦋d₀⦌ ⟶ ⦋d⦌)
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p.toOrderHom (Fin.last d₀))
    (q : ⦋d⦌ ⟶ ⦋e⦌) :
    retractionOrdinal a p tail htail ≫ q =
      retractionOrdinal a (p ≫ q) (q.toOrderHom.comp tail) (congrArg q.toOrderHom htail) :=
  congrArg mkHom (retractionOrderMap_postcomp a p.toOrderHom tail htail q.toOrderHom)

/-- Restriction of a mixed ordinal with a nonempty retained suffix. The arbitrary
ordinal map `α` induces the prefix and suffix index maps `αprefix`, `αtail`.
The arrows `t`, `p'`, `q` pass through the new first and last suffix simplices.
The two chain equations precisely express passage back to the original last simplex. -/
theorem retractionOrderMap_restrict_nonempty_suffix {k l d₀ d k' l' d₀' d' : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : Fin (d₀+1) →o Fin (d+1))
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p (Fin.last d₀))
    (α : Fin (k'+(l'+1)) →o Fin (k+(l+1)))
    (αprefix : Fin k' →o Fin k) (αtail : Fin (l'+1) →o Fin (l+1))
    (αleft : ∀ i, α (Fin.castAdd (l'+1) i) = Fin.castAdd (l+1) (αprefix i))
    (αright : ∀ j, α (Fin.natAdd k' j) = Fin.natAdd k (αtail j))
    (t : Fin (d₀+1) →o Fin (d₀'+1)) (p' : Fin (d₀'+1) →o Fin (d'+1))
    (tail' : Fin (l'+1) →o Fin (d'+1)) (htail' : tail' 0 = p' (Fin.last d₀'))
    (q : Fin (d'+1) →o Fin (d+1))
    (path : q.comp (p'.comp t) = p) (vertices : q.comp tail' = tail.comp αtail) :
    q.comp (retractionOrderMap (t.comp (a.comp αprefix)) p' tail' htail') =
      (retractionOrderMap a p tail htail).comp α := by
  apply DFunLike.ext
  intro j
  induction j using Fin.addCases with
  | left i =>
    change q (Fin.addCases (p'.comp (t.comp (a.comp αprefix))) tail' (Fin.castAdd (l'+1) i)) =
      Fin.addCases (p.comp a) tail (α (Fin.castAdd (l'+1) i))
    rw [αleft, Fin.addCases_left, Fin.addCases_left]
    exact DFunLike.congr_fun path (a (αprefix i))
  | right i =>
    change q (Fin.addCases (p'.comp (t.comp (a.comp αprefix))) tail' (Fin.natAdd k' i)) =
      Fin.addCases (p.comp a) tail (α (Fin.natAdd k' i))
    rw [αright, Fin.addCases_right, Fin.addCases_right]
    exact DFunLike.congr_fun vertices i

/-- If the last vertex of an ordinal map lands before the cut, monotonicity
makes every vertex land there. This is the induced ordinal map to the prefix. -/
@[expose] def restrictToRetainedPrefix {n k l : ℕ} (α : Fin (n+1) →o Fin (k+l))
    (h : (α (Fin.last n)).val < k) : Fin (n+1) →o Fin k where
  toFun i := ⟨(α i).val, lt_of_le_of_lt (α.monotone (Fin.le_last i)) h⟩
  monotone' _ _ hij := α.monotone hij

/-- The all-prefix restriction of the ordinal selector is the original
prefix map transported to the old last simplex. -/
theorem retractionOrderMap_restrict_empty_suffix {k l d₀ d n : ℕ}
    (a : Fin k →o Fin (d₀+1)) (p : Fin (d₀+1) →o Fin (d+1))
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p (Fin.last d₀))
    (α : Fin (n+1) →o Fin (k+(l+1))) (h : (α (Fin.last n)).val < k) :
    (retractionOrderMap a p tail htail).comp α =
      p.comp (a.comp (restrictToRetainedPrefix α h)) := by
  apply DFunLike.ext
  intro i
  have hi : α i = Fin.castAdd (l+1) (restrictToRetainedPrefix α h i) := Fin.ext rfl
  change Fin.addCases (p.comp a) tail (α i) = p (a (restrictToRetainedPrefix α h i))
  rw [hi, Fin.addCases_left]
  rfl

/-- The empty-tail restriction is natural after evaluation by the actual
old terminal simplex in K. The right side is the restriction of the original
prefix map, not a simplex chosen at a nonexistent terminal object. -/
theorem retractionSimplex_restrict_empty_suffix {K : SSet.{u}} {k l d₀ d n : ℕ}
    (a : Fin (k+1) →o Fin (d₀+1)) (p : ⦋d₀⦌ ⟶ ⦋d⦌)
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p.toOrderHom (Fin.last d₀))
    (σ : (Δ[d] : SSet.{u}) ⟶ K)
    (α : ⦋n⦌ ⟶ ⦋(k+1)+l⦌) (h : (α.toOrderHom (Fin.last n)).val < k+1) :
    SSet.stdSimplex.map α ≫ SSet.stdSimplex.map (retractionOrdinal a p tail htail) ≫ σ =
      SSet.stdSimplex.map (mkHom (restrictToRetainedPrefix (k := k+1) (l := l+1) α.toOrderHom h)) ≫
        SSet.stdSimplex.map (mkHom (p.toOrderHom.comp a)) ≫ σ := by
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  have eq : α ≫ retractionOrdinal a p tail htail =
      mkHom (restrictToRetainedPrefix (k := k+1) (l := l+1) α.toOrderHom h) ≫ mkHom (p.toOrderHom.comp a) :=
    SimplexCategory.Hom.ext _ _ (retractionOrderMap_restrict_empty_suffix a p.toOrderHom tail htail
      α.toOrderHom h)
  exact congrArg (fun f ↦ SSet.stdSimplex.map f ≫ σ) eq

/-- Source packaging: the subject is the original prefix simplex `e₋`,
because compatibility says that its transport into the old last suffix
has precisely the same evaluation in K. -/
theorem retractionSimplex_restrict_empty_suffix_to_prefix {K : SSet.{u}} {k l d₀ d n : ℕ}
    (a : Fin (k+1) →o Fin (d₀+1)) (p : ⦋d₀⦌ ⟶ ⦋d⦌)
    (tail : Fin (l+1) →o Fin (d+1)) (htail : tail 0 = p.toOrderHom (Fin.last d₀))
    (σ : (Δ[d] : SSet.{u}) ⟶ K) (prefixSimplex : (Δ[k] : SSet.{u}) ⟶ K)
    (eval : SSet.stdSimplex.map (mkHom (p.toOrderHom.comp a)) ≫ σ = prefixSimplex)
    (α : ⦋n⦌ ⟶ ⦋(k+1)+l⦌) (h : (α.toOrderHom (Fin.last n)).val < k+1) :
    SSet.stdSimplex.map α ≫ SSet.stdSimplex.map (retractionOrdinal a p tail htail) ≫ σ =
      SSet.stdSimplex.map (mkHom
        (restrictToRetainedPrefix (k := k+1) (l := l+1) α.toOrderHom h)) ≫ prefixSimplex := by
  rw [retractionSimplex_restrict_empty_suffix a p tail htail σ α h, eval]

end HigherToposTheory.DiagramDecompositionRetraction

namespace HigherToposTheory.DiagramDecompositionRetraction.Assembly
open CategoryTheory SimplexCategory
noncomputable section

/-- The canonical category of standard-simplex maps into K, in the
costructured-arrow presentation. -/
abbrev SimplexOver (K : SSet.{u}) := CostructuredArrow SSet.stdSimplex K

/-- The positive-prefix, nonempty-suffix case of the printed mixed simplex.
Only the lift into the first suffix simplex is data, as in Remark 4.2.3.2. -/
structure MixedSimplex (K : SSet.{u}) (k l : ℕ) where
  suffix : ComposableArrows (SimplexOver K) l
  prefixLift : ⦋k⦌ ⟶ (suffix.obj 0).left

variable {K : SSet.{u}} {k l : ℕ}

/-- The ordinal chain of the simplex-over-K suffix chain. -/
@[expose] def MixedSimplex.ordinals (e : MixedSimplex K k l) : ComposableArrows SimplexCategory l :=
  e.suffix ⋙ CostructuredArrow.proj SSet.stdSimplex K

/-- Transport along a composable chain, with the proof of i≤j irrelevant. -/
@[expose] def step {l : ℕ} (c : ComposableArrows SimplexCategory l) {i j : Fin (l+1)}
    (h : i ≤ j) : c.obj i ⟶ c.obj j :=
  c.map (homOfLE h)

theorem step_comp {l : ℕ} (c : ComposableArrows SimplexCategory l) {i j m : Fin (l+1)}
    (h₁ : i ≤ j) (h₂ : j ≤ m) :
    step c h₁ ≫ step c h₂ = step c (h₁.trans h₂) := by
  rw [step, step, step, ← Functor.map_comp]
  congr 1

/-- Reindexing a chain along an arbitrary monotone map, including repetitions. -/
@[expose] def reindex {C : Type*} [Category* C] {l l' : ℕ}
    (c : ComposableArrows C l) (β : Fin (l'+1) →o Fin (l+1)) :
    ComposableArrows C l' := β.monotone.functor ⋙ c

theorem step_reindex {l l' : ℕ} (c : ComposableArrows SimplexCategory l)
    (β : Fin (l'+1) →o Fin (l+1)) {i j : Fin (l'+1)} (h : i ≤ j) :
    step (reindex c β) h = step c (β.monotone h) := rfl

/-- The ordered list of last vertices transported to the final suffix simplex. -/
@[expose] def suffixMaxima {l : ℕ} (c : ComposableArrows SimplexCategory l) :
    Fin (l+1) →o Fin ((c.obj (Fin.last l)).len+1) where
  toFun i := (step c (Fin.le_last i)).toOrderHom (Fin.last (c.obj i).len)
  monotone' := by
    intro i j hij
    change (step c (Fin.le_last i)).toOrderHom (Fin.last (c.obj i).len) ≤
      (step c (Fin.le_last j)).toOrderHom (Fin.last (c.obj j).len)
    rw [← step_comp c hij (Fin.le_last j)]
    exact (step c (Fin.le_last j)).toOrderHom.monotone (Fin.le_last _)

theorem prefix_transport_square {l l' : ℕ} (c : ComposableArrows SimplexCategory l)
    (β : Fin (l'+1) →o Fin (l+1)) :
    (step c (Fin.le_last (β (Fin.last l')))).toOrderHom.comp
      ((step (reindex c β) (Fin.zero_le (Fin.last l'))).toOrderHom.comp
        (step c (Fin.zero_le (β 0))).toOrderHom) =
      (step c (Fin.zero_le (Fin.last l))).toOrderHom := by
  rw [step_reindex]
  change ((step c (Fin.zero_le (β 0)) ≫
    step c (β.monotone (Fin.zero_le (Fin.last l')))) ≫
    step c (Fin.le_last (β (Fin.last l')))).toOrderHom = _
  rw [step_comp, step_comp]

theorem suffix_maxima_square {l l' : ℕ} (c : ComposableArrows SimplexCategory l)
    (β : Fin (l'+1) →o Fin (l+1)) :
    (step c (Fin.le_last (β (Fin.last l')))).toOrderHom.comp
      (suffixMaxima (reindex c β)) = (suffixMaxima c).comp β := by
  apply DFunLike.ext
  intro j
  change (step c (Fin.le_last (β (Fin.last l')))).toOrderHom
          ((step (reindex c β) (Fin.le_last j)).toOrderHom
            (Fin.last (c.obj (β j)).len)) = _
  rw [step_reindex]
  change (step c (β.monotone (Fin.le_last j)) ≫
    step c (Fin.le_last (β (Fin.last l')))).toOrderHom
    (Fin.last (c.obj (β j)).len) = _
  rw [step_comp]
  rfl

/-- Actual restriction of the record: move the prefix lift to the new first
suffix before interpreting it over K. -/
@[expose] def MixedSimplex.restrict (e : MixedSimplex K k l) {k' l' : ℕ}
    (a : ⦋k'⦌ ⟶ ⦋k⦌) (β : Fin (l'+1) →o Fin (l+1)) : MixedSimplex K k' l' where
  suffix := reindex e.suffix β
  prefixLift := a ≫ e.prefixLift ≫ step e.ordinals (Fin.zero_le (β 0))

/-- The actual original prefix simplex in K. -/
@[expose] def MixedSimplex.prefixSimplex (e : MixedSimplex K k l) :
    (Δ[k] : SSet.{u}) ⟶ K :=
  SSet.stdSimplex.map e.prefixLift ≫ (e.suffix.obj 0).hom

/-- The ordinal morphism to the last simplex of the actual suffix chain. -/
@[expose] def MixedSimplex.evalOrdinal (e : MixedSimplex K k l) :
    ⦋(k+1)+l⦌ ⟶ (e.suffix.obj (Fin.last l)).left :=
  retractionOrdinal (k := k+1) (l := l) e.prefixLift.toOrderHom
    (step e.ordinals (Fin.zero_le (Fin.last l))) (suffixMaxima e.ordinals) rfl

/-- Evaluation of a mixed simplex in K by the original source formula. -/
@[expose] def MixedSimplex.eval (e : MixedSimplex K k l) :
    (Δ[(k+1)+l] : SSet.{u}) ⟶ K :=
  SSet.stdSimplex.map e.evalOrdinal ≫ (e.suffix.obj (Fin.last l)).hom

/-- Transporting the prefix to the last suffix does not change its evaluation
in K: this uses the actual costructured-arrow commuting equation. -/
theorem MixedSimplex.prefix_through_last (e : MixedSimplex K k l) :
    SSet.stdSimplex.map (e.prefixLift ≫ step e.ordinals (Fin.zero_le (Fin.last l))) ≫
      (e.suffix.obj (Fin.last l)).hom = e.prefixSimplex := by
  erw [Functor.map_comp, Category.assoc]
  exact congrArg (fun f ↦ SSet.stdSimplex.map e.prefixLift ≫ f)
    (CostructuredArrow.w (e.suffix.map (homOfLE (Fin.zero_le (Fin.last l)))))

/-- Mixed-to-mixed evaluation of the actual record. Given only the cut
equations for α, the prior transport hypotheses are now consequences of the
genuine suffix chain and not assumptions of this statement. -/
theorem MixedSimplex.eval_restrict (e : MixedSimplex K k l) {k' l' : ℕ}
    (α : ⦋(k'+1)+l'⦌ ⟶ ⦋(k+1)+l⦌)
    (a : ⦋k'⦌ ⟶ ⦋k⦌) (β : Fin (l'+1) →o Fin (l+1))
    (αleft : ∀ i, α.toOrderHom (Fin.castAdd (l'+1) i) = Fin.castAdd (l+1) (a.toOrderHom i))
    (αright : ∀ j, α.toOrderHom (Fin.natAdd (k'+1) j) = Fin.natAdd (k+1) (β j)) :
    SSet.stdSimplex.map α ≫ e.eval = (e.restrict a β).eval := by
  let q := step e.ordinals (Fin.le_last (β (Fin.last l')))
  have h : (e.restrict a β).evalOrdinal ≫ q = α ≫ e.evalOrdinal := by
    apply SimplexCategory.Hom.ext
    exact retractionOrderMap_restrict_nonempty_suffix (k := k+1) (l := l)
      (k' := k'+1) (l' := l') e.prefixLift.toOrderHom
      (step e.ordinals (Fin.zero_le (Fin.last l))).toOrderHom (suffixMaxima e.ordinals) rfl
      α.toOrderHom a.toOrderHom β αleft αright
      (step e.ordinals (Fin.zero_le (β 0))).toOrderHom
      (step (reindex e.ordinals β) (Fin.zero_le (Fin.last l'))).toOrderHom
      (suffixMaxima (reindex e.ordinals β)) rfl q.toOrderHom
      (prefix_transport_square e.ordinals β) (suffix_maxima_square e.ordinals β)
  rw [MixedSimplex.eval, ← Category.assoc, ← Functor.map_comp, ← h]
  erw [Functor.map_comp, Category.assoc]
  exact congrArg (fun f ↦ SSet.stdSimplex.map (e.restrict a β).evalOrdinal ≫ f)
    (CostructuredArrow.w (e.suffix.map (homOfLE (Fin.le_last (β (Fin.last l'))))))

/-- The actual evaluation when the ordinal map drops the whole suffix. -/
theorem MixedSimplex.eval_restrict_empty (e : MixedSimplex K k l) {n : ℕ}
    (α : ⦋n⦌ ⟶ ⦋(k+1)+l⦌) (h : (α.toOrderHom (Fin.last n)).val < k+1) :
    SSet.stdSimplex.map α ≫ e.eval =
      SSet.stdSimplex.map (mkHom
        (restrictToRetainedPrefix (k := k+1) (l := l+1) α.toOrderHom h)) ≫ e.prefixSimplex :=
  retractionSimplex_restrict_empty_suffix_to_prefix e.prefixLift.toOrderHom
    (step e.ordinals (Fin.zero_le (Fin.last l))) (suffixMaxima e.ordinals) rfl
    (e.suffix.obj (Fin.last l)).hom e.prefixSimplex e.prefix_through_last α h

theorem reindex_id {C : Type*} [Category* C] {l : ℕ} (c : ComposableArrows C l) :
    reindex c OrderHom.id = c := rfl

theorem reindex_comp {C : Type*} [Category* C] {l l' l'' : ℕ}
    (c : ComposableArrows C l) (β : Fin (l'+1) →o Fin (l+1))
    (γ : Fin (l''+1) →o Fin (l'+1)) :
    reindex (reindex c β) γ = reindex c (β.comp γ) := rfl

theorem step_self {l : ℕ} (c : ComposableArrows SimplexCategory l) (i : Fin (l+1)) :
    step c (show i ≤ i from le_rfl) = 𝟙 _ := by
  rw [step, show (homOfLE (show i ≤ i from le_rfl) : i ⟶ i) = 𝟙 i from Subsingleton.elim _ _]
  exact c.map_id _

theorem MixedSimplex.restrict_id (e : MixedSimplex K k l) :
    e.restrict (𝟙 ⦋k⦌) OrderHom.id = e := by
  cases e with
  | mk c a =>
    change MixedSimplex.mk c
      ((𝟙 ⦋k⦌) ≫ a ≫ step (c ⋙ CostructuredArrow.proj SSet.stdSimplex K)
        (show (0 : Fin (l+1)) ≤ 0 from le_rfl))
      = MixedSimplex.mk c a
    rw [step_self]
    apply congrArg (MixedSimplex.mk c)
    change (𝟙 ⦋k⦌) ≫ a ≫ 𝟙 (c.obj 0).left = a
    rw [Category.comp_id, Category.id_comp]

theorem MixedSimplex.restrict_comp (e : MixedSimplex K k l) {k' l' k'' l'' : ℕ}
    (a : ⦋k'⦌ ⟶ ⦋k⦌) (β : Fin (l'+1) →o Fin (l+1))
    (b : ⦋k''⦌ ⟶ ⦋k'⦌) (γ : Fin (l''+1) →o Fin (l'+1)) :
    (e.restrict a β).restrict b γ = e.restrict (b ≫ a) (β.comp γ) := by
  cases e with
  | mk s p =>
    let c := s ⋙ CostructuredArrow.proj SSet.stdSimplex K
    apply congrArg (MixedSimplex.mk (reindex s (β.comp γ)))
    change b ≫ (a ≫ p ≫ step c (Fin.zero_le (β 0))) ≫
      step (reindex c β) (Fin.zero_le (γ 0)) =
      (b ≫ a) ≫ p ≫ step c (Fin.zero_le (β (γ 0)))
    rw [step_reindex]
    exact congrArg (fun f : c.obj 0 ⟶ c.obj (β (γ 0)) ↦ b ≫ a ≫ p ≫ f)
      (step_comp c (Fin.zero_le (β 0)) (β.monotone (Fin.zero_le (γ 0))))

theorem MixedSimplex.prefix_restrict (e : MixedSimplex K k l) {k' l' : ℕ}
    (a : ⦋k'⦌ ⟶ ⦋k⦌) (β : Fin (l'+1) →o Fin (l+1)) :
    (e.restrict a β).prefixSimplex = SSet.stdSimplex.map a ≫ e.prefixSimplex := by
  change SSet.stdSimplex.map (a ≫ e.prefixLift ≫ (e.suffix.map (homOfLE (Fin.zero_le (β 0)))).left) ≫
      (e.suffix.obj (β 0)).hom = _
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, CostructuredArrow.w]
  rfl

/-- Exactly one of these three cases represents a nonempty ordinal cut. -/
inductive Shape where
  | leftOnly : ℕ → Shape
  | rightOnly : ℕ → Shape
  | mixed : ℕ → ℕ → Shape

abbrev Shape.frontCount : Shape → ℕ
  | .leftOnly k => k+1 | .rightOnly _ => 0 | .mixed k _ => k+1

abbrev Shape.backCount : Shape → ℕ
  | .leftOnly _ => 0 | .rightOnly l => l+1 | .mixed _ l => l+1

/-- Source 4.2.3.1 data for each of the three explicit cut shapes. -/
abbrev CutData (K : SSet.{u}) : Shape → Type u
  | .leftOnly k => (Δ[k] : SSet.{u}) ⟶ K
  | .rightOnly l => ComposableArrows (SimplexOver K) l
  | .mixed k l => MixedSimplex K k l

/-- A cut-preserving operator specified by both induced block maps. -/
@[ext] structure BlockOperator (new old : Shape) where
  front : Fin new.frontCount →o Fin old.frontCount
  back : Fin new.backCount →o Fin old.backCount

@[expose] def BlockOperator.id (s : Shape) : BlockOperator s s :=
  ⟨OrderHom.id, OrderHom.id⟩

@[expose] def BlockOperator.comp {a b c : Shape} (f : BlockOperator a b)
    (g : BlockOperator b c) : BlockOperator a c :=
  ⟨g.front.comp f.front, g.back.comp f.back⟩

/-- Apply the two block maps to the actual prefix/suffix record. Impossible
block maps would send an existing vertex into the empty block. -/
@[expose] def BlockOperator.act {new old : Shape}
    (f : BlockOperator new old) (x : CutData K old) : CutData K new :=
  match new, old with
  | .leftOnly _, .leftOnly _ => SSet.stdSimplex.map (SimplexCategory.Hom.mk f.front) ≫ x
  | .rightOnly _, .rightOnly _ => reindex x f.back
  | .leftOnly _, .mixed _ _ => SSet.stdSimplex.map (SimplexCategory.Hom.mk f.front) ≫ x.prefixSimplex
  | .rightOnly _, .mixed _ _ => reindex x.suffix f.back
  | .mixed _ _, .mixed _ _ => x.restrict (SimplexCategory.Hom.mk f.front) f.back
  | .leftOnly _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .mixed _ _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .rightOnly _, .leftOnly _ => Fin.elim0 (f.back 0)
  | .mixed _ _, .leftOnly _ => Fin.elim0 (f.back 0)

theorem BlockOperator.act_id {s : Shape} (x : CutData K s) :
    (BlockOperator.id s).act x = x := by
  cases s with
  | leftOnly n =>
    change SSet.stdSimplex.map (𝟙 ⦋n⦌) ≫ x = x
    have hm : SSet.stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 _ := SSet.stdSimplex.map_id _
    rw [hm, Category.id_comp]
  | rightOnly _ => exact reindex_id _
  | mixed _ _ => exact MixedSimplex.restrict_id x

theorem BlockOperator.act_comp {a b c : Shape} (f : BlockOperator a b)
    (g : BlockOperator b c) (x : CutData K c) :
    f.act (g.act x) = (f.comp g).act x := by
  cases a <;> cases b <;> cases c
  all_goals
    first
    | exact Fin.elim0 (f.front 0)
    | exact Fin.elim0 (f.back 0)
    | exact Fin.elim0 (g.front 0)
    | exact Fin.elim0 (g.back 0)
    | rfl
    | exact MixedSimplex.restrict_comp x _ _ _ _
    | simp only [BlockOperator.act, BlockOperator.comp]
      rw [MixedSimplex.prefix_restrict]
      erw [← Category.assoc, ← SSet.stdSimplex.map_comp]

/-- Underlying monotone map on the concatenated ordinal. -/
@[expose] def BlockOperator.toOrderHom {a b : Shape} (f : BlockOperator a b) :
    Fin (a.frontCount + a.backCount) →o Fin (b.frontCount + b.backCount) :=
  ordSplice ((Fin.castAddOrderEmb b.backCount).toOrderHom.comp f.front)
    ((Fin.natAddOrderEmb b.frontCount).toOrderHom.comp f.back) (by
      intro i j
      change (f.front i).val ≤ b.frontCount + (f.back j).val
      have h := (f.front i).isLt
      omega)

theorem BlockOperator.toOrderHom_front {a b : Shape} (f : BlockOperator a b)
    (i : Fin a.frontCount) :
    f.toOrderHom (Fin.castAdd a.backCount i) = Fin.castAdd b.backCount (f.front i) := by
  change Fin.addCases ((Fin.castAddOrderEmb b.backCount).toOrderHom.comp f.front)
    ((Fin.natAddOrderEmb b.frontCount).toOrderHom.comp f.back) (Fin.castAdd a.backCount i) =
    Fin.castAdd b.backCount (f.front i)
  rw [Fin.addCases_left]
  rfl

theorem BlockOperator.toOrderHom_back {a b : Shape} (f : BlockOperator a b)
    (i : Fin a.backCount) :
    f.toOrderHom (Fin.natAdd a.frontCount i) = Fin.natAdd b.frontCount (f.back i) := by
  change Fin.addCases ((Fin.castAddOrderEmb b.backCount).toOrderHom.comp f.front)
    ((Fin.natAddOrderEmb b.frontCount).toOrderHom.comp f.back) (Fin.natAdd a.frontCount i) =
    Fin.natAdd b.frontCount (f.back i)
  rw [Fin.addCases_right]
  rfl

theorem BlockOperator.toOrderHom_id (a : Shape) :
    (BlockOperator.id a).toOrderHom = OrderHom.id := by
  apply DFunLike.ext
  intro i
  induction i using Fin.addCases with
  | left i => rw [BlockOperator.toOrderHom_front]; rfl
  | right i => rw [BlockOperator.toOrderHom_back]; rfl

theorem BlockOperator.toOrderHom_comp {a b c : Shape}
    (f : BlockOperator a b) (g : BlockOperator b c) :
    (f.comp g).toOrderHom = g.toOrderHom.comp f.toOrderHom := by
  apply DFunLike.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    change (f.comp g).toOrderHom (Fin.castAdd a.backCount i) =
      g.toOrderHom (f.toOrderHom (Fin.castAdd a.backCount i))
    rw [BlockOperator.toOrderHom_front, BlockOperator.toOrderHom_front, BlockOperator.toOrderHom_front]
    rfl
  | right i =>
    change (f.comp g).toOrderHom (Fin.natAdd a.frontCount i) =
      g.toOrderHom (f.toOrderHom (Fin.natAdd a.frontCount i))
    rw [BlockOperator.toOrderHom_back, BlockOperator.toOrderHom_back, BlockOperator.toOrderHom_back]
    rfl

theorem BlockOperator.toOrderHom_injective {a b : Shape}
    {f g : BlockOperator a b} (h : f.toOrderHom = g.toOrderHom) : f = g := by
  apply BlockOperator.ext
  · apply DFunLike.ext
    intro i
    have heq := DFunLike.congr_fun h (Fin.castAdd a.backCount i)
    rw [BlockOperator.toOrderHom_front, BlockOperator.toOrderHom_front] at heq
    exact Fin.ext (congrArg (@Fin.val (b.frontCount + b.backCount)) heq)
  · apply DFunLike.ext
    intro i
    have heq := DFunLike.congr_fun h (Fin.natAdd a.frontCount i)
    rw [BlockOperator.toOrderHom_back, BlockOperator.toOrderHom_back] at heq
    apply Fin.ext
    have h' := congrArg Fin.val heq
    change b.frontCount + (f.back i).val = b.frontCount + (g.back i).val at h'
    omega

end
end HigherToposTheory.DiagramDecompositionRetraction.Assembly

namespace HigherToposTheory.DiagramDecompositionRetraction.Cut
open CategoryTheory SimplexCategory
noncomputable section

/-- A sentinel n makes this predicate inhabited, including for an empty ordinal.
Before n it means that the image of the vertex is in the old suffix. -/
private def enters {n k l : ℕ} (α : Fin n →o Fin (k+l)) (m : ℕ) : Prop :=
  n ≤ m ∨ ∃ i : Fin n, i.val = m ∧ k ≤ (α i).val

private theorem enters_exists {n k l : ℕ} (α : Fin n →o Fin (k+l)) : ∃ m, enters α m :=
  ⟨n, Or.inl le_rfl⟩

/-- The index of the first vertex whose image lies in the suffix, or n if none. -/
def prefixLength {n k l : ℕ} (α : Fin n →o Fin (k+l)) : ℕ := by
  classical
  exact Nat.find (enters_exists α)

theorem prefixLength_le {n k l : ℕ} (α : Fin n →o Fin (k+l)) : prefixLength α ≤ n := by
  classical
  exact Nat.find_min' (H := enters_exists α) (Or.inl le_rfl)

theorem lt_prefixLength_iff {n k l : ℕ} (α : Fin n →o Fin (k+l)) (i : Fin n) :
    i.val < prefixLength α ↔ (α i).val < k := by
  classical
  constructor
  · intro h
    by_contra hn
    exact (Nat.find_min (enters_exists α) h)
      (Or.inr ⟨i, rfl, Nat.le_of_not_gt hn⟩)
  · intro hi
    by_contra hn
    have hp : prefixLength α ≤ i.val := Nat.le_of_not_gt hn
    rcases Nat.find_spec (enters_exists α) with h | ⟨j, hj, hcross⟩
    · exact (Nat.not_le_of_gt i.isLt) (h.trans hp)
    · have hj' : j ≤ i := by
        change j.val ≤ i.val
        exact hj.le.trans hp
      exact (Nat.not_le_of_gt hi) (hcross.trans (α.monotone hj'))

/-- The number of vertices of the induced suffix. -/
@[expose] def suffixLength {n k l : ℕ} (α : Fin n →o Fin (k+l)) : ℕ :=
  n - prefixLength α

theorem lengths_add {n k l : ℕ} (α : Fin n →o Fin (k+l)) :
    prefixLength α + suffixLength α = n := Nat.add_sub_of_le (prefixLength_le α)

/-- The initial inclusion of the induced prefix into the source ordinal. -/
@[expose] def sourcePrefix {n k l : ℕ} (α : Fin n →o Fin (k+l)) :
    Fin (prefixLength α) →o Fin n :=
  ⟨fun i ↦ ⟨i.val, i.isLt.trans_le (prefixLength_le α)⟩, fun _ _ h ↦ h⟩

/-- The final inclusion of the induced suffix into the source ordinal. -/
@[expose] def sourceSuffix {n k l : ℕ} (α : Fin n →o Fin (k+l)) :
    Fin (suffixLength α) →o Fin n :=
  ⟨fun i ↦ ⟨prefixLength α + i.val, by
    have hi := i.isLt
    have hn := lengths_add α
    omega⟩, fun _ _ h ↦ Nat.add_le_add_left h _⟩

/-- The map to the old prefix, obtained without assuming a prefix factor. -/
@[expose] def inducedPrefix {n k l : ℕ} (α : Fin n →o Fin (k+l)) :
    Fin (prefixLength α) →o Fin k :=
  ⟨fun i ↦ ⟨(α (sourcePrefix α i)).val,
    (lt_prefixLength_iff α (sourcePrefix α i)).1 i.isLt⟩,
    fun _ _ h ↦ α.monotone ((sourcePrefix α).monotone h)⟩

private theorem suffix_bound {n k l : ℕ} (α : Fin n →o Fin (k+l)) (j : Fin (suffixLength α)) :
    k ≤ (α (sourceSuffix α j)).val := by
  by_contra hn
  have hi := (lt_prefixLength_iff α (sourceSuffix α j)).2 (Nat.lt_of_not_ge hn)
  change prefixLength α + j.val < prefixLength α at hi
  omega

/-- The map to the old suffix, with the original offset removed. -/
@[expose] def inducedSuffix {n k l : ℕ} (α : Fin n →o Fin (k+l)) :
    Fin (suffixLength α) →o Fin l :=
  ⟨fun j ↦ ⟨(α (sourceSuffix α j)).val - k, by
    have hh := (α (sourceSuffix α j)).isLt
    have hl := suffix_bound α j
    omega⟩, fun _ _ h ↦ Nat.sub_le_sub_right (α.monotone ((sourceSuffix α).monotone h)) k⟩

theorem prefix_factor {n k l : ℕ} (α : Fin n →o Fin (k+l)) (i : Fin (prefixLength α)) :
    α (sourcePrefix α i) = Fin.castAdd l (inducedPrefix α i) := Fin.ext rfl

theorem suffix_factor {n k l : ℕ} (α : Fin n →o Fin (k+l)) (j : Fin (suffixLength α)) :
    α (sourceSuffix α j) = Fin.natAdd k (inducedSuffix α j) := by
  apply Fin.ext
  change (α (sourceSuffix α j)).val = k + ((α (sourceSuffix α j)).val - k)
  exact (Nat.add_sub_of_le (suffix_bound α j)).symm

theorem prefixLength_eq_zero_iff {n k l : ℕ} (α : Fin (n+1) →o Fin (k+l)) :
    prefixLength α = 0 ↔ k ≤ (α 0).val := by
  have hc := lt_prefixLength_iff α (0 : Fin (n+1))
  change 0 < prefixLength α ↔ (α 0).val < k at hc
  omega

theorem suffixLength_eq_zero_iff {n k l : ℕ} (α : Fin (n+1) →o Fin (k+l)) :
    suffixLength α = 0 ↔ (α (Fin.last n)).val < k := by
  have hc := lt_prefixLength_iff α (Fin.last n)
  change n < prefixLength α ↔ (α (Fin.last n)).val < k at hc
  have h := lengths_add α
  omega

/-- Full cut decomposition, with the equations in the exact castAdd/natAdd
form consumed by the mixed-simplex restriction theorem. -/
structure Decomposition {n k l : ℕ} (α : Fin n →o Fin (k+l)) where
  a : ℕ
  b : ℕ
  size : a+b = n
  onPrefix : Fin a →o Fin k
  onSuffix : Fin b →o Fin l
  prefix_eq : ∀ i, α (Fin.cast size (Fin.castAdd b i)) = Fin.castAdd l (onPrefix i)
  suffix_eq : ∀ j, α (Fin.cast size (Fin.natAdd a j)) = Fin.natAdd k (onSuffix j)

/-- No restriction on the ordinal map, and neither output block is required
to be nonempty. -/
@[expose] def decomposition {n k l : ℕ} (α : Fin n →o Fin (k+l)) : Decomposition α where
  a := prefixLength α
  b := suffixLength α
  size := lengths_add α
  onPrefix := inducedPrefix α
  onSuffix := inducedSuffix α
  prefix_eq i := (congrArg α
    (show Fin.cast (lengths_add α) (Fin.castAdd (suffixLength α) i) = sourcePrefix α i from Fin.ext rfl)).trans
    (prefix_factor α i)
  suffix_eq j := (congrArg α
    (show Fin.cast (lengths_add α) (Fin.natAdd (prefixLength α) j) = sourceSuffix α j from Fin.ext rfl)).trans
    (suffix_factor α j)

/-- The canonical decomposition applies directly to a morphism in the actual
simplex category with a specified mixed source cut. -/
@[expose] def simplexMapDecomposition {n k l : ℕ} (α : ⦋n⦌ ⟶ ⦋(k+1)+l⦌) :
    Decomposition (k := k+1) (l := l+1) α.toOrderHom :=
  decomposition (k := k+1) (l := l+1) α.toOrderHom

/-- The induced cut is characterized by the pullback of the old initial segment. -/
theorem prefixLength_unique {n k l : ℕ} (α : Fin n →o Fin (k+l)) {a : ℕ}
    (ha : a ≤ n) (ht : ∀ i : Fin n, i.val < a ↔ (α i).val < k) : a = prefixLength α := by
  rcases lt_trichotomy a (prefixLength α) with hap | rfl | hpa
  · let i : Fin n := ⟨a, hap.trans_le (prefixLength_le α)⟩
    exact (Nat.lt_irrefl a ((ht i).2 ((lt_prefixLength_iff α i).1 hap))).elim
  · rfl
  · let i : Fin n := ⟨prefixLength α, hpa.trans_le ha⟩
    exact (Nat.lt_irrefl _ ((lt_prefixLength_iff α i).2 ((ht i).1 hpa))).elim

end
end HigherToposTheory.DiagramDecompositionRetraction.Cut

namespace HigherToposTheory.DiagramDecompositionRetraction.Assembly
open CategoryTheory SimplexCategory
open HigherToposTheory.DiagramDecompositionRetraction.Cut
noncomputable section

abbrev Shape.total (s : Shape) := s.frontCount + s.backCount

theorem Shape.total_pos (s : Shape) : 0 < s.total := by
  cases s <;> simp [Shape.total, Shape.frontCount, Shape.backCount]

theorem Shape.eq_of_counts {s t : Shape}
    (front : s.frontCount = t.frontCount) (back : s.backCount = t.backCount) : s = t := by
  cases s <;> cases t <;> simp_all [Shape.frontCount, Shape.backCount]

/-- Put the pair of cut lengths in the unique nonempty cut shape. -/
@[expose] def Shape.ofCounts : (a b : ℕ) → 0 < a+b → Shape
  | 0, 0, h => False.elim (Nat.lt_irrefl _ h)
  | a+1, 0, _ => .leftOnly a
  | 0, b+1, _ => .rightOnly b
  | a+1, b+1, _ => .mixed a b

theorem Shape.ofCounts_front (a b : ℕ) (h : 0 < a+b) :
    (ofCounts a b h).frontCount = a := by
  cases a <;> cases b
  · omega
  · rfl
  · rfl
  · rfl

theorem Shape.ofCounts_back (a b : ℕ) (h : 0 < a+b) :
    (ofCounts a b h).backCount = b := by
  cases a <;> cases b
  · omega
  · rfl
  · rfl
  · rfl

theorem BlockOperator.prefixReflection {a b : Shape} (f : BlockOperator a b)
    (i : Fin a.total) :
    i.val < a.frontCount ↔ (f.toOrderHom i).val < b.frontCount := by
  induction i using Fin.addCases with
  | left i =>
    rw [BlockOperator.toOrderHom_front]
    exact iff_of_true i.isLt (f.front i).isLt
  | right i =>
    rw [BlockOperator.toOrderHom_back]
    change a.frontCount + i.val < a.frontCount ↔ b.frontCount + (f.back i).val < b.frontCount
    omega

@[expose] def castOrdinal {a b : ℕ} (h : a = b) : Fin a →o Fin b :=
  ⟨Fin.cast h, fun _ _ hi => hi⟩

/-- A witnessed pullback cut, including its dependent source shape and the
actual operator with the prescribed underlying ordinal map. -/
structure PulledCut {n : ℕ} {old : Shape} (α : Fin n →o Fin old.total) where
  shape : Shape
  total : shape.total = n
  operator : BlockOperator shape old
  realizes : operator.toOrderHom = α.comp (castOrdinal total)

@[expose] def PulledCut.canonical {n : ℕ} {old : Shape} (α : Fin n →o Fin old.total)
    (hn : 0 < n) : PulledCut α := by
  let d := decomposition (k := old.frontCount) (l := old.backCount) α
  have hp : 0 < d.a+d.b := by rw [d.size]; exact hn
  let shape := Shape.ofCounts d.a d.b hp
  have ha : shape.frontCount = d.a := Shape.ofCounts_front _ _ _
  have hb : shape.backCount = d.b := Shape.ofCounts_back _ _ _
  have total : shape.total = n := by
    change shape.frontCount + shape.backCount = n
    rw [ha, hb, d.size]
  let o : BlockOperator shape old :=
    ⟨d.onPrefix.comp (castOrdinal ha),
      d.onSuffix.comp (castOrdinal hb)⟩
  refine ⟨shape, total, o, ?_⟩
  apply DFunLike.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [BlockOperator.toOrderHom_front]
    change Fin.castAdd old.backCount (d.onPrefix (Fin.cast ha i)) =
      α (Fin.cast total (Fin.castAdd shape.backCount i))
    exact (d.prefix_eq (Fin.cast ha i)).symm.trans (congrArg α (Fin.ext rfl))
  | right i =>
    rw [BlockOperator.toOrderHom_back]
    change Fin.natAdd old.frontCount (d.onSuffix (Fin.cast hb i)) =
      α (Fin.cast total (Fin.natAdd shape.frontCount i))
    exact (d.suffix_eq (Fin.cast hb i)).symm.trans (congrArg α (Fin.ext (by
      change d.a + i.val = shape.frontCount + i.val
      rw [ha])))

theorem PulledCut.front_eq {n : ℕ} {old : Shape} {α : Fin n →o Fin old.total}
    (p : PulledCut α) : p.shape.frontCount = prefixLength α := by
  apply prefixLength_unique α
  · have h : p.shape.frontCount ≤ p.shape.total := Nat.le_add_right _ _
    rw [p.total] at h
    exact h
  · intro i
    have h := p.operator.prefixReflection (Fin.cast p.total.symm i)
    rw [p.realizes] at h
    exact h

theorem PulledCut.unique {n : ℕ} {old : Shape} {α : Fin n →o Fin old.total}
    (p q : PulledCut α) : p = q := by
  have hf := p.front_eq.trans q.front_eq.symm
  have ht := p.total.trans q.total.symm
  have hb : p.shape.backCount = q.shape.backCount := by
    change p.shape.frontCount + p.shape.backCount =
      q.shape.frontCount + q.shape.backCount at ht
    omega
  have hs := Shape.eq_of_counts hf hb
  cases p with
  | mk shape total op r =>
    cases q with
    | mk shape' total' op' r' =>
      change shape = shape' at hs
      subst shape'
      have h : op = op' := BlockOperator.toOrderHom_injective (r.trans r'.symm)
      subst op'
      rfl

/-- Composition of the dependent output cuts: normalize the middle ordinal
using the size equality before pulling back along α. -/
@[expose] def PulledCut.comp {n m : ℕ} {old : Shape}
    {β : Fin m →o Fin old.total} (p : PulledCut β) (α : Fin n →o Fin m)
    (q : PulledCut ((castOrdinal p.total.symm).comp α)) :
    PulledCut (β.comp α) where
  shape := q.shape
  total := q.total
  operator := q.operator.comp p.operator
  realizes := by
    rw [BlockOperator.toOrderHom_comp, p.realizes, q.realizes]
    apply DFunLike.ext
    intro i
    rfl

/-- Actual canonical extraction is coherent with composing arbitrary operators,
not just a separately chosen block decomposition. The equality transports
the intermediate shape, its size certificate, and the two block maps. -/
theorem PulledCut.canonical_comp {n m : ℕ} {old : Shape}
    (β : Fin m →o Fin old.total) (hm : 0 < m) (α : Fin n →o Fin m) (hn : 0 < n) :
    canonical (β.comp α) hn =
      (canonical β hm).comp α
        (canonical ((castOrdinal (canonical β hm).total.symm).comp α) hn) :=
  unique _ _

@[expose] def PulledCut.identity (old : Shape) :
    PulledCut (OrderHom.id : Fin old.total →o Fin old.total) where
  shape := old
  total := rfl
  operator := BlockOperator.id old
  realizes := by rw [BlockOperator.toOrderHom_id]; rfl

theorem PulledCut.canonical_id (old : Shape) :
    canonical (OrderHom.id : Fin old.total →o Fin old.total) old.total_pos = identity old :=
  unique _ _

/-- A simplex of the actual cut construction: its shape, total length,
and the source data in that shape. -/
structure CutSimplex (K : SSet.{u}) (n : ℕ) where
  shape : Shape
  size : shape.total = n+1
  data : CutData K shape

@[expose] def CutSimplex.fromOperator {K : SSet.{u}} {n : ℕ} {old : Shape}
    (x : CutData K old) {α : Fin (n+1) →o Fin old.total} (p : PulledCut α) :
    CutSimplex K n :=
  ⟨p.shape, p.total, p.operator.act x⟩

/-- Restriction under an arbitrary operator, with no supplied
decomposition or shape equality. -/
@[expose] def CutSimplex.restrict {K : SSet.{u}} {m n : ℕ}
    (x : CutSimplex K n) (α : Fin (m+1) →o Fin (n+1)) : CutSimplex K m :=
  fromOperator x.data (PulledCut.canonical ((castOrdinal x.size.symm).comp α) (Nat.zero_lt_succ m))

theorem CutSimplex.restrict_id {K : SSet.{u}} {n : ℕ} (x : CutSimplex K n) :
    x.restrict OrderHom.id = x := by
  let p : PulledCut ((castOrdinal x.size.symm).comp (OrderHom.id : Fin (n+1) →o Fin (n+1))) :=
    ⟨x.shape, x.size, BlockOperator.id x.shape, by
      rw [BlockOperator.toOrderHom_id]
      apply DFunLike.ext
      intro i
      rfl⟩
  have hh : PulledCut.canonical ((castOrdinal x.size.symm).comp
      (OrderHom.id : Fin (n+1) →o Fin (n+1))) (Nat.zero_lt_succ n) = p := PulledCut.unique _ _
  change fromOperator x.data (PulledCut.canonical _ (Nat.zero_lt_succ n)) = x
  rw [hh]
  change CutSimplex.mk x.shape x.size ((BlockOperator.id x.shape).act x.data) = x
  rw [BlockOperator.act_id]

theorem CutSimplex.restrict_comp {K : SSet.{u}} {l m n : ℕ}
    (x : CutSimplex K n) (f : Fin (m+1) →o Fin (n+1)) (g : Fin (l+1) →o Fin (m+1)) :
    (x.restrict f).restrict g = x.restrict (f.comp g) := by
  let β := (castOrdinal x.size.symm).comp f
  let p := PulledCut.canonical β (Nat.zero_lt_succ m)
  let q := PulledCut.canonical ((castOrdinal p.total.symm).comp g) (Nat.zero_lt_succ l)
  have h := PulledCut.canonical_comp β (Nat.zero_lt_succ m) g (Nat.zero_lt_succ l)
  calc
    _ = fromOperator x.data (p.comp g q) := by
      change CutSimplex.mk q.shape q.total (q.operator.act (p.operator.act x.data)) =
        CutSimplex.mk q.shape q.total ((q.operator.comp p.operator).act x.data)
      rw [BlockOperator.act_comp]
    _ = _ := congrArg (fromOperator x.data) h.symm

/-- The simplicial set of Notation 4.2.3.1 for the canonical category-of-simplices
diagram currently presented as CostructuredArrow stdSimplex K. -/
@[expose] def KF (K : SSet.{u}) : SSet.{u} where
  obj n := CutSimplex K n.unop.len
  map {a b} f := TypeCat.ofHom (fun x : CutSimplex K a.unop.len ↦ x.restrict f.unop.toOrderHom)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact CutSimplex.restrict_id x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (CutSimplex.restrict_comp x f.unop.toOrderHom g.unop.toOrderHom).symm

/-- Degree of a nonempty cut. -/
abbrev Shape.dim : Shape → ℕ
  | .leftOnly k => k
  | .rightOnly l => l
  | .mixed k l => (k+1)+l

theorem Shape.total_dim (s : Shape) : s.total = s.dim+1 := by
  cases s <;> simp [Shape.total, Shape.dim, Shape.frontCount, Shape.backCount]
  omega

/-- The literal ordinal map underlying any compatible block operator. -/
@[expose] def BlockOperator.simplexHom {a b : Shape} (f : BlockOperator a b) :
    ⦋a.dim⦌ ⟶ ⦋b.dim⦌ :=
  Hom.mk ((castOrdinal b.total_dim).comp (f.toOrderHom.comp (castOrdinal a.total_dim.symm)))

theorem BlockOperator.simplexHom_left_left {m n : ℕ} (f : BlockOperator (.leftOnly m) (.leftOnly n)) :
    f.simplexHom = Hom.mk f.front := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  change f.toOrderHom (Fin.castAdd 0 i) = f.front i
  exact f.toOrderHom_front i

theorem BlockOperator.simplexHom_right_right {m n : ℕ}
    (f : BlockOperator (.rightOnly m) (.rightOnly n)) : f.simplexHom = Hom.mk f.back := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change (f.toOrderHom (Fin.cast (Shape.total_dim (.rightOnly m)).symm i)).val = (f.back i).val
  have h : Fin.cast (Shape.total_dim (.rightOnly m)).symm i = Fin.natAdd 0 i :=
    Fin.ext (by simp)
  rw [h, BlockOperator.toOrderHom_back]
  exact Nat.zero_add _

theorem BlockOperator.simplexHom_left_mixed {m k l : ℕ}
    (f : BlockOperator (.leftOnly m) (.mixed k l)) (i : Fin (m+1)) :
    f.simplexHom.toOrderHom i = Fin.castAdd (l+1) (f.front i) := by
  change f.toOrderHom (Fin.castAdd 0 i) = _
  exact f.toOrderHom_front i

theorem BlockOperator.simplexHom_right_mixed {m k l : ℕ}
    (f : BlockOperator (.rightOnly m) (.mixed k l)) (j : Fin (m+1)) :
    f.simplexHom.toOrderHom j = Fin.natAdd (k+1) (f.back j) := by
  change f.toOrderHom (Fin.cast (Shape.total_dim (.rightOnly m)).symm j) = _
  have h : Fin.cast (Shape.total_dim (.rightOnly m)).symm j = Fin.natAdd 0 j := Fin.ext (by
    change j.val = 0 + j.val
    simp)
  rw [h]
  exact f.toOrderHom_back j

/-- Evaluating a pure suffix at its final object using the transported maxima. -/
@[expose] def suffixEval {K : SSet.{u}} {l : ℕ} (c : ComposableArrows (SimplexOver K) l) :
    (Δ[l] : SSet.{u}) ⟶ K :=
  SSet.stdSimplex.map (Hom.mk (suffixMaxima (c ⋙ CostructuredArrow.proj SSet.stdSimplex K))) ≫
    (c.obj (Fin.last l)).hom

theorem suffixEval_reindex {K : SSet.{u}} {l l' : ℕ} (c : ComposableArrows (SimplexOver K) l)
    (β : Fin (l'+1) →o Fin (l+1)) :
    SSet.stdSimplex.map (Hom.mk β) ≫ suffixEval c = suffixEval (reindex c β) := by
  let c' := c ⋙ CostructuredArrow.proj SSet.stdSimplex K
  let q := step c' (Fin.le_last (β (Fin.last l')))
  have h : Hom.mk (suffixMaxima (reindex c' β)) ≫ q = Hom.mk β ≫ Hom.mk (suffixMaxima c') :=
    SimplexCategory.Hom.ext _ _ (suffix_maxima_square c' β)
  change SSet.stdSimplex.map (Hom.mk β) ≫
      SSet.stdSimplex.map (Hom.mk (suffixMaxima c')) ≫ (c.obj (Fin.last l)).hom = _
  rw [← Category.assoc, ← Functor.map_comp, ← h]
  erw [Functor.map_comp, Category.assoc]
  exact congrArg (fun f ↦ SSet.stdSimplex.map (Hom.mk (suffixMaxima (reindex c' β))) ≫ f)
    (CostructuredArrow.w (c.map (homOfLE (Fin.le_last (β (Fin.last l'))))))

theorem MixedSimplex.eval_prefix_block {K : SSet.{u}} {m k l : ℕ}
    (x : MixedSimplex K k l) (f : BlockOperator (.leftOnly m) (.mixed k l)) :
    SSet.stdSimplex.map f.simplexHom ≫ x.eval =
      SSet.stdSimplex.map (Hom.mk f.front) ≫ x.prefixSimplex := by
  let q := step x.ordinals (Fin.zero_le (Fin.last l))
  have h : f.simplexHom ≫ x.evalOrdinal = Hom.mk f.front ≫ (x.prefixLift ≫ q) := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    change x.evalOrdinal.toOrderHom (f.simplexHom.toOrderHom i) =
      q.toOrderHom (x.prefixLift.toOrderHom (f.front i))
    rw [f.simplexHom_left_mixed]
    change Fin.addCases (q.toOrderHom.comp x.prefixLift.toOrderHom) (suffixMaxima x.ordinals)
        (Fin.castAdd (l+1) (f.front i)) = q.toOrderHom (x.prefixLift.toOrderHom (f.front i))
    rw [Fin.addCases_left]
    rfl
  change SSet.stdSimplex.map f.simplexHom ≫ SSet.stdSimplex.map x.evalOrdinal ≫
    (x.suffix.obj (Fin.last l)).hom = _
  rw [← Category.assoc, ← Functor.map_comp, h]
  erw [Functor.map_comp, Category.assoc]
  exact congrArg (fun u' ↦ SSet.stdSimplex.map (Hom.mk f.front) ≫ u') x.prefix_through_last

theorem MixedSimplex.eval_suffix_block {K : SSet.{u}} {m k l : ℕ}
    (x : MixedSimplex K k l) (f : BlockOperator (.rightOnly m) (.mixed k l)) :
    SSet.stdSimplex.map f.simplexHom ≫ x.eval = suffixEval (reindex x.suffix f.back) := by
  have h : f.simplexHom ≫ x.evalOrdinal =
      Hom.mk f.back ≫ Hom.mk (suffixMaxima x.ordinals) := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    change x.evalOrdinal.toOrderHom (f.simplexHom.toOrderHom i) = suffixMaxima x.ordinals (f.back i)
    rw [f.simplexHom_right_mixed]
    exact retractionOrdinal_tail x.prefixLift.toOrderHom
      (step x.ordinals (Fin.zero_le (Fin.last l))) (suffixMaxima x.ordinals) rfl (f.back i)
  change SSet.stdSimplex.map f.simplexHom ≫ SSet.stdSimplex.map x.evalOrdinal ≫
    (x.suffix.obj (Fin.last l)).hom = _
  rw [← Category.assoc, ← Functor.map_comp, h]
  erw [Functor.map_comp, Category.assoc]
  exact suffixEval_reindex x.suffix f.back

/-- Source evaluation uses the original simplex on pure prefix, transported
terminal vertices on pure suffix, and the mixed chosen ordinal otherwise. -/
@[expose] def CutData.eval {K : SSet.{u}} {s : Shape} (x : CutData K s) :
    (Δ[s.dim] : SSet.{u}) ⟶ K :=
  match s with
  | .leftOnly _ => x
  | .rightOnly _ => suffixEval x
  | .mixed _ _ => MixedSimplex.eval x

/-- All five admissible branch equations for source evaluation; inconsistent
maps from a nonempty block into an empty block are vacuous. -/
theorem CutData.eval_act {K : SSet.{u}} {a b : Shape} (f : BlockOperator a b)
    (x : CutData K b) :
    SSet.stdSimplex.map f.simplexHom ≫ CutData.eval x = CutData.eval (f.act x) := by
  cases a <;> cases b
  all_goals
    first
    | exact Fin.elim0 (f.front 0)
    | exact Fin.elim0 (f.back 0)
    | exact MixedSimplex.eval_prefix_block x f
    | exact MixedSimplex.eval_suffix_block x f
    | exact MixedSimplex.eval_restrict x f.simplexHom (Hom.mk f.front) f.back
        (fun i ↦ f.toOrderHom_front i) (fun j ↦ f.toOrderHom_back j)
    | rw [f.simplexHom_left_left]
      rfl
    | rw [f.simplexHom_right_right]
      exact suffixEval_reindex x f.back

theorem CutSimplex.dim_eq {K : SSet.{u}} {n : ℕ} (x : CutSimplex K n) : x.shape.dim = n :=
  Nat.succ.inj (x.shape.total_dim.symm.trans x.size)

/-- Reidentify the canonical shape's ordinal with the given ordinal [n]. -/
@[expose] def CutSimplex.shapeArrow {K : SSet.{u}} {n : ℕ} (x : CutSimplex K n) :
    ⦋n⦌ ⟶ ⦋x.shape.dim⦌ :=
  Hom.mk (castOrdinal (congrArg Nat.succ x.dim_eq.symm))

/-- Evaluation from the actual standard simplex associated to x. -/
@[expose] def CutSimplex.evaluate {K : SSet.{u}} {n : ℕ} (x : CutSimplex K n) :
    (Δ[n] : SSet.{u}) ⟶ K :=
  SSet.stdSimplex.map x.shapeArrow ≫ CutData.eval x.data

theorem CutSimplex.evaluate_restrict {K : SSet.{u}} {m n : ℕ}
    (x : CutSimplex K n) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.stdSimplex.map α ≫ x.evaluate = (x.restrict α.toOrderHom).evaluate := by
  let p := PulledCut.canonical ((castOrdinal x.size.symm).comp α.toOrderHom) (Nat.zero_lt_succ m)
  have h : α ≫ x.shapeArrow =
      (x.restrict α.toOrderHom).shapeArrow ≫ p.operator.simplexHom := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    change Fin.cast (congrArg Nat.succ x.dim_eq.symm) (α.toOrderHom i) =
      Fin.cast x.shape.total_dim (p.operator.toOrderHom (Fin.cast p.total.symm i))
    have r := DFunLike.congr_fun p.realizes (Fin.cast p.total.symm i)
    exact (congrArg (Fin.cast x.shape.total_dim) r).symm
  change SSet.stdSimplex.map α ≫ SSet.stdSimplex.map x.shapeArrow ≫ CutData.eval x.data =
    SSet.stdSimplex.map (x.restrict α.toOrderHom).shapeArrow ≫ CutData.eval (p.operator.act x.data)
  rw [← Category.assoc, ← Functor.map_comp, h]
  erw [Functor.map_comp, Category.assoc, CutData.eval_act]
  rfl

/-- The source evaluation, as a named map of simplicial sets. -/
@[expose] def kfEvaluation (K : SSet.{u}) : KF K ⟶ K where
  app n := TypeCat.ofHom (fun x : CutSimplex K n.unop.len ↦ SSet.yonedaEquiv x.evaluate)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.yonedaEquiv (x.restrict f.unop.toOrderHom).evaluate =
      K.map f (SSet.yonedaEquiv x.evaluate)
    exact (congrArg SSet.yonedaEquiv (x.evaluate_restrict f.unop).symm).trans
      (SSet.yonedaEquiv_naturality f.unop x.evaluate).symm

/-- The pure-prefix simplex on an actual simplex of K. -/
@[expose] def CutSimplex.inPrefix {K : SSet.{u}} {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ K) :
    CutSimplex K n := ⟨.leftOnly n, rfl, x⟩

theorem CutSimplex.inPrefix_restrict {K : SSet.{u}} {m n : ℕ}
    (x : (Δ[n] : SSet.{u}) ⟶ K) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (inPrefix x).restrict α.toOrderHom = inPrefix (SSet.stdSimplex.map α ≫ x) := by
  let p : PulledCut ((castOrdinal (inPrefix x).size.symm).comp α.toOrderHom) :=
    ⟨.leftOnly m, rfl, ⟨α.toOrderHom, OrderHom.id⟩, by
      apply DFunLike.ext
      intro i
      change (show BlockOperator (.leftOnly m) (.leftOnly n) from
        ⟨α.toOrderHom, OrderHom.id⟩).toOrderHom (Fin.castAdd 0 i) = α.toOrderHom i
      exact BlockOperator.toOrderHom_front _ _⟩
  have hp : PulledCut.canonical ((castOrdinal (inPrefix x).size.symm).comp α.toOrderHom)
       (Nat.zero_lt_succ m) = p := PulledCut.unique _ _
  exact congrArg (CutSimplex.fromOperator (inPrefix x).data) hp

theorem CutSimplex.evaluate_inPrefix {K : SSet.{u}} {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ K) :
    (inPrefix x).evaluate = x := by
  change SSet.stdSimplex.map (𝟙 ⦋n⦌) ≫ x = x
  have hi : SSet.stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 _ := SSet.stdSimplex.map_id _
  rw [hi, Category.id_comp]

/-- Inclusion of the K endpoint of the cut construction. -/
@[expose] def kfIncludePrefix (K : SSet.{u}) : K ⟶ KF K where
  app n := TypeCat.ofHom (fun x : K.obj n ↦ CutSimplex.inPrefix (SSet.yonedaEquiv.symm x))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    change CutSimplex.inPrefix (SSet.yonedaEquiv.symm (K.map f x)) =
      (CutSimplex.inPrefix (SSet.yonedaEquiv.symm x)).restrict f.unop.toOrderHom
    rw [CutSimplex.inPrefix_restrict]
    exact congrArg CutSimplex.inPrefix (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm

/-- HTT 4.2.3.13 in the canonical costructured-arrow presentation:
the actual evaluation is a retraction of the pure-prefix endpoint K. -/
theorem kfIncludePrefix_evaluation (K : SSet.{u}) :
    kfIncludePrefix K ≫ kfEvaluation K = 𝟙 K := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv (CutSimplex.inPrefix (SSet.yonedaEquiv.symm x)).evaluate = x
  rw [CutSimplex.evaluate_inPrefix, Equiv.apply_symm_apply]

end
end HigherToposTheory.DiagramDecompositionRetraction.Assembly
namespace HigherToposTheory.DiagramDecompositionRetraction.Assembly
open CategoryTheory Opposite SimplexCategory SSet
noncomputable section
open HigherToposTheory

/-- The canonical simplex-over category and the Book category use exactly
the same simplices; fully faithful Yoneda supplies the unique ordinal map. -/
@[expose] def fromBookSimplices (K : SSet.{u}) : CategoryOfSimplices K ⥤ SimplexOver K where
  obj x := CostructuredArrow.mk x.simplex
  map f := CostructuredArrow.homMk (stdSimplex.fullyFaithful.preimage f.hom.left) (by
    rw [stdSimplex.fullyFaithful.map_preimage]
    exact CategoryOfSimplices.w f)
  map_id x := by
    apply CostructuredArrow.hom_ext
    change stdSimplex.fullyFaithful.preimage (𝟙 (Δ[x.dim] : SSet.{u})) = 𝟙 ⦋x.dim⦌
    exact stdSimplex.fullyFaithful.preimage_id
  map_comp f g := by
    apply CostructuredArrow.hom_ext
    change stdSimplex.fullyFaithful.preimage (f.hom.left ≫ g.hom.left) =
      stdSimplex.fullyFaithful.preimage f.hom.left ≫ stdSimplex.fullyFaithful.preimage g.hom.left
    exact stdSimplex.fullyFaithful.preimage_comp _ _

/-- The inverse uses the Book's actual hom constructor, not a new category. -/
@[expose] def toBookSimplices (K : SSet.{u}) : SimplexOver K ⥤ CategoryOfSimplices K where
  obj x := CategoryOfSimplices.mk x.hom
  map f := CategoryOfSimplices.homMk (stdSimplex.map f.left) (CostructuredArrow.w f)
  map_id x := by
    apply CategoryOfSimplices.hom_ext
    exact SSet.stdSimplex.map_id _
  map_comp f g := by
    apply CategoryOfSimplices.hom_ext
    exact stdSimplex.map_comp f.left g.left

/-- On the actual Book chain, the assembled suffix evaluation is the Book's
existing simplex of last vertices. -/
theorem suffixEval_fromBookSimplices {K : SSet.{u}} {n : ℕ}
    (c : ComposableArrows (CategoryOfSimplices K) n) :
    suffixEval (c ⋙ fromBookSimplices K) = CategoryOfSimplices.lastVertexSimplex c := by
  rfl

theorem fromBook_toBook (K : SSet.{u}) :
    fromBookSimplices K ⋙ toBookSimplices K = 𝟭 (CategoryOfSimplices K) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_
  intro x y f
  apply heq_of_eq
  apply CategoryOfSimplices.hom_ext
  exact stdSimplex.fullyFaithful.map_preimage _

theorem toBook_fromBook (K : SSet.{u}) :
    toBookSimplices K ⋙ fromBookSimplices K = 𝟭 (SimplexOver K) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_
  intro x y f
  apply heq_of_eq
  apply CostructuredArrow.hom_ext
  exact stdSimplex.fullyFaithful.preimage_map _

/-- The genuine N(Δ/K) endpoint, first in the costructured-arrow presentation. -/
@[expose] def CutSimplex.inSuffix {K : SSet.{u}} {n : ℕ}
    (c : ComposableArrows (SimplexOver K) n) : CutSimplex K n :=
  ⟨.rightOnly n, Nat.zero_add _, c⟩

theorem CutSimplex.inSuffix_restrict {K : SSet.{u}} {m n : ℕ}
    (c : ComposableArrows (SimplexOver K) n) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (inSuffix c).restrict α.toOrderHom = inSuffix (reindex c α.toOrderHom) := by
  let f : BlockOperator (.rightOnly m) (.rightOnly n) := ⟨OrderHom.id, α.toOrderHom⟩
  let p : PulledCut ((castOrdinal (inSuffix c).size.symm).comp α.toOrderHom) :=
    ⟨.rightOnly m, Nat.zero_add _, f, by
      apply DFunLike.ext
      intro i
      let j := Fin.cast (Nat.zero_add (m+1)) i
      have h : i = Fin.natAdd 0 j := Fin.ext (Nat.zero_add _).symm
      change f.toOrderHom i = Fin.cast (Nat.zero_add (n+1)).symm (α.toOrderHom j)
      exact (congrArg f.toOrderHom h).trans ((f.toOrderHom_back j).trans (Fin.ext (Nat.zero_add _)))⟩
  have hp : PulledCut.canonical ((castOrdinal (inSuffix c).size.symm).comp α.toOrderHom)
      (Nat.zero_lt_succ m) = p := PulledCut.unique _ _
  exact congrArg (CutSimplex.fromOperator (inSuffix c).data) hp

theorem CutSimplex.evaluate_inSuffix {K : SSet.{u}} {n : ℕ}
    (c : ComposableArrows (SimplexOver K) n) : (inSuffix c).evaluate = suffixEval c := by
  change SSet.stdSimplex.map (𝟙 ⦋n⦌) ≫ suffixEval c = suffixEval c
  have hi : SSet.stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 _ := SSet.stdSimplex.map_id _
  rw [hi, Category.id_comp]

/-- Inclusion of the suffix endpoint in the actual simplicial cut construction. -/
@[expose] def kfIncludeSuffix (K : SSet.{u}) : nerve (SimplexOver K) ⟶ KF K where
  app n := TypeCat.ofHom (fun c : ComposableArrows (SimplexOver K) n.unop.len ↦ CutSimplex.inSuffix c)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    change CutSimplex.inSuffix (reindex x f.unop.toOrderHom) =
      (CutSimplex.inSuffix x).restrict f.unop.toOrderHom
    exact (CutSimplex.inSuffix_restrict x f.unop).symm

/-- The suffix inclusion, on the Book's already existing simplex category. -/
@[expose] def kfIncludeBookSuffix (K : SSet.{u}) : nerve (CategoryOfSimplices K) ⟶ KF K where
  app n := TypeCat.ofHom (fun c : ComposableArrows (CategoryOfSimplices K) n.unop.len ↦
    CutSimplex.inSuffix (c ⋙ fromBookSimplices K))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    change CutSimplex.inSuffix (reindex (x ⋙ fromBookSimplices K) f.unop.toOrderHom) =
      (CutSimplex.inSuffix (x ⋙ fromBookSimplices K)).restrict f.unop.toOrderHom
    exact (CutSimplex.inSuffix_restrict _ f.unop).symm

/-- The suffix restriction agrees with the actual Book last-vertex map, not
merely on vertices and not up to a weak equivalence. -/
theorem kfIncludeBookSuffix_evaluation (K : SSet.{u}) :
    kfIncludeBookSuffix K ≫ kfEvaluation K = categoryOfSimplicesLastVertex K := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro c
  change SSet.yonedaEquiv (CutSimplex.inSuffix (c ⋙ fromBookSimplices K)).evaluate =
    SSet.yonedaEquiv (CategoryOfSimplices.lastVertexSimplex c)
  rw [CutSimplex.evaluate_inSuffix]
  exact congrArg SSet.yonedaEquiv (suffixEval_fromBookSimplices
    (show ComposableArrows (CategoryOfSimplices K) n.unop.len from c))

end
end HigherToposTheory.DiagramDecompositionRetraction.Assembly
