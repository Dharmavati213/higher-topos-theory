module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Coproducts of morphisms as transfinite compositions of pushouts

Let `W` be a class of morphisms in a category `C` that is stable under pushouts and under
transfinite compositions indexed by well-ordered types in `Type w`. If `C` has coproducts indexed
by `J : Type w`, then `W` is stable under coproducts indexed by `J`
(`isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteComposition`). This is the reason why
HTT Definition A.1.2.2 (April 9, 2017, printed p. 789,
[PDF p. 807](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=807)) needs no separate closure
condition for coproducts.

## Proof

Let `τ : X₁ ⟶ X₂` be a natural transformation of functors `Discrete J ⥤ C` whose components are
in `W`. Choose a well-order on `J` and let `α` be `J` with a new least and a new greatest element.
The stage `β : α` is the coproduct of the family that is `X₂ j` for `j < β` and `X₁ j` otherwise.
At the successor of `j` only the summand `j` changes, so that step is a pushout of `τ.app j`
(`isPushout_colimMap`). At a limit stage every summand is eventually constant, so the stages
form a well-order-continuous functor (`isColimitOfEventuallyIsIso`). The map from the least to
the greatest stage is the coproduct `colimMap τ`.

The order-theoretic part is stated for any well-ordered `α` with greatest element and any
injective map `J → α` avoiding the greatest element.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- A cocone over a diagram indexed by a linear order is a colimit if its components are
isomorphisms from some index on. -/
noncomputable def isColimitOfEventuallyIsIso {I : Type*} [LinearOrder I] {D : I ⥤ C}
    (c : Cocone D) (i₀ : I) (h : ∀ i, i₀ ≤ i → IsIso (c.ι.app i)) : IsColimit c :=
  have := h i₀ le_rfl
  { desc s := inv (c.ι.app i₀) ≫ s.ι.app i₀
    fac s i := by
      rcases le_total i i₀ with hi | hi
      · rw [← c.w (homOfLE hi), Category.assoc, IsIso.hom_inv_id_assoc, s.w]
      · have := h i hi
        have e : inv (c.ι.app i₀) ≫ D.map (homOfLE hi) = inv (c.ι.app i) := by
          rw [IsIso.inv_comp_eq, ← c.w (homOfLE hi), Category.assoc, IsIso.hom_inv_id,
            Category.comp_id]
        rw [← s.w (homOfLE hi), reassoc_of% e, IsIso.hom_inv_id_assoc]
    uniq s m hm := by
      rw [← hm i₀, IsIso.inv_hom_id_assoc] }

/-- Let `τ : A ⟶ B` be a natural transformation of functors `Discrete J ⥤ C` whose components
other than the one at `j₀` are isomorphisms. Then the coproduct of `τ` is the pushout of
`τ.app j₀` along the coprojection of `j₀`. -/
theorem isPushout_colimMap {J : Type*} {A B : Discrete J ⥤ C} [HasColimit A] [HasColimit B]
    (τ : A ⟶ B) (j₀ : Discrete J) (hτ : ∀ j, j ≠ j₀ → IsIso (τ.app j)) :
    IsPushout (τ.app j₀) (colimit.ι A j₀) (colimit.ι B j₀) (colimMap τ) := by
  classical
  let d : ∀ s : PushoutCocone (τ.app j₀) (colimit.ι A j₀), ∀ j, B.obj j ⟶ s.pt := fun s j ↦
    if h : j = j₀ then eqToHom (congrArg B.obj h) ≫ s.inl
    else haveI := hτ j h; inv (τ.app j) ≫ colimit.ι A j ≫ s.inr
  have hd₀ (s : PushoutCocone (τ.app j₀) (colimit.ι A j₀)) : d s j₀ = s.inl := by
    simp [d]
  have hd (s : PushoutCocone (τ.app j₀) (colimit.ι A j₀)) (j : Discrete J) (h : j ≠ j₀) :
      haveI := hτ j h; d s j = inv (τ.app j) ≫ colimit.ι A j ≫ s.inr := by
    simp [d, h]
  let desc (s : PushoutCocone (τ.app j₀) (colimit.ι A j₀)) : colimit B ⟶ s.pt :=
    colimit.desc B ⟨s.pt, Discrete.natTrans fun j ↦ d s j⟩
  have hι (s : PushoutCocone (τ.app j₀) (colimit.ι A j₀)) (j : Discrete J) :
      colimit.ι B j ≫ desc s = d s j :=
    colimit.ι_desc _ _
  refine IsPushout.of_isColimit' ⟨(ι_colimMap τ j₀).symm⟩
    (PushoutCocone.IsColimit.mk _ desc (fun s ↦ (hι s j₀).trans (hd₀ s)) (fun s ↦ ?_) ?_)
  · refine colimit.hom_ext fun j ↦ ?_
    rw [ι_colimMap_assoc, hι]
    by_cases h : j = j₀
    · subst h
      rw [hd₀]
      exact s.condition
    · have := hτ j h
      rw [hd s j h, IsIso.hom_inv_id_assoc]
  · intro s m hl hr
    refine colimit.hom_ext fun j ↦ ?_
    rw [hι]
    by_cases h : j = j₀
    · subst h
      rw [hd₀]
      exact hl
    · have := hτ j h
      rw [hd s j h, ← hr, ι_colimMap_assoc, IsIso.inv_hom_id_assoc]

namespace TransfiniteCoproduct

variable {J : Type*} {α : Type*} [LinearOrder α] (s : J → α)

/-- The position of the summand `j` at the stage `β`: `1` once it has been replaced, that is
for `s j < β`, and `0` before. -/
noncomputable def side (j : J) (β : α) : Fin 2 :=
  by classical exact if s j < β then 1 else 0

theorem side_eq_one_iff (j : J) (β : α) : side s j β = 1 ↔ s j < β := by
  classical
  unfold side
  split_ifs with h <;> simp [h]

theorem side_eq_zero_iff (j : J) (β : α) : side s j β = 0 ↔ ¬ s j < β := by
  classical
  unfold side
  split_ifs with h <;> simp [h]

theorem side_eq_side_iff (j : J) (β β' : α) : side s j β = side s j β' ↔ (s j < β ↔ s j < β') := by
  classical
  unfold side
  split_ifs with h h' h' <;> simp [h, h']

theorem side_mono (j : J) : Monotone (side s j) := by
  classical
  intro β β' hβ
  unfold side
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (h.trans_le hβ) h'
  · exact Fin.zero_le _
  · exact le_rfl

variable {s}

variable (s) in
/-- The stages as a functor to diagrams indexed by `Discrete J`: at `β` the summand `j` is
`X₂ j` if `s j < β` and `X₁ j` otherwise. -/
noncomputable def diagram {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) : α ⥤ Discrete J ⥤ C :=
  (Discrete.functor fun j ↦
    (side_mono s j).functor ⋙ ComposableArrows.mk₁ (τ.app ⟨j⟩)).flip

theorem isIso_diagram_map_app {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) {β β' : α} (h : β ≤ β')
    (j : Discrete J) (hj : side s j.as β = side s j.as β') :
    IsIso (((diagram s τ).map (homOfLE h)).app j) := by
  have := homOfLE_isIso_of_eq (side_mono s j.as h) hj
  exact (ComposableArrows.mk₁ (τ.app ⟨j.as⟩)).map_isIso (homOfLE (side_mono s j.as h))

/-- The component of a step of the diagram at a summand that changes is `τ.app j`, so it is in
any class `W` that contains `τ.app j` and respects isomorphisms. -/
theorem diagram_map_app_mem {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) (W : MorphismProperty C)
    [W.RespectsIso] {β β' : α} (h : β ≤ β') (j : Discrete J) (h₀ : side s j.as β = 0)
    (h₁ : side s j.as β' = 1) (hτ : W (τ.app j)) :
    W (((diagram s τ).map (homOfLE h)).app j) := by
  change W ((ComposableArrows.mk₁ (τ.app ⟨j.as⟩)).map (homOfLE (side_mono s j.as h)))
  generalize side_mono s j.as h = hle
  revert hle
  rw [h₀, h₁]
  intro _
  exact hτ

/-- For `a = 0` and `b = 1`, the map `a ⟶ b` of `ComposableArrows.mk₁ f` is `f`. -/
def arrowIsoMk₁ {X Y : C} (f : X ⟶ Y) {a b : Fin 2} (h : a ≤ b) (ha : a = 0) (hb : b = 1) :
    Arrow.mk ((ComposableArrows.mk₁ f).map (homOfLE h)) ≅ Arrow.mk f := by
  subst ha hb
  exact Iso.refl _

section Order

variable (s) in
theorem side_bot [OrderBot α] (j : J) : side s j ⊥ = 0 :=
  (side_eq_zero_iff s j ⊥).2 not_lt_bot

theorem side_top [OrderTop α] (hs : ∀ j, s j < ⊤) (j : J) : side s j ⊤ = 1 :=
  (side_eq_one_iff s j ⊤).2 (hs j)

variable (s) in
theorem side_self (j : J) : side s j (s j) = 0 :=
  (side_eq_zero_iff s j _).2 (lt_irrefl _)

variable [SuccOrder α]

variable (s) in
theorem side_succ {β : α} (hβ : ¬IsMax β) {j : J} (h : s j ≠ β) :
    side s j β = side s j (Order.succ β) := by
  rw [side_eq_side_iff, Order.lt_succ_iff_of_not_isMax hβ]
  exact ⟨le_of_lt, fun h' ↦ lt_of_le_of_ne h' h⟩

theorem side_succ_self (hs : ∀ j, ¬IsMax (s j)) (j : J) : side s j (Order.succ (s j)) = 1 :=
  (side_eq_one_iff s j _).2 (Order.lt_succ_of_not_isMax (hs j))

variable (s) in
/-- Below a limit stage `m`, the position of each summand is eventually the one at `m`. -/
theorem exists_side_eq [OrderBot α] {m : α} (hm : Order.IsSuccLimit m) (j : J) :
    ∃ i₀ < m, ∀ i, i₀ ≤ i → i < m → side s j i = side s j m := by
  by_cases h : s j < m
  · refine ⟨Order.succ (s j), hm.succ_lt h, fun i hi _ ↦ ?_⟩
    rw [side_eq_side_iff]
    exact ⟨fun _ ↦ h, fun _ ↦ (Order.lt_succ_of_not_isMax (not_isMax_of_lt h)).trans_le hi⟩
  · refine ⟨⊥, hm.bot_lt, fun i _ hi ↦ ?_⟩
    rw [side_eq_side_iff]
    exact ⟨fun h' ↦ absurd (h'.trans hi) h, fun h' ↦ absurd h' h⟩

end Order

section Composition

variable [HasColimitsOfShape (Discrete J) C] {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂)

variable (s) in
/-- The stages are well-order-continuous: at a limit stage each summand is eventually constant,
and coproducts commute with colimits. -/
theorem isWellOrderContinuous [OrderBot α] [SuccOrder α] :
    (diagram s τ ⋙ colim).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    have h : IsColimit ((Set.principalSegIio m).cocone (diagram s τ)) :=
      evaluationJointlyReflectsColimits _ fun j ↦ Classical.choice <| by
        obtain ⟨i₀, hi₀, h⟩ := exists_side_eq s hm j.as
        exact ⟨isColimitOfEventuallyIsIso _ ⟨i₀, hi₀⟩ fun i hi ↦
          isIso_diagram_map_app τ i.2.le j (h i.1 hi i.2)⟩
    exact ⟨isColimitOfPreserves colim h⟩

/-- Each step of the stages is in `W`: it is a pushout of a component of `τ`, or an
isomorphism. -/
theorem map_succ_mem [SuccOrder α] (hs : Function.Injective s) (hs' : ∀ j, ¬IsMax (s j))
    (W : MorphismProperty C) [W.IsStableUnderCobaseChange] [W.ContainsIdentities]
    (hτ : ∀ j, W (τ.app j)) (β : α) (hβ : ¬IsMax β) :
    W ((diagram s τ ⋙ colim).map (homOfLE (Order.le_succ β))) := by
  by_cases h : ∃ j, s j = β
  · obtain ⟨j₀, rfl⟩ := h
    rw [Functor.comp_map, colim_map]
    refine W.of_isPushout (isPushout_colimMap _ ⟨j₀⟩ fun j hj ↦ ?_).flip
      (diagram_map_app_mem τ W _ ⟨j₀⟩ (side_self s j₀) (side_succ_self hs' j₀) (hτ _))
    refine isIso_diagram_map_app τ _ j (side_succ s hβ fun h ↦ hj ?_)
    exact Discrete.ext (hs h)
  · push Not at h
    have : ∀ j, IsIso (((diagram s τ).map (homOfLE (Order.le_succ β))).app j) := fun j ↦
      isIso_diagram_map_app τ _ j (side_succ s hβ (h j.as))
    have : IsIso ((diagram s τ).map (homOfLE (Order.le_succ β))) :=
      NatIso.isIso_of_isIso_app _
    exact W.of_isIso (colim.map ((diagram s τ).map (homOfLE (Order.le_succ β))))

variable [OrderBot α] [OrderTop α] [SuccOrder α] [WellFoundedLT α]

/-- The map from the first to the last stage is a transfinite composition of maps in `W`. -/
noncomputable def transfiniteCompositionOfShape (hs : Function.Injective s)
    (hs' : ∀ j, ¬IsMax (s j)) (W : MorphismProperty C) [W.IsStableUnderCobaseChange]
    [W.ContainsIdentities] (hτ : ∀ j, W (τ.app j)) :
    W.TransfiniteCompositionOfShape α
      ((diagram s τ ⋙ colim).map (homOfLE bot_le : (⊥ : α) ⟶ ⊤)) where
  F := diagram s τ ⋙ colim
  isoBot := Iso.refl _
  isWellOrderContinuous := isWellOrderContinuous s τ
  incl := (coconeOfDiagramTerminal isTerminalTop _).ι
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  fac := by
    dsimp [coconeOfDiagramTerminal]
    rw [Category.id_comp]
    rfl
  map_mem β hβ := map_succ_mem τ hs hs' W hτ β hβ

/-- The map from the first to the last stage is the coproduct of `τ`, up to isomorphism. -/
noncomputable def arrowIso (hs : ∀ j, s j < ⊤) :
    Arrow.mk ((diagram s τ ⋙ colim).map (homOfLE bot_le : (⊥ : α) ⟶ ⊤)) ≅
      Arrow.mk (colim.map τ) :=
  let e (j : Discrete J) :=
    arrowIsoMk₁ (τ.app j) (side_mono s j.as bot_le) (side_bot s j.as) (side_top hs j.as)
  colim.mapArrow.mapIso
    (Arrow.isoMk (f := Arrow.mk ((diagram s τ).map (homOfLE bot_le : (⊥ : α) ⟶ ⊤)))
      (g := Arrow.mk τ)
      (Discrete.natIso fun j ↦ Arrow.leftFunc.mapIso (e j))
      (Discrete.natIso fun j ↦ Arrow.rightFunc.mapIso (e j))
      (by
        ext j
        exact (e j).hom.w))

end Composition


end TransfiniteCoproduct

open TransfiniteCoproduct in
/-- In a category with coproducts indexed by `J : Type w`, a class of morphisms stable under
pushouts and under transfinite compositions indexed by well-ordered types in `Type w` is stable
under coproducts indexed by `J`. -/
theorem isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteComposition
    (W : MorphismProperty C) [W.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} W] (J : Type w) [HasCoproductsOfShape J C] :
    W.IsStableUnderCoproductsOfShape J := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT J
  let := SuccOrder.ofLinearWellFoundedLT (WithTop (WithBot J))
  let s : J → WithTop (WithBot J) := fun j ↦ ((j : WithBot J) : WithTop (WithBot J))
  have hs : Function.Injective s := fun _ _ h ↦ by simpa [s] using h
  have hs' (j : J) : s j < ⊤ := WithTop.coe_lt_top _
  refine IsStableUnderCoproductsOfShape.mk _ _ fun X₁ X₂ _ _ f hf ↦ ?_
  let τ : Discrete.functor X₁ ⟶ Discrete.functor X₂ := Discrete.natTrans fun j ↦ f j.as
  change W (colimMap τ)
  rw [← colim_map]
  exact (W.arrow_mk_iso_iff (arrowIso τ hs')).1
    (W.transfiniteCompositionsOfShape_le _ _
      ((transfiniteCompositionOfShape τ hs (fun j ↦ not_isMax_of_lt (hs' j)) W
        (fun j ↦ hf j.as)).mem _))

/-- In a category with coproducts indexed by types in `Type w`, a class of morphisms stable under
pushouts and under transfinite compositions indexed by well-ordered types in `Type w` is stable
under coproducts indexed by types in `Type w`. -/
theorem isStableUnderCoproducts_of_isStableUnderTransfiniteComposition
    (W : MorphismProperty C) [W.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} W] [HasCoproducts.{w} C] :
    IsStableUnderCoproducts.{w} W where
  isStableUnderCoproductsOfShape J :=
    isStableUnderCoproductsOfShape_of_isStableUnderTransfiniteComposition W J

end HigherToposTheory
