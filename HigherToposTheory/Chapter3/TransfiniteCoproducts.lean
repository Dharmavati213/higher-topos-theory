module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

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
form a well-order-continuous functor (Mathlib's
`Functor.IsEventuallyConstantFrom.isColimitOfIsIso`). The map from the least to the greatest
stage is the coproduct `colimMap τ`.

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
private noncomputable def isColimitOfEventuallyIsIso {I : Type*} [LinearOrder I] {D : I ⥤ C}
    (c : Cocone D) (i₀ : I) (h : ∀ i, i₀ ≤ i → IsIso (c.ι.app i)) : IsColimit c :=
  have : Nonempty I := ⟨i₀⟩
  have := h i₀ le_rfl
  have hD : D.IsEventuallyConstantFrom i₀ := fun i f ↦
    have := h i (leOfHom f)
    IsIso.of_isIso_fac_right (c.w f)
  hD.isColimitOfIsIso c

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
private def side (j : J) (β : α) : Fin 2 :=
  if s j < β then 1 else 0

private theorem side_eq_one_iff (j : J) (β : α) : side s j β = 1 ↔ s j < β := by
  unfold side
  split_ifs with h <;> simp [h]

private theorem side_eq_zero_iff (j : J) (β : α) : side s j β = 0 ↔ ¬ s j < β := by
  unfold side
  split_ifs with h <;> simp [h]

private theorem side_eq_side_iff (j : J) (β β' : α) :
    side s j β = side s j β' ↔ (s j < β ↔ s j < β') := by
  unfold side
  split_ifs with h h' h' <;> simp [h, h']

private theorem side_mono (j : J) : Monotone (side s j) := by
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
private noncomputable def diagram {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) : α ⥤ Discrete J ⥤ C :=
  (Discrete.functor fun j ↦
    (side_mono s j).functor ⋙ ComposableArrows.mk₁ (τ.app ⟨j⟩)).flip

private theorem isIso_diagram_map_app {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) {β β' : α} (h : β ≤ β')
    (j : Discrete J) (hj : side s j.as β = side s j.as β') :
    IsIso (((diagram s τ).map (homOfLE h)).app j) := by
  have := homOfLE_isIso_of_eq (side_mono s j.as h) hj
  exact (ComposableArrows.mk₁ (τ.app ⟨j.as⟩)).map_isIso (homOfLE (side_mono s j.as h))

/-- For `a = 0` and `b = 1`, the map `a ⟶ b` of `ComposableArrows.mk₁ f` is `f`. -/
private def arrowIsoMk₁ {X Y : C} (f : X ⟶ Y) {a b : Fin 2} (h : a ≤ b) (ha : a = 0) (hb : b = 1) :
    Arrow.mk ((ComposableArrows.mk₁ f).map (homOfLE h)) ≅ Arrow.mk f := by
  subst ha hb
  exact Iso.refl _

section Order

variable (s) in
private theorem side_bot [OrderBot α] (j : J) : side s j ⊥ = 0 :=
  (side_eq_zero_iff s j ⊥).2 not_lt_bot

private theorem side_top [OrderTop α] (hs : ∀ j, s j < ⊤) (j : J) : side s j ⊤ = 1 :=
  (side_eq_one_iff s j ⊤).2 (hs j)

variable (s) in
private theorem side_self (j : J) : side s j (s j) = 0 :=
  (side_eq_zero_iff s j _).2 (lt_irrefl _)

variable [SuccOrder α]

variable (s) in
private theorem side_succ {β : α} (hβ : ¬IsMax β) {j : J} (h : s j ≠ β) :
    side s j β = side s j (Order.succ β) := by
  rw [side_eq_side_iff, Order.lt_succ_iff_of_not_isMax hβ]
  exact ⟨le_of_lt, fun h' ↦ lt_of_le_of_ne h' h⟩

private theorem side_succ_self (hs : ∀ j, ¬IsMax (s j)) (j : J) : side s j (Order.succ (s j)) = 1 :=
  (side_eq_one_iff s j _).2 (Order.lt_succ_of_not_isMax (hs j))

variable (s) in
/-- Below a limit stage `m`, the position of each summand is eventually the one at `m`. -/
private theorem exists_side_eq [OrderBot α] {m : α} (hm : Order.IsSuccLimit m) (j : J) :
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
private theorem isWellOrderContinuous [OrderBot α] [SuccOrder α] :
    (diagram s τ ⋙ colim).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    have h : IsColimit ((Set.principalSegIio m).cocone (diagram s τ)) :=
      evaluationJointlyReflectsColimits _ fun j ↦ Classical.choice <| by
        obtain ⟨i₀, hi₀, h⟩ := exists_side_eq s hm j.as
        exact ⟨isColimitOfEventuallyIsIso _ ⟨i₀, hi₀⟩ fun i hi ↦
          isIso_diagram_map_app τ i.2.le j (h i.1 hi i.2)⟩
    exact ⟨isColimitOfPreserves colim h⟩

/-- At a summand's successor stage the coproduct changes by its actual attaching pushout. -/
private theorem exists_isPushout_map_succ [SuccOrder α]
    (hs : Function.Injective s) (hs' : ∀ j, ¬IsMax (s j)) (j : J) :
    ∃ (l : X₁.obj ⟨j⟩ ⟶ (diagram s τ ⋙ colim).obj (s j))
      (r : X₂.obj ⟨j⟩ ⟶ (diagram s τ ⋙ colim).obj (Order.succ (s j))),
      IsPushout (τ.app ⟨j⟩) l r ((diagram s τ ⋙ colim).map (homOfLE (Order.le_succ (s j)))) := by
  let h := Order.le_succ (s j)
  let e := arrowIsoMk₁ (τ.app ⟨j⟩) (side_mono s j h) (side_self s j) (side_succ_self hs' j)
  let el : ((diagram s τ).obj (s j)).obj ⟨j⟩ ≅ X₁.obj ⟨j⟩ := Arrow.leftFunc.mapIso e
  let er : ((diagram s τ).obj (Order.succ (s j))).obj ⟨j⟩ ≅ X₂.obj ⟨j⟩ :=
    Arrow.rightFunc.mapIso e
  refine ⟨el.inv ≫ colimit.ι ((diagram s τ).obj (s j)) ⟨j⟩,
    er.inv ≫ colimit.ι ((diagram s τ).obj (Order.succ (s j))) ⟨j⟩, ?_⟩
  rw [Functor.comp_map, colim_map]
  have sq := isPushout_colimMap ((diagram s τ).map (homOfLE h)) ⟨j⟩ fun k hk ↦
    isIso_diagram_map_app τ h k (side_succ s (hs' j) fun eq ↦ hk (Discrete.ext (hs eq)))
  exact sq.of_iso el er (Iso.refl _) (Iso.refl _) (Arrow.w e.hom).symm
    (by rw [Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
    (by rw [Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]) (by simp)

/-- Each step of the stages is in `W`: it is a pushout of a component of `τ`, or an
isomorphism. -/
private theorem map_succ_mem [SuccOrder α] (hs : Function.Injective s) (hs' : ∀ j, ¬IsMax (s j))
    (W : MorphismProperty C) [W.IsStableUnderCobaseChange] [W.ContainsIdentities]
    (hτ : ∀ j, W (τ.app j)) (β : α) (hβ : ¬IsMax β) :
    W ((diagram s τ ⋙ colim).map (homOfLE (Order.le_succ β))) := by
  by_cases h : ∃ j, s j = β
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨_, _, sq⟩ := exists_isPushout_map_succ τ hs hs' j
    exact W.of_isPushout sq.flip (hτ _)
  · push Not at h
    have : ∀ j, IsIso (((diagram s τ).map (homOfLE (Order.le_succ β))).app j) := fun j ↦
      isIso_diagram_map_app τ _ j (side_succ s hβ (h j.as))
    have : IsIso ((diagram s τ).map (homOfLE (Order.le_succ β))) :=
      NatIso.isIso_of_isIso_app _
    exact W.of_isIso (colim.map ((diagram s τ).map (homOfLE (Order.le_succ β))))

variable [OrderBot α] [OrderTop α] [SuccOrder α] [WellFoundedLT α]

/-- The map from the first to the last stage is a transfinite composition of maps in `W`. -/
private noncomputable def transfiniteCompositionOfShape (hs : Function.Injective s)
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
private noncomputable def arrowIso (hs : ∀ j, s j < ⊤) :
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

/-- Place a diagram with a first stage under the object at that stage. -/
private def underFromBot [OrderBot α] (F : α ⥤ C) : α ⥤ Under (F.obj ⊥) :=
  F.toUnder (F.obj ⊥) (fun i ↦ F.map (homOfLE bot_le : (⊥ : α) ⟶ i)) (by
    intro i k g
    exact (F.map_comp (homOfLE bot_le : (⊥ : α) ⟶ i) g).symm)

private theorem isWellOrderContinuous_underFromBot_pushout [OrderBot α] {F : α ⥤ C}
    [F.IsWellOrderContinuous] {X : C} (a : F.obj ⊥ ⟶ X) [HasPushoutsAlong a] :
    (underFromBot F ⋙ Under.pushout a).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    let : OrderBot (Set.Iio m) := {
      bot := ⟨⊥, hm.bot_lt⟩
      bot_le _ := bot_le }
    have : IsConnected (Set.Iio m) := isConnected_of_isInitial _ isInitialBot
    have hc : IsColimit ((Set.principalSegIio m).cocone (underFromBot F)) :=
      isColimitOfReflects (Under.forget _) (F.isColimitOfIsWellOrderContinuous m hm)
    exact ⟨isColimitOfPreserves (Under.pushout a) hc⟩

private theorem isPushout_changeRoot {A X : C} (a : A ⟶ X) [HasPushoutsAlong a]
    {P Q : Under A} (u : P ⟶ Q) :
    IsPushout u.right (pushout.inl P.hom a) (pushout.inl Q.hom a)
      ((Under.pushout a).map u).right := by
  let k : pushout P.hom a ⟶ pushout Q.hom a := ((Under.pushout a).map u).right
  have h : pushout.inr P.hom a ≫ k = pushout.inr Q.hom a := pushout.inr_desc _ _ _
  have h' : u.right ≫ pushout.inl Q.hom a = pushout.inl P.hom a ≫ k :=
    (pushout.inl_desc _ _ _).symm
  apply IsPushout.of_left _ h' (IsPushout.of_hasPushout P.hom a)
  rw [Under.w u, h]
  exact IsPushout.of_hasPushout _ _

section SingleCellRefinement

variable {J : Type w} [LinearOrder J] [WellFoundedLT J]

noncomputable local instance : OrderBot (WithTop J) := WellFoundedLT.toOrderBot _
noncomputable local instance : SuccOrder (WithTop J) := SuccOrder.ofLinearWellFoundedLT _

/-- A single-cell refinement of one coproduct attachment, towards HTT Remark A.1.2.8
(April 2017, [printed p. 792](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=810)).
Each generator has one successor step. The top stage represents the original arrow under
its source. The empty family has a single stage and no attaching steps. -/
structure SingleCellRefinement {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) {X Y : C}
    (f : X ⟶ Y) where
  diagram : WithTop J ⥤ Under X
  initial : Under.mk (𝟙 X) ≅ diagram.obj ⊥
  terminal : diagram.obj ⊤ ≅ Under.mk f
  continuous : diagram.IsWellOrderContinuous
  isPushout (j : J) :
    ∃ (l : X₁.obj ⟨j⟩ ⟶ (diagram.obj (j : WithTop J)).right)
      (r : X₂.obj ⟨j⟩ ⟶ (diagram.obj (Order.succ (j : WithTop J))).right),
      IsPushout (τ.app ⟨j⟩) l r
        (diagram.map (homOfLE (Order.le_succ (j : WithTop J)))).right

/-- On underlying objects the map of the whole chain, with its endpoint comparisons,
is the originally attached arrow. -/
theorem SingleCellRefinement.endMap {X₁ X₂ : Discrete J ⥤ C} {τ : X₁ ⟶ X₂}
    {X Y : C} {f : X ⟶ Y} (R : SingleCellRefinement τ f) :
    (R.initial.hom ≫ R.diagram.map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤)) ≫
      R.terminal.hom).right = f := by
  simpa only [Under.mk_hom, Category.id_comp] using
    Under.w (R.initial.hom ≫ R.diagram.map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤)) ≫
      R.terminal.hom)

/-- Refine an actual pushout of a coproduct of arrows under the original attachment root.
The stages replace the summands in the given well-order and are pushed out along the root
map. The terminal isomorphism identifies the root map with the supplied pushout leg. -/
@[no_expose]
noncomputable def singleCellRefinementOfPushout [HasPushouts C] [HasColimitsOfShape (Discrete J) C]
    {X₁ X₂ : Discrete J ⥤ C} (τ : X₁ ⟶ X₂) {X Y : C}
    {a : colimit X₁ ⟶ X} {b : colimit X₂ ⟶ Y} {f : X ⟶ Y}
    (sq : IsPushout (colim.map τ) a b f) : SingleCellRefinement τ f := by
  let s : J → WithTop J := WithTop.some
  have hs : Function.Injective s := WithTop.coe_injective
  have ht (j : J) : s j < ⊤ := WithTop.coe_lt_top j
  let F := diagram s τ ⋙ colim
  let start := F.obj ⊥
  let roots : WithTop J ⥤ Under start := underFromBot F
  let e := arrowIso τ ht
  let el : start ≅ colimit X₁ := Arrow.leftFunc.mapIso e
  let er : F.obj ⊤ ≅ colimit X₂ := Arrow.rightFunc.mapIso e
  let a' : start ⟶ X := el.hom ≫ a
  let stages := roots ⋙ Under.pushout a'
  refine ⟨stages, ?_, ?_, ?_, ?_⟩
  · change Under.mk (𝟙 X) ≅ (Under.pushout a').obj (roots.obj ⊥)
    have hroot : (roots.obj ⊥).hom = 𝟙 start := F.map_id _
    have hI : IsIso (roots.obj ⊥).hom := hroot.symm ▸ IsIso.id start
    let r := pushout.inr (roots.obj ⊥).hom a'
    have hr : IsIso r :=
      (IsPushout.of_hasPushout (roots.obj ⊥).hom a').isIso_inr_of_isIso (inst := hI)
    exact Under.isoMk (@asIso _ _ _ _ r hr) (Category.id_comp _)
  · have sq' : IsPushout (roots.obj ⊤).hom a' (er.hom ≫ b) f :=
      sq.of_iso el.symm er.symm (Iso.refl _) (Iso.refl _)
        (Arrow.w e.inv).symm (by simp only [a', Iso.refl_hom, Category.comp_id,
          Iso.symm_hom, Iso.inv_hom_id_assoc])
        (by
          rw [Iso.refl_hom, Category.comp_id]
          exact (er.inv_hom_id_assoc b).symm)
        (by simp)
    exact Under.isoMk sq'.isoPushout.symm sq'.inr_isoPushout_inv
  · have : F.IsWellOrderContinuous := isWellOrderContinuous s τ
    exact isWellOrderContinuous_underFromBot_pushout a'
  · intro j
    let m : (j : WithTop J) ⟶ Order.succ (j : WithTop J) := homOfLE (Order.le_succ _)
    obtain ⟨l, r, h⟩ := exists_isPushout_map_succ τ hs
      (fun j ↦ not_isMax_of_lt (ht j)) j
    exact ⟨l ≫ pushout.inl _ a', r ≫ pushout.inl _ a',
      h.paste_vert (isPushout_changeRoot a' (roots.map m))⟩

end SingleCellRefinement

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
