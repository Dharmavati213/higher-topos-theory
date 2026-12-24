module

import all HigherToposTheory.Chapter5.ProductExtensionBeta
import all HigherToposTheory.Chapter5.EnrichedProductReflection
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter2.HomotopicMorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.Data.Fintype.Pi

/-! A moving counterexample to assertion (i) in the printed proof of HTT
Lemma 5.5.9.7. -/

noncomputable section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

namespace HigherToposTheory.EnrichedProductReflection.BetaCounterexample

set_option backward.isDefEq.respectTransparency false

/-- Constant mapping simplicial sets for the opposite of the ordinary skeleton
of finite sets. -/
local instance : EnrichedCategory SSet.{0} ℕ where
  Hom x y := (Functor.const _).obj (Fin y → Fin x)
  id _ := { app _ := ↾fun _ ↦ id, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p ↦ p.1 ∘ p.2, naturality _ _ _ := rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

private abbrev C : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} ℕ

private def indices (X : Family C) :
    Fin (Fintype.card (∀ i, Fin (X.obj i))) ≃ (∀ i, Fin (X.obj i)) :=
  (Fintype.equivFin _).symm

private def P : Products C where
  obj X := Fintype.card (∀ i, Fin (X.obj i))
  ι X i := { app _ := ↾fun _ j ↦ indices X j i, naturality _ _ _ := rfl }
  bijective X d n := by
    constructor
    · intro f g h
      funext j
      apply (indices X).injective
      exact funext fun i ↦ congrFun (congrFun h i) j
    · intro f
      refine ⟨fun j ↦ (indices X).symm (fun i ↦ f i j), ?_⟩
      funext i j
      exact congrFun ((indices X).apply_symm_apply (fun i ↦ f i j)) i

private def vertices (A : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → A
  map f := ↾fun v i ↦ v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

private def action (x y : C) :
    (x ⟶[SSet.{0}] y) ⊗ vertices (Option (Fin y)) ⟶ vertices (Option (Fin x)) where
  app _ := ↾fun p i ↦ (p.2 i).map p.1
  naturality _ _ _ := rfl

/-- In degree zero this is the coproduct of the covariant representables at a
one-element set and at the empty set. In higher degrees it is the nerve of
the codiscrete category on that set of generators. -/
private def F : SimplicialPresheafDiagram C :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ vertices (Option (Fin x))) action
    (fun x ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro v
      funext i
      change (v i).map id = v i
      cases v i <;> rfl)
    (fun x y z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      funext i
      change (v i).map (f ∘ g) = ((v i).map g).map f
      cases v i <;> rfl)⟩

private theorem act_apply {x y : C} {n : SimplexCategoryᵒᵖ} (f : H x y n)
    (v : (F.presheaf.value y).obj n) (i : Fin (n.unop.len + 1)) :
    Diagram.act F f v i = (v i).map f := by
  have h : F.presheaf.action x y = action x y := by
    unfold F
    rw [SimplicialPresheaf.ofAction_action]
  change (F.presheaf.action x y).app n ⟨f, v⟩ i = _
  rw [h]
  rfl

private def terminalColor : Option (Fin P.terminalObj) ≃ ULift.{0} Bool where
  toFun v := ⟨v.isSome⟩
  invFun b := if b.down then some ((indices (Products.terminalFamily (C := C))).symm (fun i ↦ i.elim0)) else none
  left_inv v := by
    cases v with
    | none => rfl
    | some x =>
      change some ((indices (Products.terminalFamily (C := C))).symm (fun i ↦ i.elim0)) = some x
      apply congrArg some
      apply (indices (Products.terminalFamily (C := C))).injective
      funext i
      exact i.elim0
  right_inv b := by
    cases b with | up b => cases b <;> rfl

private def terminalIso : Diagram.terminalValue P F ≅ SSet.coherentIso.{0} := by
  refine NatIso.ofComponents (fun n ↦
    ((Equiv.piCongrRight fun _ : Fin (n.unop.len + 1) ↦ terminalColor).trans
      (Codiscrete.equivFun (X := ULift.{0} Bool) (n := n.unop.len)).symm).toIso) ?_
  intro m n a
  apply ConcreteCategory.hom_ext
  intro v
  apply (Codiscrete.equivFun (X := ULift.{0} Bool) (n := n.unop.len)).injective
  rfl

open HomotopicalAlgebra CategoryTheory.Limits in
private theorem terminal_kan : (Diagram.terminalValue P F).KanComplex := by
  let : SSet.coherentIso.{0}.KanComplex := coherentIso_kanComplex
  let : Fibration terminalIso.hom := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((fibrations SSet.{0}).of_isIso _)
  exact isFibrant_of_fibration terminalIso.hom

private theorem terminal_contractible : IsWeaklyContractible (Diagram.terminalValue P F) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (MorphismProperty.of_isIso _ terminalIso.hom)).2 coherentIso_isWeaklyContractible

private abbrev degree := op ⦋1⦌
private abbrev target : C := (2 : ℕ)
private abbrev single : Family.NonemptyFamily C := ⟨Family.single (1 : ℕ), by decide⟩

private def value : (F.presheaf.value (1 : ℕ)).obj degree :=
  fun i ↦ if i = 0 then some 0 else none

private abbrev h (j : Fin 2) : H target (P.obj single.val) degree :=
  fun _ ↦ j

private def point (j : Fin 2) : ((Diagram.L P F).presheaf.value target).obj degree :=
  Diagram.restrictedMk P F single (h j) (fun _ ↦ value)

/-- Evaluation at the inputs selected by the present coordinates at vertex zero.
If a coordinate is absent at that vertex, the evaluation relation is empty. -/
private def realizes (X : Family.NonemptyFamily C) (g : H target (P.obj X.val) degree)
    (v : ∀ i, (F.presheaf.value (X.val.obj i)).obj degree) (j : Fin 2) : Prop :=
  ∃ w : ∀ i, Fin (X.val.obj i),
    (∀ i, v i 0 = some (w i)) ∧ g ((indices X.val).symm w) = j

private theorem mapArrow_apply {X Y : Family C} (a : Family.Arrow X Y degree)
    (w : ∀ i, Fin (Y.obj i)) :
    P.mapArrow a ((indices Y).symm w) =
      (indices X).symm (fun i ↦ a.hom i (w (a.index i))) := by
  apply (indices X).injective
  funext i
  have hi := congrFun (P.leg_mapArrow a i) ((indices Y).symm w)
  change indices X (P.mapArrow a ((indices Y).symm w)) i =
    a.hom i (indices Y ((indices Y).symm w) (a.index i)) at hi
  rw [Equiv.apply_symm_apply] at hi
  exact hi.trans (congrFun ((indices X).apply_symm_apply (fun i ↦ a.hom i (w (a.index i)))) i).symm

private theorem realizes_balance {X Y : Family.NonemptyFamily C}
    (g : H target (P.obj X.val) degree) (a : Family.SurjArrow X Y degree)
    (v : ∀ i, (F.presheaf.value (Y.val.obj i)).obj degree) (j : Fin 2) :
    realizes X g (Diagram.act (Diagram.EPlus F) a.val v) j ↔
      realizes Y (comp g (P.mapArrow a.val)) v j := by
  simp only [realizes, Diagram.EPlus_act_tuple, act_apply]
  constructor
  · rintro ⟨w, hw, hj⟩
    have present (k : Fin Y.val.size) : ∃ x, v k 0 = some x := by
      obtain ⟨i, rfl⟩ := a.property k
      specialize hw i
      cases hv : v (a.val.index i) 0 with
      | none => simp [hv] at hw
      | some x => exact ⟨x, rfl⟩
    choose w' hw' using present
    refine ⟨w', hw', ?_⟩
    have eq : (fun i ↦ a.val.hom i (w' (a.val.index i))) = w := by
      funext i
      specialize hw i
      rw [hw'] at hw
      exact Option.some.inj hw
    change g (P.mapArrow a.val ((indices Y.val).symm w')) = j
    rwa [mapArrow_apply, eq]
  · rintro ⟨w, hw, hj⟩
    refine ⟨fun i ↦ a.val.hom i (w (a.val.index i)), fun i ↦ by rw [hw]; rfl, ?_⟩
    change g (P.mapArrow a.val ((indices Y.val).symm w)) = j at hj
    rwa [mapArrow_apply] at hj

open SimplicialPresheafDiagram in
private def invariant (j : Fin 2) : ((Diagram.L P F).presheaf.value target).obj degree → Prop :=
  Quot.lift (fun z ↦ realizes z.1 z.2.1 z.2.2 j) (by
    intro a b r
    cases r with
    | step g f v =>
      change realizes _ g (Diagram.act (Diagram.E F) f v) j =
        realizes _ (comp g (P.mapArrow f.val)) v j
      rw [show Diagram.act (Diagram.E F) f v = Diagram.act (Diagram.EPlus F) f.val v from
        restrict_act (Family.inclusion C) (Diagram.EPlus F) f v]
      exact propext (realizes_balance g f v j))

private theorem point_ne : point 0 ≠ point 1 := by
  intro eq
  have h0 : invariant 0 (point 0) := ⟨fun _ ↦ 0, fun _ ↦ rfl, rfl⟩
  rw [eq] at h0
  obtain ⟨_, _, contradiction⟩ := h0
  exact (by decide : (1 : Fin 2) ≠ 0) contradiction

private abbrev pair : Family C := ⟨2, fun i ↦ if i = 0 then (1 : ℕ) else (0 : ℕ)⟩

private def includeFirst : Family.Arrow single.val pair degree :=
  ⟨fun _ ↦ 0, fun _ ↦ id⟩

private def pairValue (i : Fin 2) : (F.presheaf.value (pair.obj i)).obj degree :=
  if hi : i = 0 then hi ▸ value else fun _ ↦ none

private theorem moving_support :
    ∃ t ∈ ((Diagram.support P F target).app degree (point 0)).val, t 0 ≠ t 1 := by
  unfold point
  rw [Diagram.support_app]
  let t := Diagram.act F (P.fromTerminal (1 : ℕ) degree) value
  refine ⟨t, (Diagram.mem_tupleSupport P F single _ t).2 ⟨0, rfl⟩, ?_⟩
  intro e
  change Diagram.act F (P.fromTerminal (1 : ℕ) degree) value 0 =
    Diagram.act F (P.fromTerminal (1 : ℕ) degree) value 1 at e
  rw [act_apply, act_apply] at e
  change some (P.fromTerminal (1 : ℕ) degree 0) = none at e
  cases e

private theorem equal_beta :
    (SimplicialPresheafDiagram.component (Diagram.beta P F) target).app degree (point 0) =
      (SimplicialPresheafDiagram.component (Diagram.beta P F) target).app degree (point 1) := by
  have step (j : Fin 2) : Diagram.plusMk P F single.val (h j) (fun _ ↦ value) =
      Diagram.plusMk P F pair (comp (h j) (P.mapArrow includeFirst)) pairValue := by
    rw [← Diagram.plusMk_balance P F _ includeFirst]
    congr 1
    funext i k
    rw [act_apply]
    change value k = (pairValue 0 k).map id
    have eq : pairValue 0 = value := by simp [pairValue]
    rw [eq, Option.map_id]
    rfl
  unfold point
  rw [Diagram.beta_app, Diagram.beta_app, step 0, step 1]
  congr 1
  funext w
  have bad : Fin 0 := by
    simpa [pair] using indices pair w (1 : Fin 2)
  exact bad.elim0

/-- A strict collision for the actual mixed map in simplicial degree one, with
a contractible Kan terminal value and a support whose vertices differ. -/
example :
    (Diagram.terminalValue P F).KanComplex ∧ IsWeaklyContractible (Diagram.terminalValue P F) ∧
      (∃ t ∈ ((Diagram.support P F target).app degree (point 0)).val, t 0 ≠ t 1) ∧
      point 0 ≠ point 1 ∧
      (Diagram.supportBeta P F target).app degree (point 0) =
        (Diagram.supportBeta P F target).app degree (point 1) := by
  exact ⟨terminal_kan, terminal_contractible, moving_support, point_ne, Prod.ext rfl equal_beta⟩

/-- The mixed map of the printed proof is not a monomorphism. -/
example : ¬ Mono (Diagram.supportBeta P F target) := fun hmono ↦
  point_ne ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono degree)
    (Prod.ext rfl equal_beta))

open CategoryTheory.Limits in
/-- The two representatives also collide inside the original strict pullback
over the common target edge, at the identity simplex of Δ[1]. -/
private theorem actual_pullback_collision :
    let σ := SSet.yonedaEquiv.symm
      ((SimplicialPresheafDiagram.component (Diagram.beta P F) target).app degree (point 0))
    ¬ Mono (Diagram.fiberSupportMap P F σ) := by
  let β := SimplicialPresheafDiagram.component (Diagram.beta P F) target
  let σ := SSet.yonedaEquiv.symm (β.app degree (point 0))
  let a (j : Fin 2) := SSet.yonedaEquiv.symm (point j)
  have eq (j : Fin 2) : a j ≫ β = 𝟙 _ ≫ σ := by
    apply SSet.yonedaEquiv.injective
    simp only [a, σ, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    fin_cases j
    · rfl
    · exact equal_beta.symm
  let q (j : Fin 2) := pullback.lift (a j) (𝟙 _) (eq j)
  have hq : q 0 ≠ q 1 := by
    intro e
    apply point_ne
    simpa only [q, pullback.lift_fst, a, Equiv.apply_symm_apply] using
      congrArg SSet.yonedaEquiv (congrArg (fun u ↦ u ≫ pullback.fst β σ) e)
  have qfst (j : Fin 2) : q j ≫ pullback.fst β σ = a j := pullback.lift_fst _ _ _
  have qsnd (j : Fin 2) : q j ≫ pullback.snd β σ = 𝟙 _ := pullback.lift_snd _ _ _
  change ¬ Mono (Diagram.fiberSupportMap P F σ)
  intro hm
  apply hq
  apply (cancel_mono (Diagram.fiberSupportMap P F σ)).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, Diagram.fiberSupportMap, CartesianMonoidalCategory.lift_fst]
    change q 0 ≫ pullback.fst β σ ≫ Diagram.support P F target =
      q 1 ≫ pullback.fst β σ ≫ Diagram.support P F target
    rw [← Category.assoc, ← Category.assoc, qfst, qfst]
    apply SSet.yonedaEquiv.injective
    simp only [a, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · simp only [Category.assoc, Diagram.fiberSupportMap, CartesianMonoidalCategory.lift_snd]
    change q 0 ≫ pullback.snd β σ = q 1 ≫ pullback.snd β σ
    rw [qsnd, qsnd]


open CategoryTheory.Limits in
/-- The strict pullback of the common moving edge is weakly contractible
and has two distinct lifts with the same support report. -/
example :
    let β := SimplicialPresheafDiagram.component (Diagram.beta P F) target
    let σ := SSet.yonedaEquiv.symm (β.app degree (point 0))
    IsWeaklyContractible (pullback β σ) ∧ ¬ Mono (Diagram.fiberSupportMap P F σ) := by
  have : (Diagram.terminalValue P F).KanComplex := terminal_kan
  exact ⟨Diagram.isWeaklyContractible_beta_pullback P F _ terminal_contractible,
    actual_pullback_collision⟩

/-- The support already present cannot equalize the moving simplices.
The common enlargement uses additional labels. -/
example :
    let s := ((Diagram.support P F target).app degree (point 0)).val
    Diagram.append P F s (point 0) ≠ Diagram.append P F s (point 1) ∧
      ∃ t, Diagram.append P F t (point 0) = Diagram.append P F t (point 1) := by
  dsimp only
  have hs : ((Diagram.support P F target).app degree (point 0)).val ⊆
      ((Diagram.support P F target).app degree (point 1)).val := Finset.Subset.refl _
  rw [Diagram.append_of_subset_support P F _ (point 0) (Finset.Subset.refl _),
    Diagram.append_of_subset_support P F _ (point 1) hs]
  exact ⟨point_ne, (Diagram.beta_eq_iff_common_enlargement P F (fun _ ↦ none) _ _).1 equal_beta⟩

section Ordinary

open CategoryTheory.Limits HomotopicalAlgebra

local instance : SmallCategory ℕ where
  Hom x y := Fin x → Fin y
  id _ := id
  comp f g := g ∘ f

local instance : HasFiniteProducts ℕ where
  out k := ⟨fun G ↦ by
    let X : Family C := ⟨k, fun i ↦ G.obj ⟨i⟩⟩
    let T : ℕ := Fintype.card (∀ i, Fin (X.obj i))
    let c := Fan.mk T (fun i ↦ fun t ↦ indices X t i)
    have hc : IsLimit c := Fan.IsLimit.mk _
      (fun s ↦ fun t ↦ (indices X).symm fun i ↦ s.proj i t)
      (fun s i ↦ by
        funext t
        exact congrFun ((indices X).apply_symm_apply (fun j ↦ s.proj j t)) i)
      (fun s m hm ↦ by
        funext t
        apply (indices X).injective
        exact funext fun i ↦ (congrFun (hm i) t).trans
          (congrFun ((indices X).apply_symm_apply (fun j ↦ s.proj j t)) i).symm)
    let Y : Fin k → ℕ := X.obj
    have : HasLimit (Discrete.functor Y) := ⟨⟨c, hc⟩⟩
    let e : Discrete.functor Y ≅ G := Discrete.natIso (fun i ↦ Iso.refl (G.obj i))
    exact hasLimit_of_iso e⟩

private def ordinaryF : ℕ ⥤ SSet.{0} where
  obj x := vertices (Option (Fin x))
  map f := {
    app _ := ↾fun v i ↦ (v i).map f
    naturality _ _ _ := rfl }
  map_id x := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    funext i
    exact congrFun Option.map_id (v i)
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    funext i
    change (v i).map (g ∘ f) = ((v i).map f).map g
    cases v i <;> rfl

/-- The theorem also applies directly to the covariant functor on the small
ordinary skeleton, using its chosen ordinary finite products. -/
example :
    simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component
        (Diagram.beta (Ordinary.products ℕ) (Ordinary.diagram ℕ ordinaryF)) (2 : ℕ)) := by
  have h₁ : IsTerminal (show ℕ from P.terminalObj) :=
    IsTerminal.ofUniqueHom
      (fun (_ : ℕ) (_ : Fin _) ↦ (indices Products.terminalFamily).symm (fun i ↦ i.elim0))
      (fun _ f ↦ by
        funext v
        apply (indices Products.terminalFamily).injective
        funext i
        exact i.elim0)
  let e := ordinaryF.mapIso ((Ordinary.terminalObjIsTerminal ℕ).uniqueUpToIso h₁)
  have : (ordinaryF.obj (show ℕ from P.terminalObj)).KanComplex := terminal_kan
  have : Fibration e.hom := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((fibrations SSet.{0}).of_isIso _)
  have : (ordinaryF.obj (Ordinary.products ℕ).terminalObj).KanComplex :=
    isFibrant_of_fibration e.hom
  exact Ordinary.beta_weakEquivalence ℕ ordinaryF
    ((isWeaklyContractible_iff_of_iso e).2 terminal_contractible) 2

end Ordinary

end HigherToposTheory.EnrichedProductReflection.BetaCounterexample
