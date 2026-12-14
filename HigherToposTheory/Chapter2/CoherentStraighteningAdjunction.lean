module

public import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
public import HigherToposTheory.Chapter1.CoherentRealizationJoin
import all HigherToposTheory.Chapter1.CoherentRealizationJoin
import LeanFormalizations.Quasicategories.EnrichedEquivalence
import Mathlib.Logic.Equiv.Option

/-!
# The actual forward-Hom diagram of straightening

For the relative enriched cone the straightening value is the original
forward Hom from each old object to the appended apex. The action is
composition along the original inclusion of the old base.
[IAS HTT §2.2.1, pp. 73–74](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=91).
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd toUnit)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (v : D)

private theorem evaluation_curry_app {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    {d : SimplexCategoryᵒᵖ} (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (MonoidalClosed.curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

/-- The enriched presheaf of Homs from the images of `i` to the specified object. -/
@[expose] def enrichedHomPresheaf : SimplicialPresheaf B where
  obj x := i.obj x.unop ⟶[SSet.{u}] v
  map x y := MonoidalClosed.curry ((β_ _ _).hom ≫
    i.map y.unop x.unop ▷ (i.obj x.unop ⟶[SSet.{u}] v) ≫
      eComp SSet.{u} (i.obj y.unop) (i.obj x.unop) v)
  map_id x := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, ⟨⟩⟩
    have hid := ConcreteCategory.congr_hom (NatTrans.congr_app (i.map_id x.unop) d) PUnit.unit
    change (i.map x.unop x.unop).app d ((eId SSet.{u} x.unop).app d PUnit.unit) =
      (eId SSet.{u} (i.obj x.unop)).app d PUnit.unit at hid
    change (eComp SSet.{u} (i.obj x.unop) (i.obj x.unop) v).app d
      ⟨(i.map x.unop x.unop).app d ((eId SSet.{u} x.unop).app d PUnit.unit), f⟩ = f
    rw [hid]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (e_id_comp SSet.{u} (i.obj x.unop) v) d) f
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, f, g⟩
    let A := i.obj x.unop ⟶[SSet.{u}] v
    let E := i.obj y.unop ⟶[SSet.{u}] v
    let L := i.obj z.unop ⟶[SSet.{u}] v
    let fAction : A ⊗ (x ⟶[SSet.{u}] y) ⟶ E :=
      (β_ _ _).hom ≫ i.map y.unop x.unop ▷ A ≫ eComp SSet.{u} (i.obj y.unop) (i.obj x.unop) v
    let gAction : E ⊗ (y ⟶[SSet.{u}] z) ⟶ L :=
      (β_ _ _).hom ≫ i.map z.unop y.unop ▷ E ≫ eComp SSet.{u} (i.obj z.unop) (i.obj y.unop) v
    simp only [MonoidalClosed.compTranspose]
    change _ = ((ihom.ev E).app L).app d
      ⟨((ihom.ev A).app E).app d ⟨h, (MonoidalClosed.curry fAction).app d f⟩,
        (MonoidalClosed.curry gAction).app d g⟩
    rw [evaluation_curry_app, evaluation_curry_app]
    have hcomp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (i.map_comp z.unop y.unop x.unop) d) ⟨g, f⟩
    let f' := (i.map y.unop x.unop).app d f
    let g' := (i.map z.unop y.unop).app d g
    change (i.map z.unop x.unop).app d ((eComp SSet.{u} z.unop y.unop x.unop).app d ⟨g, f⟩) =
      (eComp SSet.{u} (i.obj z.unop) (i.obj y.unop) (i.obj x.unop)).app d ⟨g', f'⟩ at hcomp
    change (eComp SSet.{u} (i.obj z.unop) (i.obj x.unop) v).app d
      ⟨(i.map z.unop x.unop).app d ((eComp SSet.{u} z.unop y.unop x.unop).app d ⟨g, f⟩), h⟩ =
      (eComp SSet.{u} (i.obj z.unop) (i.obj y.unop) v).app d
        ⟨g', (eComp SSet.{u} (i.obj y.unop) (i.obj x.unop) v).app d ⟨f', h⟩⟩
    rw [hcomp]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (e_assoc SSet.{u} (i.obj z.unop) (i.obj y.unop) (i.obj x.unop) v) d)
      ⟨g', f', h⟩

/-- The actual action is enriched composition after mapping the old Hom along `i`. -/
theorem enrichedHomPresheaf_action (x y : B) :
    (enrichedHomPresheaf i v).action x y =
      i.map x y ▷ (i.obj y ⟶[SSet.{u}] v) ≫ eComp SSet.{u} (i.obj x) (i.obj y) v := by
  unfold SimplicialPresheaf.action
  change (β_ _ _).hom ≫ MonoidalClosed.uncurry
    (MonoidalClosed.curry ((β_ _ _).hom ≫ i.map x y ▷ (i.obj y ⟶[SSet.{u}] v) ≫
      eComp SSet.{u} (i.obj x) (i.obj y) v)) = _
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
  simp

open SimplicialPresheaf.Correspondence (apex asSCat inclusion old reverseHomIsInitial)

/-- The correspondence of the Hom presheaf evaluates into the original
simplicial category by `i` on the old base and the identity on forward Homs. -/
@[expose] def enrichedHomPresheafEvaluation : asSCat (enrichedHomPresheaf i v) ⟶ D where
  obj x := match x with
    | .some x => i.obj x
    | .none => v
  map x y := match x, y with
    | .some x, .some y => i.map x y
    | .some x, .none => 𝟙 (i.obj x ⟶[SSet.{u}] v)
    | .none, .some x => (reverseHomIsInitial (enrichedHomPresheaf i v) x).to _
    | .none, .none => eId SSet.{u} v
  map_id := by
    intro x
    cases x
    · exact Category.id_comp _
    · exact i.map_id _
  map_comp := by
    intro x y z
    cases x <;> cases y <;> cases z
    case some.some.some x y z => exact i.map_comp x y z
    case some.some.none x y =>
      change (enrichedHomPresheaf i v).action x y ≫ 𝟙 _ =
        (i.map x y ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (i.obj x) (i.obj y) v
      rw [Category.comp_id, tensorHom_id, enrichedHomPresheaf_action]
    case some.none.none x =>
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, ⟨⟩⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} (i.obj x) v) d) f).symm
    case none.none.none =>
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨⟩, ⟨⟩⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} v v) d)
        ((eId SSet.{u} v).app d PUnit.unit)).symm
    all_goals
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
    all_goals first
      | exact f.property.elim
      | exact g.property.elim

/-- Evaluation on the original old-base inclusion is the supplied functor. -/
theorem enrichedHomPresheafEvaluation_inclusion :
    inclusion (enrichedHomPresheaf i v) ≫ enrichedHomPresheafEvaluation i v = i := by
  apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
  intro x y
  change (𝟙 _ ≫ i.map x y) ≫ 𝟙 _ = i.map x y
  rw [Category.id_comp, Category.comp_id]

/-- Evaluation sends the appended apex to the specified original object. -/
theorem enrichedHomPresheafEvaluation_apex :
    (enrichedHomPresheafEvaluation i v).obj (apex (enrichedHomPresheaf i v)) = v := rfl

/-- On the original forward Hom, evaluation is the identity map. -/
theorem enrichedHomPresheafEvaluation_forward (x : B) :
    (enrichedHomPresheafEvaluation i v).map
      (old (enrichedHomPresheaf i v) x) (apex (enrichedHomPresheaf i v)) =
        𝟙 (i.obj x ⟶[SSet.{u}] v) := rfl

variable {X S : SSet.{u}}

/-- The straightening value of `p` as the actual forward-Hom diagram of its relative cone. -/
abbrev coherentStraighteningPresheaf (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    SimplicialPresheaf B :=
  enrichedHomPresheaf (coherentRelativeConeBase p φ) (coherentRelativeConeApex p φ)

open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl simplicialJoinInr)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)

private abbrev realizedJoin (X : SSet.{u}) :=
  coherentRealization.obj (simplicialJoin X (Δ[0] : SSet.{u}))

private abbrev joinOld (X : SSet.{u}) : coherentRealization.obj X ⟶ realizedJoin X :=
  coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))

private abbrev joinPoint (X : SSet.{u}) : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ realizedJoin X :=
  coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u}))

private abbrev realizedTerminalVertex : coherentRealization.obj (Δ[0] : SSet.{u}) :=
  vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
private theorem joinPoint_obj (X : SSet.{u}) :
    (joinPoint X).obj realizedTerminalVertex = coherentConeVertex X := by
  exact (vertex_map coherentRealization coherentRealizationObjectsIso
      (simplicialJoinInr X (Δ[0] : SSet.{u})) (SSet.yonedaEquiv (𝟙 _))).trans
    (congrArg (vertex coherentRealization coherentRealizationObjectsIso) (by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]))

private def realizedTerminalObjects : PUnit.{u + 1} ≃ coherentRealization.obj (Δ[0] : SSet.{u}) where
  toFun _ := realizedTerminalVertex
  invFun _ := PUnit.unit
  left_inv _ := Subsingleton.elim _ _
  right_inv x := by
    apply (Iso.toEquiv (coherentRealizationObjectsIso.app (Δ[0] : SSet.{u}))).injective
    exact SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private def apexEndomorphismTerminal (X : SSet.{u}) :
    IsTerminal (coherentConeVertex X ⟶[SSet.{u}] coherentConeVertex X) := by
  let a := (realizedTerminalVertex : coherentRealization.obj (Δ[0] : SSet.{u}))
  let I : IsTerminal (a ⟶[SSet.{u}] a) :=
    IsTerminal.ofUniqueHom (fun Z ↦ toUnit Z ≫ eId SSet.{u} a)
      (fun _ f ↦ homsSubterminal_point a a f _)
  let : IsIso ((joinPoint X).map a a) := (coherentRealizationJoinFull X Δ[0]).2 a a
  have h := I.ofIso (asIso ((joinPoint X).map a a))
  exact (joinPoint_obj X) ▸ h

private abbrev joinHomPresheaf (X : SSet.{u}) : SimplicialPresheaf (coherentRealization.obj X) :=
  enrichedHomPresheaf (joinOld X) (coherentConeVertex X)

private abbrev joinEvaluation (X : SSet.{u}) : asSCat (joinHomPresheaf X) ⟶ realizedJoin X :=
  enrichedHomPresheafEvaluation (joinOld X) (coherentConeVertex X)

private def joinEvaluationObjectEquiv (X : SSet.{u}) :
    (joinHomPresheaf X).Correspondence ≃ realizedJoin X :=
  (Equiv.optionEquivSumPUnit.{u, u} _).trans
    ((Equiv.sumCongr (Equiv.refl _) realizedTerminalObjects).trans
      (coherentRealizationJoinObjectEquiv X (Δ[0] : SSet.{u})))

private theorem joinEvaluationObjectEquiv_apply (X : SSet.{u})
    (x : (joinHomPresheaf X).Correspondence) :
    joinEvaluationObjectEquiv X x = (joinEvaluation X).obj x := by
  cases x
  · exact joinPoint_obj X
  · rfl

private theorem joinEvaluation_fullyFaithful (X : SSet.{u}) :
    LeanFormalizations.Quasicategories.EnrichedEquivalence.FullyFaithful (joinEvaluation X) := by
  intro a b
  cases a <;> cases b
  case none.none =>
    change IsIso (eId SSet.{u} (coherentConeVertex X))
    exact isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit (apexEndomorphismTerminal X) _
  case none.some b =>
    have hb := coherentRealizationJoinBackward X (Δ[0] : SSet.{u}) realizedTerminalVertex b
    have h : IsInitial (coherentConeVertex X ⟶[SSet.{u}] (joinOld X).obj b) := (joinPoint_obj X) ▸ hb
    exact isIso_of_isInitial (reverseHomIsInitial (joinHomPresheaf X) b) h _
  case some.none a =>
    change IsIso (𝟙 ((joinOld X).obj a ⟶[SSet.{u}] coherentConeVertex X))
    infer_instance
  case some.some a b => exact (coherentRealizationJoinFull X (Δ[0] : SSet.{u})).1 a b

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open LeanFormalizations.Quasicategories.EnrichedEquivalence (FullyFaithful inverse inverseHom_map)

private theorem enrichedHomCongr_eqToHom {A : SmallSimplicialCategory.{u}}
    {x y x' y' : A} (hx : x = x') (hy : y = y') :
    (Iso.eHomCongr SSet.{u}
      (eqToIso (C := ForgetEnrichment SSet.{u} A) hx)
      (eqToIso (C := ForgetEnrichment SSet.{u} A) hy)).hom =
        eqToHom (by rw [hx, hy]) := by
  subst x'
  subst y'
  exact congrArg (fun e ↦ e.hom)
    (Iso.eHomCongr_refl (C := ForgetEnrichment SSet.{u} A) SSet.{u} x y)

private theorem homMap_congr_functor {A C : SmallSimplicialCategory.{u}}
    {g k : A ⟶ C} (h : g = k) {x y : A} {a b : C}
    (hgx : g.obj x = a) (hgy : g.obj y = b) (hkx : k.obj x = a) (hky : k.obj y = b) :
    homMap g hgx hgy = homMap k hkx hky := by
  cases h
  rfl

private def strictEnrichedSection {A C : SmallSimplicialCategory.{u}} (f : A ⟶ C)
    (e : A ≃ C) (he : ∀ a, e a = f.obj a) (hf : FullyFaithful f) : C ⟶ A :=
  inverse f hf e.symm fun x ↦ eqToIso ((e.apply_symm_apply x).symm.trans (he (e.symm x)))

set_option backward.isDefEq.respectTransparency false in
private theorem strictEnrichedSection_comp {A C : SmallSimplicialCategory.{u}} (f : A ⟶ C)
    (e : A ≃ C) (he : ∀ a, e a = f.obj a) (hf : FullyFaithful f) :
    strictEnrichedSection f e he hf ≫ f = 𝟙 C := by
  let h (x : C) : x = f.obj (e.symm x) := (e.apply_symm_apply x).symm.trans (he (e.symm x))
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ (h x).symm) ?_
  intro x y
  change ((LeanFormalizations.Quasicategories.EnrichedEquivalence.inverseHom f hf e.symm
      (fun z ↦ eqToIso (h z)) x y) ≫ f.map (e.symm x) (e.symm y)) ≫ eqToHom _ = 𝟙 _
  rw [inverseHom_map, enrichedHomCongr_eqToHom, eqToHom_trans, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
private theorem mono_of_enrichedFullyFaithful_obj_injective {A C : SmallSimplicialCategory.{u}}
    (f : A ⟶ C) (hf : FullyFaithful f) (hi : Function.Injective f.obj) : Mono f where
  right_cancellation {T} g k h := by
    let e (x : T) : g.obj x = k.obj x := hi (congrArg (fun t : T ⟶ C ↦ t.obj x) h)
    refine EnrichedFunctor.ext SSet.{u} e ?_
    intro x y
    let : IsIso (f.map (k.obj x) (k.obj y)) := hf _ _
    apply (cancel_mono (f.map (k.obj x) (k.obj y))).mp
    change homMap g (e x) (e y) ≫ f.map (k.obj x) (k.obj y) =
      k.map x y ≫ f.map (k.obj x) (k.obj y)
    calc
      _ = homMap (g ≫ f) (congrArg f.obj (e x)) (congrArg f.obj (e y)) := by
        have hcomp := homMap_comp (F := g) (G := f) (H := g ≫ f) rfl (e x) (e y) rfl rfl
          (congrArg f.obj (e x)) (congrArg f.obj (e y))
        simpa only [homMap, eqToHom_refl, Category.comp_id] using hcomp
      _ = homMap (k ≫ f) rfl rfl := homMap_congr_functor h _ _ _ _
      _ = _ := Category.comp_id _

private def joinEvaluationIso (X : SSet.{u}) : asSCat (joinHomPresheaf X) ≅ realizedJoin X := by
  let f := joinEvaluation X
  let e := joinEvaluationObjectEquiv X
  let hf := joinEvaluation_fullyFaithful X
  let g := strictEnrichedSection f e (joinEvaluationObjectEquiv_apply X) hf
  have hgf : g ≫ f = 𝟙 _ := strictEnrichedSection_comp f e (joinEvaluationObjectEquiv_apply X) hf
  have hi : Function.Injective f.obj := by
    intro a b h
    apply e.injective
    exact (joinEvaluationObjectEquiv_apply X a).trans (h.trans (joinEvaluationObjectEquiv_apply X b).symm)
  let : Mono f := mono_of_enrichedFullyFaithful_obj_injective f hf hi
  refine ⟨f, g, (cancel_mono f).mp ?_, hgf⟩
  rw [Category.assoc, hgf, Category.comp_id, Category.id_comp]

private def correspondenceMapAlong {A B : SmallSimplicialCategory.{u}}
    {P : SimplicialPresheaf A} {Q : SimplicialPresheaf B} (g : A ⟶ B)
    (m : ∀ x, P.value x ⟶ Q.value (g.obj x))
    (hm : ∀ x y, P.action x y ≫ m x =
      (g.map x y ⊗ₘ m y) ≫ Q.action (g.obj x) (g.obj y)) : asSCat P ⟶ asSCat Q where
  obj x := match x with
    | .some x => .some (g.obj x)
    | .none => .none
  map x y := match x, y with
    | .some x, .some y => g.map x y
    | .some x, .none => m x
    | .none, .some _ => 𝟙 _
    | .none, .none => 𝟙 _
  map_id := by
    intro x
    cases x
    · rfl
    · exact g.map_id _
  map_comp := by
    intro x y z
    cases x <;> cases y <;> cases z
    case some.some.some x y z => exact g.map_comp x y z
    case some.some.none x y => exact hm x y
    case some.none.some x z =>
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨_, w⟩
      exact w.property.elim
    all_goals
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨_, _⟩
      rfl

private theorem homMap_eComp {C D : SmallSimplicialCategory.{u}}
    (f : C ⟶ D) {x y z : C} {a b c : D}
    (hx : f.obj x = a) (hy : f.obj y = b) (hz : f.obj z = c) :
    eComp SSet.{u} x y z ≫ homMap f hx hz =
      (homMap f hx hy ⊗ₘ homMap f hy hz) ≫ eComp SSet.{u} a b c := by
  subst a
  subst b
  subst c
  simpa only [homMap, eqToHom_refl, Category.comp_id] using f.map_comp x y z

private theorem homMap_eId {C D : SmallSimplicialCategory.{u}}
    (f : C ⟶ D) {x : C} {a : D} (hx : f.obj x = a) :
    eId SSet.{u} x ≫ homMap f hx hx = eId SSet.{u} a := by
  subst a
  simpa only [homMap, eqToHom_refl, Category.comp_id] using f.map_id x

section

variable {A B C D : SmallSimplicialCategory.{u}}
  (g : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (f : C ⟶ D) (hc : i ≫ f = g ≫ j)
  (u : C) (w : D) (hv : f.obj u = w)

include hc in
private theorem square_obj (x : A) : f.obj (i.obj x) = j.obj (g.obj x) :=
  congrArg (fun k : A ⟶ D ↦ k.obj x) hc

private theorem square_hom (x y : A) :
    i.map x y ≫ homMap f (square_obj g i j f hc x) (square_obj g i j f hc y) =
      g.map x y ≫ j.map (g.obj x) (g.obj y) := by
  have h := homMap_comp (F := i) (G := f) (H := g ≫ j) hc (a := x) (b := y)
    rfl rfl (square_obj g i j f hc x) (square_obj g i j f hc y) rfl rfl
  change (i.map x y ≫ 𝟙 _) ≫ homMap f (square_obj g i j f hc x) (square_obj g i j f hc y) =
    (g.map x y ≫ j.map (g.obj x) (g.obj y)) ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

private abbrev homPresheafComparisonComponent (x : A) :
    (enrichedHomPresheaf i u).value x ⟶ (enrichedHomPresheaf j w).value (g.obj x) :=
  homMap f (square_obj g i j f hc x) hv

set_option backward.isDefEq.respectTransparency false in
private theorem homPresheafComparison_action (x y : A) :
    (enrichedHomPresheaf i u).action x y ≫ homPresheafComparisonComponent g i j f hc u w hv x =
      (g.map x y ⊗ₘ homPresheafComparisonComponent g i j f hc u w hv y) ≫
        (enrichedHomPresheaf j w).action (g.obj x) (g.obj y) := by
  rw [enrichedHomPresheaf_action, enrichedHomPresheaf_action, Category.assoc,
    homMap_eComp f (square_obj g i j f hc x) (square_obj g i j f hc y) hv,
    whiskerRight_comp_tensorHom_assoc]
  change ((i.map x y ≫ homMap f (square_obj g i j f hc x) (square_obj g i j f hc y)) ⊗ₘ
      homPresheafComparisonComponent g i j f hc u w hv y) ≫
      eComp SSet.{u} (j.obj (g.obj x)) (j.obj (g.obj y)) w = _
  rw [square_hom g i j f hc x y]
  exact (tensorHom_comp_whiskerRight_assoc (g.map x y) (j.map (g.obj x) (g.obj y))
    (homPresheafComparisonComponent g i j f hc u w hv y)
    (eComp SSet.{u} (j.obj (g.obj x)) (j.obj (g.obj y)) w)).symm

private def homPresheafCorrespondenceMap :
    asSCat (enrichedHomPresheaf i u) ⟶ asSCat (enrichedHomPresheaf j w) :=
  correspondenceMapAlong g (homPresheafComparisonComponent g i j f hc u w hv)
    (homPresheafComparison_action g i j f hc u w hv)

end

set_option backward.isDefEq.respectTransparency false in
private theorem correspondenceMapAlong_inclusion {A B : SmallSimplicialCategory.{u}}
    {P : SimplicialPresheaf A} {Q : SimplicialPresheaf B} (g : A ⟶ B)
    (m : ∀ x, P.value x ⟶ Q.value (g.obj x))
    (hm : ∀ x y, P.action x y ≫ m x =
      (g.map x y ⊗ₘ m y) ≫ Q.action (g.obj x) (g.obj y)) :
    inclusion P ≫ correspondenceMapAlong g m hm = g ≫ inclusion Q := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change (𝟙 _ ≫ g.map x y) ≫ 𝟙 _ = g.map x y ≫ 𝟙 _
  rw [Category.id_comp]

section

variable {A B C D : SmallSimplicialCategory.{u}}
  (g : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (f : C ⟶ D) (hc : i ≫ f = g ≫ j)
  (u : C) (w : D) (hv : f.obj u = w)

set_option backward.isDefEq.respectTransparency false in
private theorem homPresheafCorrespondenceMap_evaluation :
    enrichedHomPresheafEvaluation i u ≫ f =
      homPresheafCorrespondenceMap g i j f hc u w hv ≫ enrichedHomPresheafEvaluation j w := by
  let hobj : ∀ x : asSCat (enrichedHomPresheaf i u),
      (enrichedHomPresheafEvaluation i u ≫ f).obj x =
        (homPresheafCorrespondenceMap g i j f hc u w hv ≫ enrichedHomPresheafEvaluation j w).obj x :=
    fun x ↦ match x with
      | .some x => square_obj g i j f hc x
      | .none => hv
  refine EnrichedFunctor.ext SSet.{u} hobj ?_
  intro x y
  cases x <;> cases y
  case some.some x y =>
    change (i.map x y ≫ f.map (i.obj x) (i.obj y)) ≫ eqToHom _ =
      g.map x y ≫ j.map (g.obj x) (g.obj y)
    rw [Category.assoc]
    exact square_hom g i j f hc x y
  case some.none x =>
    change (𝟙 _ ≫ f.map (i.obj x) u) ≫ eqToHom _ =
      homPresheafComparisonComponent g i j f hc u w hv x ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  case none.some y =>
    exact (reverseHomIsInitial (enrichedHomPresheaf i u) y).hom_ext _ _
  case none.none =>
    change (eId SSet.{u} u ≫ f.map u u) ≫ eqToHom _ = 𝟙 _ ≫ eId SSet.{u} w
    rw [Category.assoc, Category.id_comp]
    exact homMap_eId f hv

end

private abbrev relativeConeJoinLeg (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    realizedJoin X ⟶ coherentRelativeCone p φ :=
  pushout.inl (joinOld X) (coherentRealization.map p ≫ φ)

private theorem joinOld_relativeConeJoinLeg (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    joinOld X ≫ relativeConeJoinLeg p φ =
      (coherentRealization.map p ≫ φ) ≫ coherentRelativeConeBase p φ :=
  pushout.condition

private theorem joinOld_joinEvaluationInv (X : SSet.{u}) :
    joinOld X ≫ (joinEvaluationIso X).inv = inclusion (joinHomPresheaf X) := by
  apply (cancel_mono (joinEvaluationIso X).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (enrichedHomPresheafEvaluation_inclusion (joinOld X) (coherentConeVertex X)).symm

private theorem joinEvaluationInv_apex (X : SSet.{u}) :
    (joinEvaluationIso X).inv.obj (coherentConeVertex X) = apex (joinHomPresheaf X) :=
  congrArg (fun f : asSCat (joinHomPresheaf X) ⟶ asSCat (joinHomPresheaf X) ↦
    f.obj (apex (joinHomPresheaf X))) (joinEvaluationIso X).hom_inv_id

private abbrev relativeConeCorrespondenceMap (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    asSCat (joinHomPresheaf X) ⟶ asSCat (coherentStraighteningPresheaf p φ) :=
  homPresheafCorrespondenceMap (coherentRealization.map p ≫ φ) (joinOld X)
    (coherentRelativeConeBase p φ) (relativeConeJoinLeg p φ) (joinOld_relativeConeJoinLeg p φ)
    (coherentConeVertex X) (coherentRelativeConeApex p φ) rfl

private abbrev relativeJoinToCorrespondence (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    realizedJoin X ⟶ asSCat (coherentStraighteningPresheaf p φ) :=
  (joinEvaluationIso X).inv ≫ relativeConeCorrespondenceMap p φ

private theorem joinOld_relativeJoinToCorrespondence (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) :
    joinOld X ≫ relativeJoinToCorrespondence p φ =
      (coherentRealization.map p ≫ φ) ≫ inclusion (coherentStraighteningPresheaf p φ) := by
  change joinOld X ≫ ((joinEvaluationIso X).inv ≫ _) = _
  rw [← Category.assoc, joinOld_joinEvaluationInv]
  exact correspondenceMapAlong_inclusion _ _ _

private theorem relativeJoinToCorrespondence_apex (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) :
    (relativeJoinToCorrespondence p φ).obj (coherentConeVertex X) =
      apex (coherentStraighteningPresheaf p φ) :=
  congrArg (relativeConeCorrespondenceMap p φ).obj (joinEvaluationInv_apex X)

/-- Evaluation from the correspondence of the actual straightening presheaf
into the original relative enriched cone. -/
abbrev coherentStraighteningEvaluation (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    asSCat (coherentStraighteningPresheaf p φ) ⟶ coherentRelativeCone p φ :=
  enrichedHomPresheafEvaluation (coherentRelativeConeBase p φ) (coherentRelativeConeApex p φ)

private theorem relativeJoinToCorrespondence_evaluation (p : X ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) :
    relativeJoinToCorrespondence p φ ≫ coherentStraighteningEvaluation p φ = relativeConeJoinLeg p φ := by
  have h := homPresheafCorrespondenceMap_evaluation (coherentRealization.map p ≫ φ) (joinOld X)
    (coherentRelativeConeBase p φ) (relativeConeJoinLeg p φ) (joinOld_relativeConeJoinLeg p φ)
    (coherentConeVertex X) (coherentRelativeConeApex p φ) rfl
  change joinEvaluation X ≫ relativeConeJoinLeg p φ =
    relativeConeCorrespondenceMap p φ ≫ coherentStraighteningEvaluation p φ at h
  change ((joinEvaluationIso X).inv ≫ relativeConeCorrespondenceMap p φ) ≫
    coherentStraighteningEvaluation p φ = relativeConeJoinLeg p φ
  rw [Category.assoc, ← h, ← Category.assoc]
  change ((joinEvaluationIso X).inv ≫ (joinEvaluationIso X).hom) ≫ _ = _
  rw [Iso.inv_hom_id, Category.id_comp]

/-- The actual relative enriched cone maps to the correspondence of its
straightening presheaf by descent on its two original legs. -/
def coherentStraighteningSection (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    coherentRelativeCone p φ ⟶ asSCat (coherentStraighteningPresheaf p φ) :=
  pushout.desc (relativeJoinToCorrespondence p φ) (inclusion (coherentStraighteningPresheaf p φ))
    (joinOld_relativeJoinToCorrespondence p φ)

/-- The section compares the original old-base leg with the inclusion of the correspondence. -/
theorem coherentStraighteningSection_base (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    coherentRelativeConeBase p φ ≫ coherentStraighteningSection p φ =
      inclusion (coherentStraighteningPresheaf p φ) := pushout.inr_desc _ _ _

/-- The section carries the original appended apex to the correspondence apex. -/
theorem coherentStraighteningSection_apex (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    (coherentStraighteningSection p φ).obj (coherentRelativeConeApex p φ) =
      apex (coherentStraighteningPresheaf p φ) := by
  change (relativeConeJoinLeg p φ ≫ coherentStraighteningSection p φ).obj
    (coherentConeVertex X) = _
  have h : relativeConeJoinLeg p φ ≫ coherentStraighteningSection p φ =
      relativeJoinToCorrespondence p φ := pushout.inl_desc _ _ _
  rw [h]
  exact relativeJoinToCorrespondence_apex p φ

/-- On the actual relative enriched pushout, the section followed by evaluation is the identity. -/
theorem coherentStraighteningSection_evaluation (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    coherentStraighteningSection p φ ≫ coherentStraighteningEvaluation p φ = 𝟙 _ := by
  apply pushout.hom_ext
  · change relativeConeJoinLeg p φ ≫ (coherentStraighteningSection p φ ≫
      coherentStraighteningEvaluation p φ) = relativeConeJoinLeg p φ ≫ 𝟙 _
    have h : relativeConeJoinLeg p φ ≫ coherentStraighteningSection p φ =
      relativeJoinToCorrespondence p φ := pushout.inl_desc _ _ _
    rw [← Category.assoc, h, relativeJoinToCorrespondence_evaluation, Category.comp_id]
  · change coherentRelativeConeBase p φ ≫ (coherentStraighteningSection p φ ≫
      coherentStraighteningEvaluation p φ) = coherentRelativeConeBase p φ ≫ 𝟙 _
    rw [← Category.assoc, coherentStraighteningSection_base, enrichedHomPresheafEvaluation_inclusion,
      Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The section induces the identity on the original marked forward Hom. -/
theorem coherentStraighteningSection_forward (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (x : B) :
    homMap (coherentStraighteningSection p φ)
      (congrArg (fun k : B ⟶ asSCat (coherentStraighteningPresheaf p φ) ↦ k.obj x)
        (coherentStraighteningSection_base p φ)) (coherentStraighteningSection_apex p φ) = 𝟙 _ := by
  let hOld := congrArg (fun k : B ⟶ asSCat (coherentStraighteningPresheaf p φ) ↦ k.obj x)
    (coherentStraighteningSection_base p φ)
  let hApex := coherentStraighteningSection_apex p φ
  have h := homMap_comp (F := coherentStraighteningSection p φ)
    (G := coherentStraighteningEvaluation p φ) (H := 𝟙 (coherentRelativeCone p φ))
    (coherentStraighteningSection_evaluation p φ) hOld hApex rfl rfl rfl rfl
  change homMap (coherentStraighteningSection p φ) hOld hApex ≫ 𝟙 _ = 𝟙 _ at h
  simpa only [Category.comp_id] using h

namespace SimplicialPresheaf.Transformation

variable {B : SmallSimplicialCategory.{u}} {P Q : SimplicialPresheaf B}

/-- A family of maps commuting with the full simplicial action gives a
unit-graded enriched transformation. -/
def ofAction (m : ∀ x, P.value x ⟶ Q.value x)
    (hm : ∀ x y, P.action x y ≫ m x = (x ⟶[SSet.{u}] y) ◁ m y ≫ Q.action x y) :
    P.Transformation Q where
  app x := MonoidalClosed.curry' (m x.unop)
  naturality x y := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, ⟨⟩, g⟩
    change ((ihom.ev (P.value y.unop)).app (Q.value y.unop)).app d
        ⟨(P.action y.unop x.unop).app d ⟨g, v⟩,
          (MonoidalClosed.curry' (m y.unop)).app d PUnit.unit⟩ =
      (Q.action y.unop x.unop).app d
        ⟨g, ((ihom.ev (P.value x.unop)).app (Q.value x.unop)).app d
          ⟨v, (MonoidalClosed.curry' (m x.unop)).app d PUnit.unit⟩⟩
    simp only [MonoidalClosed.curry', evaluation_curry_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm y.unop x.unop) d) ⟨g, v⟩

/-- The value of a transformation constructed from its action equation is its original component. -/
@[simp] theorem mapValue_ofAction (m : ∀ x, P.value x ⟶ Q.value x)
    (hm : ∀ x y, P.action x y ≫ m x = (x ⟶[SSet.{u}] y) ◁ m y ≫ Q.action x y) (x : B) :
    mapValue (ofAction m hm) x = m x := MonoidalClosed.uncurry'_curry' (m x)

/-- Unit-graded enriched transformations are determined by their actual presheaf components. -/
theorem ext_mapValue {a b : P.Transformation Q} (h : ∀ x : B, mapValue a x = mapValue b x) : a = b := by
  apply GradedNatTrans.ext
  funext x
  exact MonoidalClosed.curryHomEquiv'.symm.injective (h x.unop)

end SimplicialPresheaf.Transformation

variable (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (F : SimplicialPresheaf B)

/-- Enriched maps from the actual relative cone preserving the prescribed old base and apex. -/
abbrev coherentStraighteningMarkedMaps :=
  {g : coherentRelativeCone p φ ⟶ asSCat F //
    coherentRelativeConeBase p φ ≫ g = inclusion F ∧
      g.obj (coherentRelativeConeApex p φ) = apex F}

private theorem markedMap_old_obj (g : coherentStraighteningMarkedMaps p φ F) (x : B) :
    g.val.obj ((coherentRelativeConeBase p φ).obj x) = old F x :=
  congrArg (fun k : B ⟶ asSCat F ↦ k.obj x) g.property.1

private abbrev markedMap_forward (g : coherentStraighteningMarkedMaps p φ F) (x : B) :
    (coherentStraighteningPresheaf p φ).value x ⟶ F.value x :=
  homMap g.val (markedMap_old_obj p φ F g x) g.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem correspondenceHomPresheaf_action (x y : B) :
    (enrichedHomPresheaf (inclusion F) (apex F)).action x y = F.action x y := by
  calc
    _ = 𝟙 (x ⟶[SSet.{u}] y) ▷ F.value y ≫ F.action x y :=
      enrichedHomPresheaf_action (inclusion F) (apex F) x y
    _ = _ := by rw [id_whiskerRight, Category.id_comp]

/-- Read a marked map on the original forward Homs, with naturality on the whole Hom object. -/
def coherentStraighteningMarkedToTransformation (g : coherentStraighteningMarkedMaps p φ F) :
    (coherentStraighteningPresheaf p φ).Transformation F :=
  SimplicialPresheaf.Transformation.ofAction (markedMap_forward p φ F g) fun x y ↦ by
    have h := homPresheafComparison_action (𝟙 B) (coherentRelativeConeBase p φ) (inclusion F)
      g.val (g.property.1.trans (Category.id_comp _).symm) (coherentRelativeConeApex p φ)
      (apex F) g.property.2 x y
    change (coherentStraighteningPresheaf p φ).action x y ≫ markedMap_forward p φ F g x =
      (𝟙 (x ⟶[SSet.{u}] y) ⊗ₘ markedMap_forward p φ F g y) ≫
        (enrichedHomPresheaf (inclusion F) (apex F)).action x y at h
    rw [id_tensorHom, correspondenceHomPresheaf_action] at h
    exact h

private theorem markedToTransformation_value (g : coherentStraighteningMarkedMaps p φ F) (x : B) :
    SimplicialPresheaf.Transformation.mapValue
      (coherentStraighteningMarkedToTransformation p φ F g) x = markedMap_forward p φ F g x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- Recover the actual marked map from the section of the relative cone and the given transformation. -/
def coherentStraighteningTransformationToMarked
    (a : (coherentStraighteningPresheaf p φ).Transformation F) : coherentStraighteningMarkedMaps p φ F :=
  ⟨coherentStraighteningSection p φ ≫ SimplicialPresheaf.Correspondence.map a, by
    rw [← Category.assoc, coherentStraighteningSection_base, SimplicialPresheaf.Correspondence.inclusion_map], by
    change (SimplicialPresheaf.Correspondence.map a).obj
      ((coherentStraighteningSection p φ).obj (coherentRelativeConeApex p φ)) = _
    rw [coherentStraighteningSection_apex, SimplicialPresheaf.Correspondence.map_apex]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_markedMap_eq (g : coherentStraighteningMarkedMaps p φ F) :
    coherentStraighteningEvaluation p φ ≫ g.val = SimplicialPresheaf.Correspondence.map
      (coherentStraighteningMarkedToTransformation p φ F g) := by
  let P := coherentStraighteningPresheaf p φ
  let a := coherentStraighteningMarkedToTransformation p φ F g
  let e (x : asSCat P) : (coherentStraighteningEvaluation p φ ≫ g.val).obj x =
      (SimplicialPresheaf.Correspondence.map a).obj x :=
    match x with
    | .some x => markedMap_old_obj p φ F g x
    | .none => g.property.2
  refine EnrichedFunctor.ext SSet.{u} e ?_
  intro x y
  cases x <;> cases y
  case some.some x y =>
    have hc : inclusion P ≫ (coherentStraighteningEvaluation p φ ≫ g.val) = inclusion F := by
      rw [← Category.assoc, enrichedHomPresheafEvaluation_inclusion, g.property.1]
    have h := homMap_comp (F := inclusion P) (G := coherentStraighteningEvaluation p φ ≫ g.val)
      (H := inclusion F) hc (a := x) (b := y) rfl rfl (e (old P x)) (e (old P y)) rfl rfl
    change (𝟙 _ ≫ 𝟙 _) ≫ homMap (coherentStraighteningEvaluation p φ ≫ g.val)
      (e (old P x)) (e (old P y)) = 𝟙 _ ≫ 𝟙 _ at h
    change homMap (coherentStraighteningEvaluation p φ ≫ g.val) (e (old P x)) (e (old P y)) = 𝟙 _
    simpa only [Category.id_comp, Category.comp_id] using h
  case some.none x =>
    change (𝟙 _ ≫ g.val.map (coherentRelativeConeBase p φ |>.obj x)
      (coherentRelativeConeApex p φ)) ≫ eqToHom _ =
        SimplicialPresheaf.Transformation.mapValue a x
    rw [Category.id_comp, markedToTransformation_value]
    rfl
  case none.some y => exact (reverseHomIsInitial P y).hom_ext _ _
  case none.none =>
    change (eId SSet.{u} (coherentRelativeConeApex p φ) ≫
      g.val.map (coherentRelativeConeApex p φ) (coherentRelativeConeApex p φ)) ≫ eqToHom _ = 𝟙 _
    rw [Category.assoc]
    exact homMap_eId g.val g.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem transformationToMarked_forward
    (a : (coherentStraighteningPresheaf p φ).Transformation F) (x : B) :
    markedMap_forward p φ F (coherentStraighteningTransformationToMarked p φ F a) x =
      SimplicialPresheaf.Transformation.mapValue a x := by
  let P := coherentStraighteningPresheaf p φ
  let actual := coherentStraighteningTransformationToMarked p φ F a
  let hOld := congrArg (fun k : B ⟶ asSCat P ↦ k.obj x) (coherentStraighteningSection_base p φ)
  have h := homMap_comp (F := coherentStraighteningSection p φ)
    (G := SimplicialPresheaf.Correspondence.map a) (H := actual.val) rfl
    hOld (coherentStraighteningSection_apex p φ) rfl rfl (markedMap_old_obj p φ F actual x)
    actual.property.2
  rw [coherentStraighteningSection_forward] at h
  change (𝟙 _ : P.value x ⟶ P.value x) ≫
      ((SimplicialPresheaf.Correspondence.map a).map (old P x) (apex P) ≫ 𝟙 _) =
    markedMap_forward p φ F actual x at h
  rw [Category.comp_id, Category.id_comp, SimplicialPresheaf.Correspondence.map_forwardHom] at h
  exact h.symm

/-- The actual marked cone maps are classified by genuine enriched transformations
from the original straightening Hom diagram. -/
def coherentStraighteningMarkedEquiv :
    coherentStraighteningMarkedMaps p φ F ≃ (coherentStraighteningPresheaf p φ).Transformation F where
  toFun := coherentStraighteningMarkedToTransformation p φ F
  invFun := coherentStraighteningTransformationToMarked p φ F
  left_inv g := by
    apply Subtype.ext
    change coherentStraighteningSection p φ ≫ SimplicialPresheaf.Correspondence.map
      (coherentStraighteningMarkedToTransformation p φ F g) = g.val
    rw [← evaluation_markedMap_eq, ← Category.assoc, coherentStraighteningSection_evaluation,
      Category.id_comp]
  right_inv a := by
    apply SimplicialPresheaf.Transformation.ext_mapValue
    intro x
    exact (markedToTransformation_value p φ F _ x).trans (transformationToMarked_forward p φ F a x)

end
end HigherToposTheory
