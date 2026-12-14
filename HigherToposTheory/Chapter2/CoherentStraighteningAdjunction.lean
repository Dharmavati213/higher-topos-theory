module

public import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
public import HigherToposTheory.Chapter1.CoherentRealizationJoin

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

end
end HigherToposTheory
