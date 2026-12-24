module

public import HigherToposTheory.Chapter3.EnrichedModel.FullModel
import HigherToposTheory.Chapter3.EnrichedModel.PairHoms
import HigherToposTheory.Chapter3.MarkedCofibrations
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedAddObject
import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentPushout
import HigherToposTheory.Chapter3.EnrichedModel.WalkingStageWeakEquivalence

/-!
# Cofibrations on original enriched hom objects

[HTT Remark A.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879),
April 2017, printed p. 861.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
open HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

section CobaseChange

variable {C : Type u} [Category.{v} C]

/-- A map satisfies `afterCobaseChange P` when every cobase change of it satisfies `P`. -/
private def afterCobaseChange (P : MorphismProperty C) : MorphismProperty C :=
  fun X Y f ↦ ∀ (X' Y' : C) (g : X ⟶ X') (g' : Y ⟶ Y') (f' : X' ⟶ Y'),
    IsPushout f g g' f' → P f'

private theorem afterCobaseChange_le (P : MorphismProperty C) : afterCobaseChange P ≤ P :=
  fun _ _ f hf ↦ hf _ _ _ _ _ (IsPushout.id_vert f)

private instance (P : MorphismProperty C) : (afterCobaseChange P).IsStableUnderCobaseChange where
  of_isPushout sq hf := fun _ _ _ _ _ sq' ↦ hf _ _ _ _ _ (sq.flip.paste_vert sq')

private instance (P : MorphismProperty C) [HasPushouts C] [P.IsStableUnderRetracts] :
    (afterCobaseChange P).IsStableUnderRetracts where
  of_retract {_ _ _ _ f k} h hk := by
    intro X' Y' g g' f' sq
    let sq' := IsPushout.of_hasPushout k (h.r.left ≫ g)
    let i := sq.desc (h.i.right ≫ pushout.inl k (h.r.left ≫ g))
      (pushout.inr k (h.r.left ≫ g)) (by
        rw [← h.i_w_assoc, sq'.w, ← Category.assoc, ← Category.assoc, h.retract_left]
        simp)
    let r := sq'.desc (h.r.right ≫ g') f' (by rw [← h.r_w_assoc, Category.assoc, sq.w])
    apply P.of_retract (g := pushout.inr k (h.r.left ≫ g)) _ (hk _ _ _ _ _ sq')
    refine {
      i := Arrow.homMk (𝟙 X') i (by simp [i])
      r := Arrow.homMk (𝟙 X') r (by simp [r])
      retract := ?_ }
    apply Arrow.hom_ext
    · exact Category.id_comp _
    · change i ≫ r = 𝟙 Y'
      apply sq.hom_ext
      · rw [← Category.assoc, sq.inl_desc, Category.assoc, sq'.inl_desc,
          ← Category.assoc, h.retract_right, Category.id_comp, Category.comp_id]
      · simp [i, r]

section Transfinite

variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]

attribute [local instance] IsFiltered.isConnected

/-- Lift the chain to the under category of its source. -/
private noncomputable def transfiniteCompositionUnder {X Y : C} {f : X ⟶ Y}
    (t : CategoryTheory.TransfiniteCompositionOfShape J f) :
    CategoryTheory.TransfiniteCompositionOfShape J
      (Under.homMk f : Under.mk (𝟙 X) ⟶ Under.mk f) := by
  let a (j : J) := t.isoBot.inv ≫ t.F.map (homOfLE (bot_le : ⊥ ≤ j))
  let F := t.F.toUnder X a (by
    intro j k m
    simp only [a, Category.assoc, ← Functor.map_comp]
    rfl)
  have ha (j : J) : a j ≫ t.incl.app j = f := by simp [a, Category.assoc]
  refine {
    F := F
    isoBot := Under.isoMk t.isoBot ?_
    isWellOrderContinuous := ⟨fun j hj ↦ ⟨?_⟩⟩
    incl := { app j := Under.homMk (t.incl.app j) (ha j)
              naturality j k m := Under.UnderMorphism.ext (t.incl.naturality m) }
    isColimit := ?_
    fac := Under.UnderMorphism.ext t.fac }
  · change a ⊥ ≫ t.isoBot.hom = 𝟙 X
    simp [a]
  · letI : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    exact isColimitOfReflects (Under.forget X) (t.F.isColimitOfIsWellOrderContinuous j hj)
  · exact isColimitOfReflects (Under.forget X) t.isColimit

private theorem underPushout_map_isPushout [HasPushouts C] {X X' : C} (g : X ⟶ X')
    {U V : Under X} (m : U ⟶ V) :
    IsPushout m.right (pushout.inl U.hom g) (pushout.inl V.hom g)
      ((Under.pushout g).map m).right := by
  have hw : pushout.inr U.hom g ≫ ((Under.pushout g).map m).right =
      pushout.inr V.hom g := Under.w ((Under.pushout g).map m)
  have sq : IsPushout (U.hom ≫ m.right) g (pushout.inl V.hom g)
      (pushout.inr U.hom g ≫ ((Under.pushout g).map m).right) := by
    erw [Under.w m, hw]
    exact IsPushout.of_hasPushout V.hom g
  exact sq.of_left (by simp) (IsPushout.of_hasPushout U.hom g)

private instance (P : MorphismProperty C) [HasPushouts C] [P.IsStableUnderTransfiniteCompositionOfShape J] :
    (afterCobaseChange P).IsStableUnderTransfiniteCompositionOfShape J where
  le := by
    rintro X Y f ⟨t⟩ X' Y' g g' f' sq
    let F := Under.pushout g ⋙ Under.forget X'
    let : (Under.pushout g).IsLeftAdjoint := ⟨_, ⟨Under.mapPushoutAdj g⟩⟩
    let : PreservesColimitsOfShape J F := by dsimp [F]; infer_instance
    let : PreservesWellOrderContinuousOfShape J F := ⟨fun j hj ↦ by
      let : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
      dsimp [F]
      infer_instance⟩
    let k : Under.mk (𝟙 X) ⟶ Under.mk f := Under.homMk f
    let lifted := transfiniteCompositionUnder t.toTransfiniteCompositionOfShape
    have mapped : P.TransfiniteCompositionOfShape J (F.map k) := {
      toTransfiniteCompositionOfShape := lifted.map F
      map_mem j hj := by
        let m := lifted.F.map (homOfLE (Order.le_succ j))
        exact t.map_mem j hj _ _ _ _ _ (underPushout_map_isPushout g m) }
    let start := IsPushout.id_horiz g
    have e : Arrow.mk f' ≅ Arrow.mk (F.map k) :=
      Arrow.isoMk start.isoPushout sq.isoPushout (by
        change start.isoPushout.hom ≫ F.map k = f' ≫ sq.isoPushout.hom
        have hstart : start.isoPushout.hom = pushout.inr (𝟙 X) g := by
          simpa only [Category.id_comp] using start.inr_isoPushout_hom
        rw [hstart, sq.inr_isoPushout_hom]
        exact Under.w ((Under.pushout g).map k))
    exact P.transfiniteCompositionsOfShape_le J f' ⟨mapped.ofArrowIso e.symm⟩

private instance (P : MorphismProperty C) [HasPushouts C] [P.IsStableUnderTransfiniteComposition.{w}] :
    (afterCobaseChange P).IsStableUnderTransfiniteComposition.{w} where

end Transfinite

end CobaseChange
open FilteredEnrichedColimits

universe w v u

attribute [local instance] enrichedCategory

noncomputable section

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]


section MovingPair

private abbrev fromBottom (J : Type w) [PartialOrder J] [OrderBot J] : J ≌ Under (⊥ : J) :=
  (Under.equivalenceOfIsInitial isInitialBot).symm

section Chain

variable {J : Type w} [LinearOrder J] [OrderBot J]
  (F : J ⥤ Enr (V := V)) (a b : F.obj ⊥)

private abbrev carriedObject (j : J) (x : F.obj ⊥) : F.obj j :=
  (F.map (homOfLE bot_le : ⊥ ⟶ j)).obj x

private def movingPairDiagram : J ⥤ V :=
  (fromBottom J).functor ⋙ (pointedTail (B := pairs) (D := F) (i := ⊥) (a, b) ⋙ pairHoms)

private def movingPairCocone (S : Cocone F) : Cocone (movingPairDiagram F a b) :=
  (pairHoms.mapCocone (pointedTailCocone (B := pairs) S (i := ⊥) (a, b))).whisker
    (fromBottom J).functor

private theorem movingPairDiagram_map [HasColimitsOfSize.{w,w} V] {j k : J} (r : j ⟶ k) :
    (movingPairDiagram F a b).map r =
      mapHom (F.map r) (a := carriedObject F j a) (b := carriedObject F j b)
        (c := carriedObject F k a) (d := carriedObject F k b)
        (congrArg (fun g : F.obj ⊥ ⟶ F.obj k ↦ g.obj a)
          ((F.map_comp (homOfLE bot_le) r).symm.trans (congrArg F.map (Subsingleton.elim _ _))))
        (congrArg (fun g : F.obj ⊥ ⟶ F.obj k ↦ g.obj b)
          ((F.map_comp (homOfLE bot_le) r).symm.trans (congrArg F.map (Subsingleton.elim _ _)))) :=
  pairTail_map F (a := a) (b := b) rfl rfl ((fromBottom J).functor.map r) _ _

variable [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

-- pairHoms_colimit compares the specified cocone with enrichedColimit using
-- isColimitPairTail and pairTailLeg.
private def movingPairIsColimit {S : Cocone F} (hS : IsColimit S) :
    IsColimit (movingPairCocone F a b S) :=
  (pairHoms_colimit hS ⊥ a b).whiskerEquivalence (fromBottom J)

set_option backward.isDefEq.respectTransparency false in
private theorem movingPairContinuous [F.IsWellOrderContinuous] :
    (movingPairDiagram F a b).IsWellOrderContinuous := by
  constructor
  intro j hj
  -- Each limit cut contains the same bottom stage as the full chain.
  let : OrderBot (Set.Iio j) :=
    { bot := ⟨⊥, Order.IsSuccLimit.bot_lt hj⟩
      bot_le := fun _ ↦ bot_le }
  let G : Set.Iio j ⥤ Enr (V := V) := (Set.principalSegIio j).monotone.functor ⋙ F
  let S : Cocone G := (Set.principalSegIio j).cocone F
  have h := movingPairIsColimit G a b (S := S) (F.isColimitOfIsWellOrderContinuous j hj)
  exact ⟨by
    refine h.ofIsoColimit (Cocone.ext (Iso.refl _) (fun k ↦ ?_))
    exact (Category.comp_id _).trans (by rfl)⟩

end Chain

variable [ModelCategory V]

private theorem cofibration_mapHom {C D : Enr (V := V)} (g : C ⟶ D)
    {a b : C} {c d : D} (ha : g.obj a = c) (hb : g.obj b = d)
    (h : Cofibration (g.map a b)) : Cofibration (mapHom g ha hb) := by
  subst c d
  rwa [mapHom_rfl]

variable [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

set_option backward.isDefEq.respectTransparency false in
/-- A transfinite composite of enriched functors that induce base cofibrations on every
source Hom at each successor stage induces a base cofibration on every original Hom. -/
private theorem homCofibration_of_transfiniteComposition
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {C D : EnrichedCat.{w,u,w} V} {f : C ⟶ D}
    (t : CategoryTheory.TransfiniteCompositionOfShape J f)
    (h : ∀ (j : J), ¬IsMax j → ∀ x y : t.F.obj j,
      Cofibration ((t.F.map (homOfLE (Order.le_succ j))).map x y))
    (a b : C) : Cofibration (f.map a b) := by
  let a₀ := t.isoBot.inv.obj a
  let b₀ := t.isoBot.inv.obj b
  let F := movingPairDiagram t.F a₀ b₀
  let S := movingPairCocone t.F a₀ b₀ (Cocone.mk D t.incl)
  -- Lift the bottom isomorphism to the selected pair.
  let p := (pairs (V := V)).elementsMk C (a, b)
  let q := (pointedTail (B := pairs) (D := t.F) (i := ⊥) (a₀, b₀)).obj
    ((fromBottom J).functor.obj ⊥)
  have hb : t.F.map (homOfLE bot_le : (⊥ : J) ⟶ ⊥) = 𝟙 (t.F.obj ⊥) := t.F.map_id _
  have he : pairs.map t.isoBot.inv p.val = q.val := by
    change (a₀, b₀) = ((t.F.map (homOfLE bot_le : (⊥ : J) ⟶ ⊥)).obj a₀,
      (t.F.map (homOfLE bot_le : (⊥ : J) ⟶ ⊥)).obj b₀)
    rw [hb]
    rfl
  let e : p ≅ q := Functor.Elements.isoMk t.isoBot.symm he
  -- The witness factorization identifies the cocone pair with the image under f.
  have htgt (x : C) : (t.incl.app ⊥).obj (t.isoBot.inv.obj x) = f.obj x :=
    congrArg (fun g : C ⟶ D ↦ g.obj x) t.fac
  let i : S.pt ≅ (f.obj a ⟶[V] f.obj b) :=
    eqToIso (congrArg₂ (fun x y : D ↦ x ⟶[V] y) (htgt a) (htgt b))
  have hcomp : (pairHoms.mapIso e).hom ≫ (S.ι.app ⊥ ≫ i.hom) = f.map a b := by
    rw [← Category.assoc]
    let leg := (pointedTailCocone (B := pairs) (Cocone.mk D t.incl) (i := ⊥) (a₀, b₀)).ι.app
      ((fromBottom J).functor.obj ⊥)
    have hm := mapHom_comp t.fac (congrArg Prod.fst e.hom.map_val)
      (congrArg Prod.snd e.hom.map_val) (congrArg Prod.fst leg.map_val)
      (congrArg Prod.snd leg.map_val) (htgt a).symm (htgt b).symm
    exact (congrArg (fun m ↦ m ≫ i.hom) hm).trans
      ((mapHom_transport f (htgt a).symm (htgt b).symm (htgt a) (htgt b)).trans
        (mapHom_rfl f a b))
  let c : (cofibrations V).TransfiniteCompositionOfShape J (f.map a b) :=
    { F := F
      isoBot := (pairHoms.mapIso e).symm
      isWellOrderContinuous := movingPairContinuous t.F a₀ b₀
      incl := S.ι ≫ (Functor.const J).map i.hom
      isColimit := (movingPairIsColimit t.F a₀ b₀ t.isColimit).ofIsoColimit (Cocone.ext i)
      fac := hcomp
      map_mem := fun j hj ↦ by
        rw [← cofibration_iff]
        change Cofibration ((movingPairDiagram t.F a₀ b₀).map _)
        rw [movingPairDiagram_map]
        exact cofibration_mapHom _ _ _ (h j hj _ _) }
  have : (cofibrations V).IsStableUnderTransfiniteCompositionOfShape J := by
    rw [← trivialFibrations_llp]
    infer_instance
  exact (cofibration_iff _).2 ((cofibrations V).transfiniteCompositionsOfShape_le J _ c.mem)

end MovingPair

variable [ModelCategory V]

private def homwiseCofibrations : MorphismProperty (EnrichedCat.{w,u,w} V) :=
  fun C _ f ↦ ∀ x y : C, cofibrations V (f.map x y)

set_option backward.isDefEq.respectTransparency false in
private def homArrowMap {C D E F : EnrichedCat.{w,u,w} V} {f : C ⟶ D} {g : E ⟶ F}
    (k : Arrow.mk f ⟶ Arrow.mk g) {x y : C} {x' y' : E}
    (hx : k.left.obj x = x') (hy : k.left.obj y = y') :
    Arrow.mk (f.map x y) ⟶ Arrow.mk (g.map x' y') := by
  have ex : k.right.obj (f.obj x) = g.obj x' :=
    (congrArg (fun p : C ⟶ F ↦ p.obj x) k.w).symm.trans (congrArg g.obj hx)
  have ey : k.right.obj (f.obj y) = g.obj y' :=
    (congrArg (fun p : C ⟶ F ↦ p.obj y) k.w).symm.trans (congrArg g.obj hy)
  refine Arrow.homMk (mapHom k.left hx hy) (mapHom k.right ex ey) ?_
  change mapHom k.left hx hy ≫ g.map x' y' = f.map x y ≫ mapHom k.right ex ey
  calc
    _ = mapHom (f ≫ k.right) ex ey := by
      rw [← mapHom_rfl g x' y']
      exact mapHom_comp k.w hx hy rfl rfl ex ey
    _ = _ := by
      rw [← mapHom_rfl f x y]
      exact (mapHom_comp rfl rfl rfl ex ey ex ey).symm

set_option backward.isDefEq.respectTransparency false in
private instance homwiseCofibrations_retracts : (homwiseCofibrations (V := V)).IsStableUnderRetracts where
  of_retract {C D E F} {f g} h hg x y := by
    have ex : h.r.left.obj (h.i.left.obj x) = x :=
      congrArg (fun k : C ⟶ C ↦ k.obj x) h.retract_left
    have ey : h.r.left.obj (h.i.left.obj y) = y :=
      congrArg (fun k : C ⟶ C ↦ k.obj y) h.retract_left
    have hret : RetractArrow (f.map x y) (g.map (h.i.left.obj x) (h.i.left.obj y)) :=
      { i := homArrowMap h.i rfl rfl
        r := homArrowMap h.r ex ey
        retract := by
          apply Arrow.hom_ext
          · rw [Arrow.comp_left, Arrow.id_left]
            change mapHom h.i.left rfl rfl ≫ mapHom h.r.left ex ey = 𝟙 _
            rw [mapHom_comp h.retract_left rfl rfl ex ey rfl rfl, mapHom_rfl]
            rfl
          · rw [Arrow.comp_right, Arrow.id_right]
            change mapHom h.i.right _ _ ≫ mapHom h.r.right _ _ = 𝟙 _
            rw [mapHom_comp h.retract_right _ _ _ _ rfl rfl, mapHom_rfl]
            rfl }
    exact (cofibrations V).of_retract hret (hg _ _)

section Saturation

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

private instance homwiseCofibrations_transfinite :
    (homwiseCofibrations (V := V)).IsStableUnderTransfiniteComposition.{w} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    constructor
    rintro C D f ⟨t⟩ x y
    exact (cofibration_iff _).1 (homCofibration_of_transfiniteComposition
      t.toTransfiniteCompositionOfShape (fun j hj a b ↦ (cofibration_iff _).2 (t.map_mem j hj a b)) x y)

end Saturation

section Attachments

open RelativeWordStages WalkingRightModule

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

variable (allCofibrant : ∀ K : V, IsCofibrant K)
  (productCof : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)

set_option backward.isDefEq.respectTransparency false in
include allCofibrant productCof in
private theorem oldHom_cofibration {X : Type w} {E : EnrichedCategory V X} {a b : X}
    {S T : V} (i : S ⟶ T) [Cofibration i] (h : S ⟶ E.Hom a b) (x y : X) :
    cofibrations V (oldHom i h x y) := by
  let F := diagram (L := letters i h) (representable E x)
  let c := (ev y).mapCocone (colimit.cocone F)
  let t : (cofibrations V).TransfiniteCompositionOfShape ℕ (oldHom i h x y) :=
    { F := F ⋙ ev y
      isoBot := Iso.refl _
      incl := c.ι
      isColimit := isColimitOfPreserves (ev y) (colimit.isColimit F)
      fac := Category.id_comp _
      map_mem := by
        intro n _
        change cofibrations V ((ev y).map (F.map (homOfLE (Nat.le_succ n))))
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (cofibrations V).of_isPushout (homStage_square i h x y n).flip
          ((cofibration_iff _).mp (evalBoundary_cofibration i h allCofibrant productCof x y (n + 1))) }
  let : (cofibrations V).IsStableUnderTransfiniteComposition.{0} := by
    rw [← trivialFibrations_llp]
    infer_instance
  exact (cofibrations V).transfiniteCompositionsOfShape_le ℕ _ t.mem

omit [HasColimitsOfSize.{w,w} V] in
private theorem homwiseCofibrations_adjoining {C D : EnrichedCat.{w,u,w} V}
    {a : empty V ⟶ C} {f : C ⟶ D} {g : point V ⟶ D}
    (sq : IsPushout (addObject V) a g f) : homwiseCofibrations f := by
  let e := (EnrichedCoproducts.adjoiningPushout C a).isoIsPushout _ _ sq
  have he : EnrichedCoproducts.incl C ≫ e.hom = f :=
    IsPushout.inr_isoIsPushout_hom _ _ (EnrichedCoproducts.adjoiningPushout C a) sq
  let E := Arrow.isoMk' (EnrichedCoproducts.incl C) f (Iso.refl _) e
    ((Category.id_comp f).trans he.symm)
  refine (homwiseCofibrations (V := V)).of_retract E.symm.retract ?_
  intro x y
  change cofibrations V (eqToHom (EnrichedCoproducts.hom_same
    (EnrichedCoproducts.adjoiningFamily C) ⟨false⟩ x y).symm)
  exact (cofibrations V).of_isIso _

include allCofibrant productCof in
private theorem homwiseCofibrations_walkingPushout {S T : V} (i : S ⟶ T) [Cofibration i]
    {C D : EnrichedCat.{w,u,w} V} (p : walkingArrow S ⟶ C) {f : C ⟶ D} {g : walkingArrow T ⟶ D}
    (sq : IsPushout (walkingArrowMap i) p g f) : homwiseCofibrations f := by
  let e := (attachment_isPushout i p).isoIsPushout _ _ sq
  have he : attachmentOld i p ≫ e.hom = f :=
    IsPushout.inr_isoIsPushout_hom _ _ (attachment_isPushout i p) sq
  let E := Arrow.isoMk' (attachmentOld i p) f (Iso.refl _) e
    ((Category.id_comp f).trans he.symm)
  refine (homwiseCofibrations (V := V)).of_retract E.symm.retract ?_
  exact fun x y ↦ oldHom_cofibration allCofibrant productCof i (attaching p) x y

variable [IsLocallyPresentable.{w} V] {I : Type w} {A B : I → V} (i : ∀ k, A k ⟶ B k)

include allCofibrant productCof in
private theorem sourceCofibrationGenerators_le_afterCobaseChange
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V) :
    sourceCofibrationGenerators i ≤ afterCobaseChange (homwiseCofibrations (V := V)) := by
  rintro _ _ _ ⟨k⟩ C D p q f sq
  cases k with
  | none => exact homwiseCofibrations_adjoining sq
  | some j =>
    let : Cofibration (i j) := (cofibration_iff _).2
      (hgen ▸ le_weakSaturation (ofHoms i) (i j) ⟨j⟩)
    exact homwiseCofibrations_walkingPushout allCofibrant productCof (i j) p sq

include allCofibrant productCof in
/-- The actual weak saturation of the A.3.2.4 generators consists of maps that
induce a base cofibration on each original enriched Hom object. -/
theorem cofibration_hom_of_weakSaturation
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V)
    {C D : EnrichedCat.{w,u,w} V} {f : C ⟶ D}
    (hf : weakSaturation.{w} (sourceCofibrationGenerators i) f) (x y : C) :
    Cofibration (f.map x y) := by
  have := EnrichedCocompleteness.locallyPresentable (V := V)
  let P := afterCobaseChange (homwiseCofibrations (V := V))
  let : IsWeaklySaturated.{w} P := (isWeaklySaturated_iff_of_hasCoproducts P).2
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact (cofibration_iff _).2
    (afterCobaseChange_le _ f
      (weakSaturation_le (sourceCofibrationGenerators_le_afterCobaseChange allCofibrant productCof i hgen)
        f hf) x y)

include allCofibrant productCof in
/-- HTT Remark A.3.2.5. A cofibration in the A.3.2.4 enriched model is a base
cofibration on the Hom object of every ordered pair of original source objects. -/
theorem cofibration_hom_of_enrichedCofibration [ModelCategory (EnrichedCat.{w,u,w} V)]
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V)
    (hcof : cofibrations (EnrichedCat.{w,u,w} V) =
      weakSaturation.{w} (sourceCofibrationGenerators i))
    {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) [Cofibration f] (x y : C) :
    Cofibration (f.map x y) :=
  cofibration_hom_of_weakSaturation allCofibrant productCof i hgen
    (hcof ▸ mem_cofibrations f) x y

end Attachments

end

end HigherToposTheory.EnrichedModel
