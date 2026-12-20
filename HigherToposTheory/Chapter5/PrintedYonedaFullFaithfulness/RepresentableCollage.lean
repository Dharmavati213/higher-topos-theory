module

import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all LeanFormalizations.Quasicategories.SimplicialEnrichedCollage

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SmallSimplicialCategory.{u}}
  (x : D) (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev pointFunctor := constantLabel C D x

/-- Restrict the first variable of the same two-variable enriched Hom
used by the printed Yoneda map. -/
def covariantHomLabel : EnrichedFunctor SSet.{u} D KanCat.{u} :=
  (SimplicialCategoryProduct.pair
    (constantLabel D (NativeCoherentOpposite.O D) (op x)) (𝟙 D)).comp SSet.{u}
      (coherentTwoVariableHom D hD)

private abbrev constantPoint :=
  EnrichedOver.constant SSet.{u} C (onePointSpace.{u} : KanCat.{u})

private abbrev T := covariantHomLabel x hD
private abbrev F := pointFunctor (C := C) x
private abbrev S := constantPoint (C := C)

/-- The original enriched identity is the arrow from the one-point space
at the new object into the representable's value at its representing object. -/
def covariantHomIdentity : 𝟙_ SSet.{u} ⟶ onePointSpace.{u} ⟶[SSet.{u}] (T x hD).obj x :=
  (eId SSet.{u} x) ≫ (unitNatIso.app (x ⟶[SSet.{u}] x)).hom

set_option backward.isDefEq.respectTransparency false in
private def covariantHomPointing :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (S (C := C)) ((F x).comp SSet.{u} (T x hD)) where
  app _ := covariantHomIdentity x hD
  naturality a b := by
    let e := covariantHomIdentity x hD
    have hm : (F x).map a b ≫ (T x hD).map x x =
        SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} ((T x hD).obj x) := by
      change (SemiCartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u}
        (𝟙 (show ForgetEnrichment SSet.{u} D from x))) ≫ (T x hD).map x x = _
      rw [Category.assoc, eHomEquiv_id, EnrichedFunctor.map_id]
    have hs : (S (C := C)).map a b =
      SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} onePointSpace := by
      change SemiCartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 onePointSpace) = _
      rw [eHomEquiv_id]
    have eLeft (n : SimplexCategoryᵒᵖ) (f : (onePointSpace.{u} ⟶[SSet.{u}] (T x hD).obj x).obj n) :
        (eComp SSet.{u} onePointSpace onePointSpace ((T x hD).obj x)).app n
          ((eId SSet.{u} onePointSpace).app n PUnit.unit, f) = f :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_id_comp SSet.{u} onePointSpace ((T x hD).obj x)) n) f
    have eRight (n : SimplexCategoryᵒᵖ) (f : (onePointSpace.{u} ⟶[SSet.{u}] (T x hD).obj x).obj n) :
        (eComp SSet.{u} onePointSpace ((T x hD).obj x) ((T x hD).obj x)).app n
          (f, (eId SSet.{u} ((T x hD).obj x)).app n PUnit.unit) = f :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_comp_id SSet.{u} onePointSpace ((T x hD).obj x)) n) f
    change _ ≫ ((S (C := C)).map a b ⊗ₘ e) ≫
      eComp SSet.{u} onePointSpace onePointSpace ((T x hD).obj x) =
        (e ⊗ₘ ((F x).map a b ≫ (T x hD).map x x)) ≫
          eComp SSet.{u} onePointSpace ((T x hD).obj x) ((T x hD).obj x)
    rw [hm, hs]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    change (eComp SSet.{u} onePointSpace onePointSpace ((T x hD).obj x)).app n
       ((eId SSet.{u} onePointSpace).app n PUnit.unit, e.app n PUnit.unit) =
      (eComp SSet.{u} onePointSpace ((T x hD).obj x) ((T x hD).obj x)).app n
       (e.app n PUnit.unit, (eId SSet.{u} ((T x hD).obj x)).app n PUnit.unit)
    rw [eLeft, eRight]

/-- Extend the representable label across the collage by the one-point space
and its specified original identity. -/
def covariantHomCollageLabel :
    EnrichedFunctor SSet.{u} (simplicialCollage (F (C := C) x)) KanCat.{u} :=
  SimplicialEnrichedCollage.desc (F x) S (T x hD) (covariantHomPointing x hD)

theorem covariantHomCollageLabel_source :
    (SimplicialEnrichedCollage.sourceInclusion (F (C := C) x)).comp SSet.{u}
      (covariantHomCollageLabel x hD) = S :=
  SimplicialEnrichedCollage.sourceInclusion_comp_desc _ _ _ _

theorem covariantHomCollageLabel_target :
    (SimplicialEnrichedCollage.targetInclusion (F (C := C) x)).comp SSet.{u}
      (covariantHomCollageLabel x hD) = T x hD :=
  SimplicialEnrichedCollage.targetInclusion_comp_desc _ _ _ _

theorem covariantHomCollageLabel_edge (a : C) :
    SimplicialEnrichedCollage.mixedEdge (F x) a ≫ (covariantHomCollageLabel x hD).map
      (SimplicialEnrichedCollage.source (F x) a) (SimplicialEnrichedCollage.target (F x) x) =
        covariantHomIdentity x hD :=
  SimplicialEnrichedCollage.mixedEdge_desc _ _ _ _ a

set_option backward.isDefEq.respectTransparency false in
/-- On every simplex of a mixed Hom, the extension sends an arrow to its
actual action on the original identity. -/
theorem covariantHomCollageLabel_mixed (a : C) (y : D) :
    (covariantHomCollageLabel x hD).map
      (SimplicialEnrichedCollage.source (F x) a) (SimplicialEnrichedCollage.target (F x) y) =
        (unitNatIso (C := SSet.{u})).hom.app (x ⟶[SSet.{u}] y) := by
  let X := x ⟶[SSet.{u}] x
  let Y := x ⟶[SSet.{u}] y
  let m : Y ⟶ (ihom X).obj Y := (T x hD).map x y
  let p := (unitNatIso (C := SSet.{u})).hom
  change (λ_ Y).inv ≫ ((eId SSet.{u} x ≫ p.app X) ⊗ₘ m) ≫
    eComp SSet.{u} onePointSpace ((T x hD).obj x) ((T x hD).obj y) = p.app Y
  rw [RelativeNerve.kanComposition]
  change (λ_ Y).inv ≫ ((eId SSet.{u} x ≫ p.app X) ⊗ₘ m) ≫
    MonoidalClosed.comp (𝟙_ SSet.{u}) X Y = p.app Y
  have h := unitNatIso_action Y X
  change (ihom.ev X).app Y ≫ p.app Y =
    p.app X ▷ ((ihom X).obj Y) ≫ MonoidalClosed.comp (𝟙_ SSet.{u}) X Y at h
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  have hp := congrArg (fun k : X ⊗ (ihom X).obj Y ⟶ (ihom (𝟙_ SSet.{u})).obj Y ↦
    k.app n (idAt x n, m.app n f)) h
  change (p.app Y).app n (((ihom.ev X).app Y).app n (idAt x n, m.app n f)) =
    (MonoidalClosed.comp (𝟙_ SSet.{u}) X Y).app n
      ((p.app X).app n (idAt x n), m.app n f) at hp
  change (MonoidalClosed.comp (𝟙_ SSet.{u}) X Y).app n
     ((p.app X).app n (idAt x n), m.app n f) = _
  rw [← hp]
  congr 1
  let q := (SimplicialCategoryProduct.pair
    (constantLabel D (NativeCoherentOpposite.O D) (op x)) (𝟙 D)).map x y
  change ((ihom.ev X).app Y).app n
    (idAt x n, (MonoidalClosed.curry (homAction (B := D) (op x, x) (op x, y))).app n (q.app n f)) = f
  rw [eval_curry]
  change cmp (x := x) (y := x) (z := y) (idAt x n)
    (cmp (x := x) (y := x) (z := y) (idAt x n) f) = f
  rw [id_cmp, id_cmp]

set_option backward.isDefEq.respectTransparency false in
instance covariantHomCollageLabel_mixed_isIso (a : C) (y : D) :
    IsIso ((covariantHomCollageLabel x hD).map
      (SimplicialEnrichedCollage.source (F x) a) (SimplicialEnrichedCollage.target (F x) y)) := by
  rw [covariantHomCollageLabel_mixed]
  infer_instance

end
end HigherToposTheory
