module

public import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence
public import HigherToposTheory.Chapter4.CofinalPointedColimits
public import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.CofinalNerve
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.FatOvercategory
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.ShrinkYoneda
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.Tactic.TFAE

/-!
# Cofinality and colimit restriction

[HTT Proposition 4.1.1.8, pp. 226–227](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=244)
uses a universe that contains the quasicategory of spaces parametrizing the
small indexing simplicial sets.
The reverse implication tests representable diagrams after replacing the target
by the opposite of a locally Kan coherent nerve. The total pointed pullbacks of
those diagrams compare with the actual vertex undercategories in Quillen's
Theorem A.
-/

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory
noncomputable section

/-! ### Changing the simplicial universe -/

private abbrev CofinalLift : SSet.{u} ⥤ SSet.{max u v} := SSet.uliftFunctor.{v, u}

local instance : PreservesColimitsOfSize.{u, u} (CofinalLift.{u,v}) := by
  unfold CofinalLift SSet.uliftFunctor
  infer_instance

local instance : PreservesColimitsOfSize.{0, 0} (CofinalLift.{u,v}) := by
  unfold CofinalLift SSet.uliftFunctor
  infer_instance

private def cofinalLiftBoundaryIso (n : ℕ) :
    CofinalLift.{u,v}.obj (boundary n : (Δ[n] : SSet.{u}).Subcomplex) ≅
      (boundary n : (Δ[n] : SSet.{max u v}).Subcomplex) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem cofinalLift_hasLiftingProperty_iff {A B X Y : SSet.{u}}
    (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (CofinalLift.{u,v}.map i) (CofinalLift.{u,v}.map p) ↔
      HasLiftingProperty i p := by
  let L := CofinalLift.{u,v}
  let ff := fullyFaithfulSSetULift.{u,v}
  constructor
  · intro H
    refine ⟨fun {f g} sq ↦ ?_⟩
    have up : CommSq (L.map f) (L.map i) (L.map p) (L.map g) := ⟨by
      rw [← L.map_comp, ← L.map_comp, sq.w]⟩
    obtain ⟨l⟩ := (H.sq_hasLift up).exists_lift
    refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ?_, ?_⟩
    · apply ff.map_injective
      rw [L.map_comp, ff.map_preimage, l.fac_left]
    · apply ff.map_injective
      rw [L.map_comp, ff.map_preimage, l.fac_right]
  · intro H
    refine ⟨fun {f g} sq ↦ ?_⟩
    have down : CommSq (ff.preimage f) i p (ff.preimage g) := ⟨by
      apply ff.map_injective
      rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, sq.w]⟩
    obtain ⟨l⟩ := (H.sq_hasLift down).exists_lift
    refine CommSq.HasLift.mk' ⟨L.map l.l, ?_, ?_⟩
    · rw [← L.map_comp, l.fac_left, ff.map_preimage]
    · rw [← L.map_comp, l.fac_right, ff.map_preimage]

private theorem trivialKanFibrations_cofinalLift_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    trivialKanFibrations (CofinalLift.{u,v}.map p) ↔ trivialKanFibrations p := by
  rw [trivialKanFibrations_iff, trivialKanFibrations_iff]
  refine forall_congr' fun n ↦ ?_
  let j := (boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι
  let e : Arrow.mk (CofinalLift.{u,v}.map j) ≅ Arrow.mk (boundary n).ι :=
    Arrow.isoMk (cofinalLiftBoundaryIso n) (uliftStdIso ⦋n⦌) (by rfl)
  exact (HasLiftingProperty.iff_of_arrow_iso_left e _).symm.trans
    (cofinalLift_hasLiftingProperty_iff j p)

private theorem rightHornInclusions_cofinalLift :
    rightHornInclusions.{u} ≤ rightAnodyneExtensions.{max u v}.inverseImage (CofinalLift.{u,v}) := by
  rintro _ _ _ @⟨n, i, hi⟩
  let j := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk (CofinalLift.{u,v}.map j) ≅ Arrow.mk Λ[n + 1, i].ι :=
    Arrow.isoMk (uliftHornIso (n + 1) i) (uliftStdIso ⦋n + 1⦌)
      (uliftHornIso_ι (n + 1) i).symm
  change rightAnodyneExtensions (CofinalLift.{u,v}.map j)
  change rightFibrations.llp (CofinalLift.{u,v}.map j)
  exact (rightFibrations.llp.arrow_mk_iso_iff e).2
    (le_llp_rlp rightHornInclusions _ (rightHornInclusions.intro i hi))

private theorem rightAnodyneExtensions_cofinalLift {X Y : SSet.{u}} {i : X ⟶ Y}
    (h : rightAnodyneExtensions i) : rightAnodyneExtensions (CofinalLift.{u,v}.map i) := by
  let L := CofinalLift.{u,v}
  let W := rightFibrations.{max u v}.llp
  let P := W.inverseImage L
  have : HasSmallObjectArgument.{u} rightHornInclusions.{u} := by
    let J := SSet.modelCategoryQuillen.J.{u}
    have hsub : rightHornInclusions.{u} ≤ J := by
      rintro _ _ _ @⟨n, i, hi⟩
      exact SSet.modelCategoryQuillen.horn_ι_mem_J _ i
    let f : rightHornInclusions.{u}.toSet → J.toSet := fun a ↦ ⟨a.val, hsub _ a.property⟩
    let : IsSmall.{u} rightHornInclusions.{u} :=
      ⟨small_of_injective (f := f) (fun x y hxy ↦ Subtype.ext (congrArg (fun a : J.toSet ↦ a.val) hxy))⟩
    exact hasSmallObjectArgument_of_finite_domains _ (by rintro _ _ _ @⟨n, i, hi⟩; infer_instance)
  let O := rightHornInclusions.{u}.smallObjectκ.ord.ToType
  have hp : rightHornInclusions.{u} ≤ P := rightHornInclusions_cofinalLift
  let : PreservesWellOrderContinuousOfShape O L := ⟨fun _ _ ↦ inferInstance⟩
  let : P.IsStableUnderCobaseChange := ⟨fun sq hi ↦ W.of_isPushout (sq.map L) hi⟩
  let : IsStableUnderCoproducts.{u} P := ⟨fun J ↦ ⟨fun d e c d' hc hd f hf phi w ↦
    IsStableUnderColimitsOfShape.condition (W := W) (d ⋙ L) (e ⋙ L)
      (L.mapCocone c) (L.mapCocone d') (isColimitOfPreserves L hc) (isColimitOfPreserves L hd)
      (Functor.whiskerRight f L) hf (L.map phi)
      (fun j ↦ by
        change L.map (c.ι.app j) ≫ L.map phi = L.map (f.app j) ≫ L.map (d'.ι.app j)
        rw [← L.map_comp, ← L.map_comp, w j])⟩⟩
  let : P.IsStableUnderTransfiniteCompositionOfShape O := ⟨fun _ _ f hf ↦
    W.transfiniteCompositionsOfShape_le O _ (transfiniteCompositionsOfShape_map_of_preserves O L f hf)⟩
  change rightHornInclusions.{u}.rlp.llp i at h
  rw [llp_rlp_of_hasSmallObjectArgument'] at h
  change P i
  have hcell : (coproducts.{u} rightHornInclusions.{u}).pushouts ≤ P :=
    pushouts_le_iff.mpr (coproducts_le_iff.mpr hp)
  exact (retracts_le_iff.mpr ((transfiniteCompositionsOfShape_monotone O hcell).trans
        (P.transfiniteCompositionsOfShape_le O))) _ h

/-- Cofinality is invariant under the degreewise lift of the indexing map. -/
public theorem isCofinal_cofinalLift_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsCofinal ((SSet.uliftFunctor.{v, u}).map f) ↔ IsCofinal f := by
  let L := CofinalLift.{u,v}
  let F := factorizationData rightAnodyneExtensions rightFibrations f
  have hi : IsRightAnodyne F.i := (isRightAnodyne_iff_rightAnodyneExtensions _).2 F.hi
  have hi' : IsRightAnodyne (L.map F.i) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyneExtensions_cofinalLift F.hi)
  have hp := (isRightFibration_iff_rightFibrations _).2 F.hp
  have hp' := (isRightFibration_iff_rightFibrations _).2 (rightFibrations_ulift.{u,v} F.hp)
  rw [← F.fac, L.map_comp, isCofinal_comp_iff_of_isRightAnodyne hi',
    isCofinal_comp_iff_of_isRightAnodyne hi,
    isCofinal_iff_trivialKanFibrations_of_isRightFibration hp',
    isCofinal_iff_trivialKanFibrations_of_isRightFibration hp]
  exact trivialKanFibrations_cofinalLift_iff F.p

/-! ### Classifying the vertex slices of a coherent nerve -/

/-- Unstraightening along a composite agrees with unstraightening after the corresponding restriction. -/
private def coherentUnstraighteningTargetChange {S : SSet.{u}}
    {B D : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) :
    coherentUnstraighteningFunctor (φ ≫ i) ≅
      SimplicialPresheafDiagram.restrict i ⋙ coherentUnstraighteningFunctor φ :=
  Adjunction.rightAdjointUniq
    ((coherentStraighteningAdjunction (φ ≫ i)).ofNatIsoLeft (coherentStraighteningTargetChange φ i))
    ((coherentStraighteningAdjunction φ).comp (SimplicialPresheafDiagram.extendAdjunction i))

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

set_option backward.isDefEq.respectTransparency false in
/-- A Kan-valued simplicial presheaf defines a simplicial functor to opposite Kan spaces. -/
private def kanPresheafToOpposite {C : Type v} [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} Cᵒᵖ SSet.{u}) (hF : ∀ x, (F.obj x).KanComplex) :
    EnrichedFunctor SSet.{u} C KanCat.{u}ᵒᵖ where
  obj x := op ⟨F.obj (op x), hF (op x)⟩
  map x y := F.map (op y) (op x)
  map_id x := F.map_id (op x)
  map_comp x y z := by
    let X := F.obj (op x)
    let Y := F.obj (op y)
    let Z := F.obj (op z)
    let f : (x ⟶[SSet.{u}] y) ⟶ ((ihom Y).obj X) := F.map (op y) (op x)
    let g : (y ⟶[SSet.{u}] z) ⟶ ((ihom Z).obj Y) := F.map (op z) (op y)
    rw [eComp_op_eq]
    with_unfolding_all change eComp SSet.{u} x y z ≫ F.map (op z) (op x) =
      (f ⊗ₘ g) ≫ (β_ _ _).hom ≫ eComp SSet.{u} Z Y X
    have h : ((β_ _ _).hom ≫ eComp SSet.{u} x y z) ≫ F.map (op z) (op x) =
        (g ⊗ₘ f) ≫ eComp SSet.{u} Z Y X := F.map_comp (op z) (op y) (op x)
    rw [braiding_naturality_assoc, ← h]
    simp only [Category.assoc, SymmetricCategory.symmetry_assoc]

private abbrev forgetUnitHom (X : SSet.{u}) : (ihom (𝟙_ SSet.{u})).obj X ⟶ X :=
  (MonoidalClosed.unitNatIso.app X).inv

private theorem forgetUnitHom_eq (X : SSet.{u}) :
    forgetUnitHom X = (λ_ ((ihom (𝟙_ SSet.{u})).obj X)).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app X :=
  conjugateEquiv_adjunction_id (ihom.adjunction (𝟙_ SSet.{u})) (leftUnitorNatIso SSet.{u}).inv X

private theorem forgetUnitHom_compTranspose (X Y : SSet.{u}) :
    MonoidalClosed.comp (𝟙_ SSet.{u}) Y X ≫ forgetUnitHom X =
      forgetUnitHom Y ▷ (ihom Y).obj X ≫ (ihom.ev Y).app X := by
  let U := 𝟙_ SSet.{u}
  let e := MonoidalClosed.comp U Y X
  have h₁ : e ≫ (λ_ ((ihom U).obj X)).inv = (λ_ _).inv ≫ U ◁ e :=
    (leftUnitor_inv_naturality e).symm
  calc
    e ≫ forgetUnitHom X = (e ≫ (λ_ ((ihom U).obj X)).inv) ≫ (ihom.ev U).app X := by
      rw [forgetUnitHom_eq, Category.assoc]
    _ = (λ_ _).inv ≫ MonoidalClosed.uncurry e := by
      rw [h₁, Category.assoc]
      rfl
    _ = forgetUnitHom Y ▷ (ihom Y).obj X ≫ (ihom.ev Y).app X := by
      dsimp only [e]
      rw [MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
        forgetUnitHom_eq]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨y, f⟩
      rfl

private theorem forgetUnitHom_action {A X Y : SSet.{u}} (g : A ⟶ (ihom Y).obj X) :
    g ▷ (ihom (𝟙_ SSet.{u})).obj Y ≫ (β_ _ _).hom ≫
        MonoidalClosed.comp (𝟙_ SSet.{u}) Y X ≫ forgetUnitHom X =
      A ◁ forgetUnitHom Y ≫ (β_ A Y).hom ≫ MonoidalClosed.uncurry g := by
  rw [forgetUnitHom_compTranspose, ← tensorHom_id, braiding_naturality_assoc,
    ← tensorHom_id]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rw [MonoidalClosed.uncurry_eq, ← id_tensorHom, braiding_naturality_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

private instance liftedObjectsEnrichment (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedCategory SSet.{u} (ULift.{w} C) where
  Hom x y := x.down ⟶[SSet.{u}] y.down
  id x := eId SSet.{u} x.down
  comp x y z := eComp SSet.{u} x.down y.down z.down
  id_comp x y := e_id_comp SSet.{u} x.down y.down
  comp_id x y := e_comp_id SSet.{u} x.down y.down
  assoc w x y z := e_assoc SSet.{u} w.down x.down y.down z.down

private def nativeObjectDown (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u} (ULift.{w} C) C where
  obj := ULift.down
  map _ _ := 𝟙 _
  map_id x := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.down y.down z.down ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.down y.down z.down
    simp

private abbrev liftedEnrichedBase (B : SmallSimplicialCategory.{u}) :=
  simplicialEnrichmentULift.{u, u+1} (ULift.{u+1} B)

private abbrev originalRep (B : SmallSimplicialCategory.{u}) (a : B) :=
  (coherentRepresentableDiagram a).presheaf

/-- The lifted Kan-valued Yoneda label, retaining the original forward Hom action. -/
private def liftedYonedaLabel {B : SmallSimplicialCategory.{u}}
    (a : B) (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    liftedEnrichedBase B ⟶ coherentOppositeSpaces.{u} := by
  let F : EnrichedFunctor SSet.{u} (ULift.{u+1} B) KanCat.{u}ᵒᵖ :=
    (nativeObjectDown B).comp SSet.{u}
      (kanPresheafToOpposite (originalRep B a) (fun x ↦ hKan x.unop))
  change EnrichedFunctor SSet.{u+1}
    (TransportEnrichment (SSet.uliftFunctor.{u+1, u}) (ULift.{u+1} B))
    (TransportEnrichment (SSet.uliftFunctor.{u+1, u}) KanCat.{u}ᵒᵖ)
  exact enrichedFunctorTransport (SSet.uliftFunctor.{u+1, u}) F

set_option backward.isDefEq.respectTransparency false in
private theorem liftedYonedaLabel_map {B : SmallSimplicialCategory.{u}}
    (a : B) (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) (x y : liftedEnrichedBase B) :
    (liftedYonedaLabel a hKan).map x y =
      (SSet.uliftFunctor.{u+1, u}).map ((originalRep B a).map (op (show ULift.{u+1} B from y).down)
        (op (show ULift.{u+1} B from x).down)) := by
  let f := (originalRep B a).map (op (show ULift.{u+1} B from y).down)
    (op (show ULift.{u+1} B from x).down)
  change (SSet.uliftFunctor.{u+1, u}).map (𝟙 _ ≫ f) = (SSet.uliftFunctor.{u+1, u}).map f
  rw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedForgetUnitHom_action {A X Y : SSet.{u}} (g : A ⟶ (ihom Y).obj X) :
    let L := SSet.uliftFunctor.{u+1, u}
    let U := 𝟙_ SSet.{u}
    L.map g ▷ L.obj ((ihom U).obj Y) ≫
      Functor.LaxMonoidal.μ L _ _ ≫
      L.map ((β_ _ _).hom ≫ MonoidalClosed.comp U Y X) ≫ L.map (forgetUnitHom X) =
      L.obj A ◁ L.map (forgetUnitHom Y) ≫
        Functor.LaxMonoidal.μ L A Y ≫ L.map ((β_ A Y).hom ≫ MonoidalClosed.uncurry g) := by
  dsimp only
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
  simp only [← Functor.map_comp, Category.assoc, forgetUnitHom_action]

set_option backward.isDefEq.respectTransparency false in
private theorem representable_action {B : SmallSimplicialCategory.{u}} (a x y : B) :
    (coherentRepresentableDiagram a).presheaf.action x y = eComp SSet.{u} x y a := by
  change (enrichedHomPresheaf (𝟙 B) a).action x y = _
  rw [enrichedHomPresheaf_action]
  change 𝟙 _ ▷ _ ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

private abbrev liftedObject {B : SmallSimplicialCategory.{u}} (a : B) : liftedEnrichedBase B :=
  (ULift.up a : ULift.{u+1} B)

set_option backward.isDefEq.respectTransparency false in
private def liftedYonedaValueIso {B : SmallSimplicialCategory.{u}} (a : B)
    (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) (x : liftedEnrichedBase B) :
    ((SimplicialPresheafDiagram.restrict (liftedYonedaLabel a hKan)).obj
      (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u})).presheaf.value x ≅
    (coherentRepresentableDiagram (liftedObject a)).presheaf.value x :=
  SimplicialPresheafDiagram.restrictValueIso _ _ x ≪≫
    coherentPointedRepresentableValueIso ((liftedYonedaLabel a hKan).obj x)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedYonedaValueIso_action {B : SmallSimplicialCategory.{u}} (a : B)
    (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) (x y : liftedEnrichedBase B) :
    let i := liftedYonedaLabel a hKan
    let P := coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}
    let Q := coherentRepresentableDiagram (liftedObject a)
    ((SimplicialPresheafDiagram.restrict i).obj P).presheaf.action x y ≫
      (liftedYonedaValueIso a hKan x).hom =
      (x ⟶[SSet.{u+1}] y) ◁ (liftedYonedaValueIso a hKan y).hom ≫ Q.presheaf.action x y := by
  dsimp only
  let i := liftedYonedaLabel a hKan
  let P := coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}
  let q : liftedEnrichedBase B := liftedObject a
  let Q := coherentRepresentableDiagram q
  let m := liftedYonedaValueIso a hKan
  change ((SimplicialPresheafDiagram.restrict i).obj P).presheaf.action x y ≫ (m x).hom =
      (x ⟶[SSet.{u+1}] y) ◁ (m y).hom ≫ Q.presheaf.action x y
  have hR : ((SimplicialPresheafDiagram.restrict i).obj P).presheaf.action x y =
      i.map x y ▷ P.presheaf.value (i.obj y) ≫ P.presheaf.action (i.obj x) (i.obj y) := by
    have h := SimplicialPresheafDiagram.restrictValueIso_action i P x y
    simp only [SimplicialPresheafDiagram.restrictValueIso, Iso.refl_hom, Category.comp_id,
      tensorHom_id] at h
    with_unfolding_all exact h
  rw [hR, Category.assoc]
  change i.map x y ▷ P.presheaf.value (i.obj y) ≫ P.presheaf.action (i.obj x) (i.obj y) ≫ (m x).hom =
      (x ⟶[SSet.{u+1}] y) ◁ (m y).hom ≫ Q.presheaf.action x y
  have hP : P.presheaf.action (i.obj x) (i.obj y) =
      eComp SSet.{u+1} (i.obj x) (i.obj y) coherentOppositeSpacesPoint.{u} :=
    representable_action _ _ _
  have hQ : Q.presheaf.action x y = eComp SSet.{u+1} x y q := representable_action _ _ _
  rw [hP, hQ, liftedYonedaLabel_map]
  let x₀ : B := (show ULift.{u+1} B from x).down
  let y₀ : B := (show ULift.{u+1} B from y).down
  let f : (x₀ ⟶[SSet.{u}] y₀) ⟶ (ihom (y₀ ⟶[SSet.{u}] a)).obj (x₀ ⟶[SSet.{u}] a) :=
    (originalRep B a).map (op y₀) (op x₀)
  have hf : (β_ (x₀ ⟶[SSet.{u}] y₀) (y₀ ⟶[SSet.{u}] a)).hom ≫ MonoidalClosed.uncurry f =
      eComp SSet.{u} x₀ y₀ a := representable_action _ _ _
  have h := liftedForgetUnitHom_action f
  dsimp only at h
  rw [hf] at h
  with_unfolding_all exact h

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the pointed representable along the Yoneda label gives the original
representable with its actual simplicial composition action. -/
private def liftedYonedaRepresentableIso {B : SmallSimplicialCategory.{u}} (a : B)
    (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    (SimplicialPresheafDiagram.restrict (liftedYonedaLabel a hKan)).obj
      (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}) ≅
    coherentRepresentableDiagram (liftedObject a) := by
  let i := liftedYonedaLabel a hKan
  let P := (SimplicialPresheafDiagram.restrict i).obj
    (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u})
  let Q := coherentRepresentableDiagram (liftedObject a)
  let m := liftedYonedaValueIso a hKan
  have hm := liftedYonedaValueIso_action a hKan
  have hi (x y : liftedEnrichedBase B) : Q.presheaf.action x y ≫ (m x).inv =
      (x ⟶[SSet.{u+1}] y) ◁ (m y).inv ≫ P.presheaf.action x y := by
    apply (cancel_mono (m x).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hm x y,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  refine
    { hom := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (m x).hom) hm
      inv := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (m x).inv) hi
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply SimplicialPresheafDiagram.hom_ext
    intro x
    simp only [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue (.ofAction (fun x ↦ (m x).hom) hm) x ≫
      SimplicialPresheaf.Transformation.mapValue (.ofAction (fun x ↦ (m x).inv) hi) x = 𝟙 _
    simp only [SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.hom_inv_id]
  · apply SimplicialPresheafDiagram.hom_ext
    intro x
    simp only [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue (.ofAction (fun x ↦ (m x).inv) hi) x ≫
      SimplicialPresheaf.Transformation.mapValue (.ofAction (fun x ↦ (m x).hom) hm) x = 𝟙 _
    simp only [SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.inv_hom_id]

private abbrev liftedEnrichedNerve (B : SmallSimplicialCategory.{u}) :=
  simplicialNerveFunctor.obj (liftedEnrichedBase B)

private abbrev oppositeSpacesNerveIso :
    simplicialNerveFunctor.obj coherentOppositeSpaces.{u} ≅ spaces.{u}.op :=
  simplicialNerveEnrichmentULiftIso.{u, u+1} KanCat.{u}ᵒᵖ ≪≫
    (simplicialNerveOppositeIso KanCat.{u}).symm

private abbrev rightYonedaNerve {B : SmallSimplicialCategory.{u}} (a : B)
    (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    liftedEnrichedNerve B ⟶ spaces.{u}.op :=
  simplicialNerveFunctor.map (liftedYonedaLabel a hKan) ≫ oppositeSpacesNerveIso.hom

private abbrev epsilon (B : SmallSimplicialCategory.{u}) :=
  (coherentRealizationAdjunction.{u}).counit.app B

set_option backward.isDefEq.respectTransparency false in
private theorem rightYonedaNerve_coherentLabel {B : SmallSimplicialCategory.{u}} (a : B)
    (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    coherentOppositeSpacesLabel (rightYonedaNerve a hKan) =
      epsilon (liftedEnrichedBase B) ≫ liftedYonedaLabel a hKan := by
  let i := liftedYonedaLabel a hKan
  let B' := liftedEnrichedBase B
  let A := coherentRealizationAdjunction.{u+1}
  have h : rightYonedaNerve a hKan ≫ (simplicialNerveOppositeIso KanCat.{u}).hom ≫
      (simplicialNerveEnrichmentULiftIso.{u, u+1} KanCat.{u}ᵒᵖ).inv = simplicialNerveFunctor.map i := by
    simp only [rightYonedaNerve, oppositeSpacesNerveIso, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  rw [coherentOppositeSpacesLabel, h, ← Category.id_comp (simplicialNerveFunctor.map i),
    A.homEquiv_naturality_right_symm, A.homEquiv_counit, coherentRealization.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private def counitRepresentableSliceIso {D : SmallSimplicialCategory.{u}} (a : D) :
    coherentRepresentableUnstraightening (epsilon D) a ≅
      Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) := by
  let S := simplicialNerveFunctor.obj D
  let A := coherentRealizationAdjunction.{u}
  let o := Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
  have hε : (A.homEquiv S D) (epsilon D) = 𝟙 S := by
    apply (A.homEquiv S D).symm.injective
    rw [Equiv.symm_apply_apply, A.homEquiv_counit, coherentRealization.map_id, Category.id_comp]
  refine coherentRepresentableUnstraighteningIso (epsilon D) a ≪≫ ?_
  change (Over.pullback ((A.homEquiv S D) (epsilon D))).obj o ≅ o
  rw [hε]
  exact (Over.pullbackId (X := S)).app o

set_option backward.isDefEq.respectTransparency false in
private def rightYonedaSliceIso {B : SmallSimplicialCategory.{u}} (a : B)
    (hKan : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex) :
    Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (liftedObject a))) ≅
      Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) (rightYonedaNerve a hKan)) := by
  let B' := liftedEnrichedBase B
  let i := liftedYonedaLabel a hKan
  let P := coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}
  let a' := liftedObject a
  let c := rightYonedaNerve a hKan
  refine (counitRepresentableSliceIso a').symm ≪≫
    (coherentUnstraighteningFunctor (epsilon B')).mapIso (liftedYonedaRepresentableIso a hKan).symm ≪≫
    ((coherentUnstraighteningTargetChange (epsilon B') i).app P).symm ≪≫ ?_
  refine eqToIso ?_ ≪≫ coherentPointedRightUnstraighteningIso c
  change (coherentUnstraighteningFunctor (epsilon B' ≫ i)).obj P =
    (coherentUnstraighteningFunctor (coherentOppositeSpacesLabel c)).obj P
  rw [rightYonedaNerve_coherentLabel]

private theorem oppositePointEq {S : SSet.{u}} (d : S _⦋0⦌) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const d : Δ[0] ⟶ S) =
      SSet.const (SSet.opObjEquiv.symm d) := by
  rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]

private def reverseVertexOvercategory {S : SSet.{u}} (d : S _⦋0⦌) :
    (simplicialOvercategory (SSet.const d : Δ[0] ⟶ S)).op ≅
      simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm d) : Δ[0] ⟶ S.op) :=
  simplicialOvercategoryOpIso _ ≪≫
    simplicialUndercategoryIsoOfIso (stdSimplex.opIso ⦋0⦌).symm _ ≪≫
    eqToIso (congrArg simplicialUndercategory (oppositePointEq d))

set_option backward.isDefEq.respectTransparency false in
private theorem reverseVertexOvercategory_projection {S : SSet.{u}} (d : S _⦋0⦌) :
    (reverseVertexOvercategory d).hom ≫
      simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm d) : Δ[0] ⟶ S.op) =
      SSet.opFunctor.map (simplicialOvercategoryProjection (SSet.const d : Δ[0] ⟶ S)) := by
  let p := (SSet.const d : Δ[0] ⟶ S)
  let e := (stdSimplex.opIso.{u} ⦋0⦌).symm
  have h₂ : eqToHom (congrArg simplicialUndercategory (oppositePointEq d)) ≫
      simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm d) : Δ[0] ⟶ S.op) =
      simplicialUndercategoryProjection (e.hom ≫ SSet.opFunctor.map p) := by
    have aux {f g : Δ[0] ⟶ S.op} (he : f = g) :
        eqToHom (congrArg simplicialUndercategory he) ≫ simplicialUndercategoryProjection g =
          simplicialUndercategoryProjection f := by subst g; simp
    exact aux (oppositePointEq d)
  simp only [reverseVertexOvercategory, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [h₂, simplicialUndercategoryIsoOfIso_projection]
  exact simplicialOvercategoryOpIso_projection p

set_option backward.isDefEq.respectTransparency false in
private def reverseRightPointedPullback {S : SSet.{u+1}} (d : S _⦋0⦌)
    (b : S ⟶ spaces.{u}.op) (r :
      Over.mk (simplicialOvercategoryProjection (SSet.const d : Δ[0] ⟶ S)) ≅
      Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b)) :
    Over.mk (simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm d) : Δ[0] ⟶ S.op)) ≅
      Over.mk (pullback.snd pointedSpacesProjection
        (SSet.opFunctor.map b ≫ SSet.opFunctorCompOpFunctorIso.hom.app _)) := by
  let O := SSet.opFunctor.{u+1}
  let p := pointedSpacesProjection.{u}
  let w := simplicialOvercategoryProjection (SSet.const d : Δ[0] ⟶ S)
  let w' := simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm d) : Δ[0] ⟶ S.op)
  let I := SSet.opFunctorCompOpFunctorIso.{u+1}
  let b' := O.map b ≫ I.hom.app spaces.{u}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let h : IsPullback (O.map (pullback.fst (O.map p) b) ≫ I.hom.app _) (O.map (pullback.snd (O.map p) b)) p b' :=
    (O.map_isPullback (IsPullback.of_hasPullback (O.map p) b)).of_iso
      (Iso.refl _) (I.app _) (Iso.refl _) (I.app _) (Category.id_comp _).symm (by simp)
      (I.hom.naturality p) (Category.id_comp _).symm
  let a := reverseVertexOvercategory d
  let j := O.mapIso ((Over.forget S).mapIso r)
  refine Over.isoMk (a.symm ≪≫ j ≪≫ h.isoPullback) ?_
  change a.inv ≫ j.hom ≫ h.isoPullback.hom ≫ pullback.snd p b' = w'
  rw [h.isoPullback_hom_snd]
  change a.inv ≫ O.map r.hom.left ≫ O.map (pullback.snd (O.map p) b) = w'
  have hw : r.hom.left ≫ pullback.snd (O.map p) b = w := r.hom.w
  rw [← O.map_comp, hw]
  exact ((a.inv_comp_eq).2 (reverseVertexOvercategory_projection d).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem leftYonedaSliceClassified (B : SmallSimplicialCategory.{u})
    [(liftedEnrichedNerve B).op.Quasicategory]
    (hKan : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    (d : (liftedEnrichedNerve B).op _⦋0⦌) :
    ∃ b : (liftedEnrichedNerve B).op ⟶ spaces.{u},
      LeftFibrationCovariantZigzag
        (Over.mk (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ (liftedEnrichedNerve B).op)))
        (Over.mk (pullback.snd pointedSpacesProjection b)) := by
  let T := liftedEnrichedNerve B
  let a' := coherentNerveVertexEquiv (liftedEnrichedBase B) (SSet.opObjEquiv d)
  let a : B := (show ULift.{u+1} B from a').down
  let d₀ := (coherentNerveVertexEquiv (liftedEnrichedBase B)).symm (liftedObject a)
  have hd : SSet.opObjEquiv.symm d₀ = d := by
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (coherentNerveVertexEquiv (liftedEnrichedBase B)).symm_apply_apply (SSet.opObjEquiv d)
  let c := rightYonedaNerve a (fun x ↦ hKan x a)
  let b := SSet.opFunctor.map c ≫ SSet.opFunctorCompOpFunctorIso.hom.app spaces.{u}
  let r := reverseRightPointedPullback d₀ c (rightYonedaSliceIso a (fun x ↦ hKan x a))
  have R : Over.mk (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ T.op)) ≅
      Over.mk (pullback.snd pointedSpacesProjection b) := by rw [← hd]; exact r
  have hl := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ T.op))
  have hr : leftFibrations (pullback.snd pointedSpacesProjection b) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have : IsIso R.hom.left := ((Over.forget T.op).mapIso R).isIso_hom
  refine ⟨b, Relation.EqvGen.rel _ _ ⟨hl, hr, R.hom, ?_⟩⟩
  exact covariantHEquivalences_of_rlp_monomorphisms R.hom (MorphismProperty.rlp_of_isIso _ _)

private def nativeObjectUp (C : Type v) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u} C (ULift.{w} C) where
  obj := ULift.up
  map _ _ := 𝟙 _
  map_id x := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x y z
    simp

set_option backward.isDefEq.respectTransparency false in
private def liftedEnrichedNerveIso (B : SmallSimplicialCategory.{u}) :
    (SSet.uliftFunctor.{u+1, u}).obj (simplicialNerveFunctor.obj B) ≅ liftedEnrichedNerve B := by
  let C := ForgetEnrichment SSet.{u} (ULift.{u+1} B)
  let up : EnrichedFunctor SSet.{u} B C := nativeObjectUp B
  let dn : EnrichedFunctor SSet.{u} C B := nativeObjectDown B
  let f := liftedSimplicialNerveMap up
  let e (n : SimplexCategoryᵒᵖ) :
      ((SSet.uliftFunctor.{u+1, u}).obj (simplicialNerveFunctor.obj B)).obj n ≃
      (SimplicialNerve C).obj n :=
    { toFun := f.app n
      invFun := fun s ↦ ⟨s.comp SSet.{u} dn⟩
      left_inv := by
        intro s
        apply ULift.ext
        apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
        intro x y
        simp only [eqToHom_refl, Category.comp_id]
      right_inv := by
        intro s
        apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
        intro x y
        simp only [eqToHom_refl, Category.comp_id]
    }
  exact (NatIso.ofComponents (fun n ↦ (e n).toIso) (fun f' ↦ f.naturality f')) ≪≫
    (simplicialNerveEnrichmentULiftIso.{u, u+1} C).symm

/-! ### The colimit test for the comma simplicial sets -/

private def pullbackCongrRight {E K S : SSet.{u+1}} (p : E ⟶ S)
    {k k' : K ⟶ S} (h : k = k') : pullback p k ≅ pullback p k' := by
  subst k'
  exact Iso.refl _

private theorem geometric_pointedPullback_of_colimiting_restriction {J K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} J] [FunctorToTypes.Small.{u} K] (v : J ⟶ K)
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    (hvq : IsColimitDiagram (simplicialRightConeFunctor.map v ≫ q)) :
    IsWeaklyContractible (pullback pointedSpacesProjection (simplicialRightConeDiagram.app K ≫ q)) →
      IsWeaklyContractible (pullback pointedSpacesProjection
        (v ≫ simplicialRightConeDiagram.app K ≫ q)) := by
  intro hcontract
  let p := pointedSpacesProjection.{u}
  let a := simplicialRightConeDiagram.app J
  let b := simplicialRightConeDiagram.app K
  let r := simplicialRightConeFunctor.map v
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u+1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h : v ≫ b = a ≫ r := simplicialRightConeDiagram.naturality v
  let top : Over.mk (a ≫ r ≫ q) ⟶ Over.mk (r ≫ q) := Over.homMk a rfl
  let bottom : Over.mk (b ≫ q) ⟶ Over.mk q := Over.homMk b rfl
  let left : Over.mk (a ≫ r ≫ q) ⟶ Over.mk (b ≫ q) :=
    Over.homMk v (by
      change v ≫ b ≫ q = a ≫ r ≫ q
      rw [← Category.assoc, h, Category.assoc])
  let right : Over.mk (r ≫ q) ⟶ Over.mk q := Over.homMk r rfl
  let F := Over.pullback p
  have hs : left ≫ bottom = top ≫ right := Over.OverMorphism.ext h
  have hF := congrArg (fun f : Over.mk (a ≫ r ≫ q) ⟶ Over.mk q ↦ (F.map f).left) hs
  simp only [F.map_comp, Over.comp_left] at hF
  have hg : leftFibrations (pullback.fst q p) := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback q p).flip leftFibrations_pointedSpacesProjection
  have hr : W (F.map right).left := simplicialGeometricWeakEquivalences_of_isCofinal
    ((isCofinal_simplicialRightCone_map v).of_isPullback_isSmooth (isPullback_overPullbackMap p right).flip
      (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hg)))
  have hb : W (F.map bottom).left :=
    (geometric_rightConePullbackBaseInclusion_iff p q).1
      (geometric_pointedBaseInclusion_of_isColimitDiagram q hq)
  have ha : W (F.map top).left :=
    (geometric_rightConePullbackBaseInclusion_iff p (r ≫ q)).1
      (geometric_pointedBaseInclusion_of_isColimitDiagram _ hvq)
  have hl : W (F.map left).left := (W.postcomp_iff _ _ hb).1 (hF ▸ W.comp_mem _ _ ha hr)
  have hcontract' : IsWeaklyContractible (pullback p (a ≫ r ≫ q)) := by
    let e := pullbackSymmetry p (a ≫ r ≫ q)
    refine (isWeaklyContractible_iff_of_iso e).2 ?_
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hl).2
      ((isWeaklyContractible_iff_of_iso (pullbackSymmetry p (b ≫ q))).1 hcontract)
  have eq : v ≫ b ≫ q = a ≫ r ≫ q := by rw [← Category.assoc, h, Category.assoc]
  exact (isWeaklyContractible_iff_of_iso (pullbackCongrRight p eq)).2 hcontract'

set_option backward.isDefEq.respectTransparency false in
/-- Equivalences on the actual undercategory restrictions preserve colimit cones. -/
private theorem preservesColimits_of_categoricalEquivalence_undercategoryRestrict
    {L K C : SSet.{u}} [C.Quasicategory] {v : L ⟶ K}
    (hv : ∀ p : K ⟶ C, SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)))
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) :
    IsColimitDiagram (simplicialRightConeFunctor.map v ≫ c) := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let r := simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)
  have h := (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence (hv p) x).2
    ((isColimitDiagram_iff_isHInitial c).1 hc)
  let c' := simplicialRightConeFunctor.map v ≫ c
  have hbase : simplicialJoinInl L Δ[0] ≫ c' = v ≫ p := by
    have hn : simplicialJoinInl L Δ[0] ≫ simplicialRightConeFunctor.map v =
        v ≫ simplicialJoinInl K Δ[0] := (simplicialRightConeDiagram.naturality v).symm
    dsimp only [c', p]
    rw [← Category.assoc, hn, Category.assoc]
  have e : (simplicialUndercategoryVertexEquiv (v ≫ p) (r.app (op ⦋0⦌) x)) =
      ⟨c', hbase⟩ := by
    apply (simplicialUndercategoryVertexEquiv (v ≫ p)).symm.injective
    rw [Equiv.symm_apply_apply]
    dsimp only [x]
    simp only [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp]
    congr 1
    apply (simplicialUndercategoryHomEquiv (v ≫ p) Δ[0]).injective
    apply Subtype.ext
    dsimp only [r]
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.comp_id]
    rfl
  have h' := (isInfinityColimit_iff_isHInitial (v ≫ p) (r.app (op ⦋0⦌) x)).2 h
  rw [isInfinityColimit_iff_isColimitDiagram, e] at h'
  exact h'

/-- The pointed classification of the actual vertex undercategories suffices for
the converse. This uses no classification of arbitrary right fibrations. -/
private theorem isCofinal_of_preservesColimits_of_classified_undercategories
    {J K : SSet.{u+1}} [K.Quasicategory]
    [FunctorToTypes.Small.{u} J] [FunctorToTypes.Small.{u} K]
    (v : J ⟶ K)
    (h : ∀ q : simplicialRightCone K ⟶ spaces.{u}, IsColimitDiagram q →
      IsColimitDiagram (simplicialRightConeFunctor.map v ≫ q))
    (hclass : ∀ d : K _⦋0⦌, ∃ b : K ⟶ spaces.{u},
      LeftFibrationCovariantZigzag
        (Over.mk (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ K)))
        (Over.mk (pullback.snd pointedSpacesProjection b))) :
    IsCofinal v := by
  apply (isCofinal_iff_isWeaklyContractible_pullback v).2
  intro d
  obtain ⟨b, hb⟩ := hclass d
  obtain ⟨q, hqbase, hq⟩ := exists_colimitDiagram_spaces b
  let p := pointedSpacesProjection.{u}
  let F := Over.pullback v
  let W := simplicialGeometricWeakEquivalences.{u+1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u+1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hTotal {P Q : Over K} (hP : LeftFibrationCovariantZigzag P Q) :
      IsWeaklyContractible P.left ↔ IsWeaklyContractible Q.left := by
    induction hP with
    | rel _ _ z =>
      obtain ⟨hp, hq, f, hf⟩ := z
      exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hq hf)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hRestrict {P Q : Over K} (hP : LeftFibrationCovariantZigzag P Q) :
      IsWeaklyContractible (F.obj P).left ↔ IsWeaklyContractible (F.obj Q).left := by
    induction hP with
    | rel _ _ z =>
      obtain ⟨hp, hq, f, hf⟩ := z
      exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences f hp hq hf v)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hc := (hTotal hb).1 (isWeaklyContractible_simplicialUndercategory_vertex d)
  have hBase : IsWeaklyContractible (pullback p (simplicialRightConeDiagram.app K ≫ q)) := by
    apply (isWeaklyContractible_iff_of_iso (pullbackCongrRight p hqbase)).2
    exact hc
  have hv := geometric_pointedPullback_of_colimiting_restriction v q hq (h q hq) hBase
  have hd : IsWeaklyContractible (pullback p (v ≫ b)) :=
    (isWeaklyContractible_iff_of_iso (pullbackCongrRight p (congrArg (v ≫ ·) hqbase))).1 hv
  have hf : IsWeaklyContractible (F.obj (Over.mk (pullback.snd p b))).left := by
    change IsWeaklyContractible (pullback (pullback.snd p b) v)
    exact (isWeaklyContractible_iff_of_iso (pullbackLeftPullbackSndIso p b v)).2 hd
  exact (isWeaklyContractible_iff_of_iso
    (pullbackSymmetry v (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ K)))).2
    ((hRestrict hb).2 hf)

/-! ### The three equivalent conditions -/

private abbrev largeLift := SSet.uliftFunctor.{u+1, u}

private def liftOppositeIso (X : SSet.{u}) : largeLift.obj X.op ≅ (largeLift.obj X).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

private theorem isoCategoricalEquivalence {A B : SSet.{u}} (e : A ≅ B) :
    SimplicialMap.IsCategoricalEquivalence e.hom :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (SSet.categoricalEquivalences.of_isIso _)

private theorem quasicategoryTransport {X Y : SSet.{u}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory where
  hornFilling' _ _ σ h₀ hₙ := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hₙ (σ ≫ e.inv)
    exact ⟨τ ≫ e.hom, by rw [← Category.assoc, ← hτ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- Preservation uses the canonical map between the actual right cones of the two shapes. -/
@[expose] public def PreservesSimplicialColimits {J K : SSet.{u}} (v : J ⟶ K) : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (q : simplicialRightCone K ⟶ C), IsColimitDiagram q →
    IsColimitDiagram (simplicialRightConeFunctor.map v ≫ q)

private theorem preservesSimplicialColimits_of_isCofinal {J K : SSet.{u}} {v : J ⟶ K}
    (h : IsCofinal v) : PreservesSimplicialColimits v := by
  intro C _ q hq
  exact (isColimitDiagram_restrict_iff h q).1 hq

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSimplicialColimits_comp {J K T : SSet.{u}} {v : J ⟶ K} {w : K ⟶ T}
    (hv : PreservesSimplicialColimits v) (hw : PreservesSimplicialColimits w) :
    PreservesSimplicialColimits (v ≫ w) := by
  intro C _ q hq
  rw [simplicialRightConeFunctor.map_comp, Category.assoc]
  exact hv _ _ (hw C q hq)

set_option backward.isDefEq.respectTransparency false in
private theorem isCofinal_of_preservesSimplicialColimits_lift {J K : SSet.{u}} (v : J ⟶ K)
    (hv : PreservesSimplicialColimits ((SSet.uliftFunctor.{u+1, u}).map v)) : IsCofinal v := by
  let L := SSet.uliftFunctor.{u+1, u}
  let T := topologicalCoherentRealization.obj K.op
  let B := cgSingularEnrichmentFunctor.obj T
  let S : SSet.{u} := simplicialNerveFunctor.obj B
  let η : K.op ⟶ S := topologicalCoherentRealizationAdjunction.unit.app K.op
  let k := SSet.opFunctorCompOpFunctorIso.app K
  let r : K ⟶ S.op := k.inv ≫ SSet.opFunctor.map η
  have hη : SimplicialMap.IsCategoricalEquivalence η := topologicalCoherentRealizationUnit_isCategoricalEquivalence K.op
  have hr : SimplicialMap.IsCategoricalEquivalence r := by
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso k.inv)
      ((SSet.categoricalEquivalences_op_iff η).2 hη.categoricalEquivalences)
  let S' := (liftedEnrichedNerve B).op
  let e : L.obj S.op ≅ S' := liftOppositeIso S ≪≫ SSet.opFunctor.mapIso (liftedEnrichedNerveIso B)
  let w : L.obj K ⟶ S' := L.map r ≫ e.hom
  have hwr : IsCofinal (L.map r) := (isCofinal_cofinalLift_iff.{u, u+1} r).2
    (isCofinal_of_isCategoricalEquivalence hr)
  have hw : IsCofinal w := hwr.comp (isCofinal_of_isCategoricalEquivalence (isoCategoricalEquivalence e))
  have htest := preservesSimplicialColimits_comp hv (preservesSimplicialColimits_of_isCofinal hw)
  let : S.Quasicategory := topologicalNerve_quasicategory T
  let : S.op.Quasicategory := quasicategory_op
  let : (L.obj S.op).Quasicategory := (quasicategory_ulift_iff S.op).2 inferInstance
  let : S'.Quasicategory := quasicategoryTransport e
  let hsmall : FunctorToTypes.Small.{u} (L.obj S.op) := fun _ ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{u} S' := fun n ↦ by
    let : Small.{u} ((L.obj S.op).obj n) := hsmall n
    exact small_of_injective (e.app n).toEquiv.symm.injective
  let : FunctorToTypes.Small.{u} (L.obj J) := fun _ ↦ small_of_injective ULift.down_injective
  have hKan : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex := singularEnrichmentHom_kanComplex T
  have hlarge : IsCofinal (L.map v ≫ w) :=
    isCofinal_of_preservesColimits_of_classified_undercategories _ (htest spaces.{u})
      (leftYonedaSliceClassified B hKan)
  have hcomp : IsCofinal (L.map (v ≫ r) ≫ e.hom) := by
    rw [L.map_comp, Category.assoc]
    exact hlarge
  have hr' : IsCofinal (L.map (v ≫ r)) :=
    (isCofinal_comp_iff_of_isCategoricalEquivalence _ (isoCategoricalEquivalence e)).1 hcomp
  exact (isCofinal_comp_iff_of_isCategoricalEquivalence v hr).1
    ((isCofinal_cofinalLift_iff.{u, u+1} (v ≫ r)).1 hr')

private def shrinkLiftIso (K : SSet.{u+1}) [FunctorToTypes.Small.{u} K] :
    largeLift.obj (FunctorToTypes.shrink.{u} K) ≅ K :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink.{u} (K.obj d)).symm).toIso) (by
    intro d e f
    ext x
    change (equivShrink.{u} (K.obj e)).symm ((equivShrink.{u} (K.obj e)) (K.map f
      ((equivShrink.{u} (K.obj d)).symm x.down))) = K.map f ((equivShrink.{u} (K.obj d)).symm x.down)
    rw [Equiv.symm_apply_apply])

private theorem shrinkLiftIso_map {J K : SSet.{u+1}} [FunctorToTypes.Small.{u} J] [FunctorToTypes.Small.{u} K]
    (v : J ⟶ K) : largeLift.map (FunctorToTypes.shrinkMap.{u} v) ≫ (shrinkLiftIso K).hom =
      (shrinkLiftIso J).hom ≫ v := by
  ext d x
  change (equivShrink.{u} (K.obj d)).symm ((equivShrink.{u} (K.obj d)) (v.app d
      ((equivShrink.{u} (J.obj d)).symm x.down))) = v.app d ((equivShrink.{u} (J.obj d)).symm x.down)
  rw [Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A map of small simplicial sets is cofinal if it preserves all colimits. -/
public theorem isCofinal_of_preservesSimplicialColimits {J K : SSet.{u+1}}
    [FunctorToTypes.Small.{u} J] [FunctorToTypes.Small.{u} K] {v : J ⟶ K}
    (h : PreservesSimplicialColimits v) : IsCofinal v := by
  let eJ := shrinkLiftIso J
  let eK := shrinkLiftIso K
  let w := FunctorToTypes.shrinkMap.{u} v
  have hmap : largeLift.map w ≫ eK.hom = eJ.hom ≫ v := shrinkLiftIso_map v
  have hmap' : largeLift.map w = eJ.hom ≫ v ≫ eK.inv := by
    rw [← Category.assoc, ← hmap, Category.assoc, eK.hom_inv_id, Category.comp_id]
  have hJ := isCofinal_of_isCategoricalEquivalence (isoCategoricalEquivalence eJ)
  have hK := isCofinal_of_isCategoricalEquivalence (isoCategoricalEquivalence eK.symm)
  have hw : PreservesSimplicialColimits (largeLift.map w) := by
    rw [hmap']
    exact preservesSimplicialColimits_comp (preservesSimplicialColimits_of_isCofinal hJ)
      (preservesSimplicialColimits_comp h (preservesSimplicialColimits_of_isCofinal hK))
  have hc := isCofinal_of_preservesSimplicialColimits_lift w hw
  apply (isCofinal_comp_iff hJ v).1
  rw [← hmap]
  exact ((isCofinal_cofinalLift_iff.{u, u+1} w).2 hc).comp
    (isCofinal_of_isCategoricalEquivalence (isoCategoricalEquivalence eK))

/-- **HTT Proposition 4.1.1.8.** For small simplicial indexing sets, cofinality, categorical
equivalence of the actual restriction on every undercategory, and preservation of every
colimit cone are equivalent. The ambient universe contains the category of small spaces. -/
public theorem cofinality_tfae {J K : SSet.{u+1}} [FunctorToTypes.Small.{u} J] [FunctorToTypes.Small.{u} K]
    (v : J ⟶ K) : List.TFAE
      [IsCofinal v,
        ∀ (C : SSet.{u+1}) [C.Quasicategory], ∀ p : K ⟶ C, SimplicialMap.IsCategoricalEquivalence
          (simplicialUndercategoryChange (r := v ≫ p) p v (𝟙 C) (by simp)),
        PreservesSimplicialColimits v] := by
  tfae_have 1 → 2
  | h, C, _, p => h.isCategoricalEquivalence_simplicialUndercategoryRestrict p
  tfae_have 2 → 3
  | h, C, _, q, hq => preservesColimits_of_categoricalEquivalence_undercategoryRestrict (h C) q hq
  tfae_have 3 → 1 := isCofinal_of_preservesSimplicialColimits
  tfae_finish

end
end HigherToposTheory
