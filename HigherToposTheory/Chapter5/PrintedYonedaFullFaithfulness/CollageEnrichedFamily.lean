module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.WalkingLabel
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageProduct
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageRetraction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all LeanFormalizations.Quasicategories.SimplicialEnrichedCollage

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair π₁ π₂)

variable {C D : SmallSimplicialCategory.{u}} (x y : D)
  (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev O := NativeCoherentOpposite.O
private abbrev P := SimplicialCategoryProduct.obj
private abbrev K := x ⟶[SSet.{u}] y
private abbrev H := y ⟶[SSet.{u}] x
private abbrev W := SimplicialWalkingArrow.asSCat (H x y)
private abbrev a₀ := SimplicialWalkingArrow.source (H x y)
private abbrev a₁ := SimplicialWalkingArrow.target (H x y)
private abbrev Cₓ := constantLabel C D x

private def arrowOpp : W x y ⟶ O D :=
  walkingArrowLabel (op x : O D) (op y) (𝟙 (H x y))

private def addedFamilyLabel :
    EnrichedFunctor SSet.{u} (W x y) KanCat.{u} :=
  walkingArrowLabel onePointSpace.{u} (⟨H x y, hD y x⟩ : KanCat.{u}) (unitNatIso.hom.app (H x y))

private def baseFamilyLabel : EnrichedFunctor SSet.{u} (P (W x y) D) KanCat.{u} :=
  (SimplicialCategoryProduct.map (arrowOpp x y) (𝟙 D)).comp SSet.{u}
    (coherentTwoVariableHom D hD)

private abbrev targetAtSource :
    EnrichedFunctor SSet.{u} (W x y) KanCat.{u} :=
  (pair (arrowOpp x y) (constantLabel (W x y) D x)).comp SSet.{u} (coherentTwoVariableHom D hD)

set_option backward.isDefEq.respectTransparency false in
private theorem baseFamilyLabel_atSource :
    (SimplicialCategoryProduct.map (𝟙 (W x y)) (Cₓ (C := C) x)).comp SSet.{u}
      (baseFamilyLabel x y hD) =
      (π₁ (W x y) C).comp SSet.{u} (targetAtSource x y hD) := by
  let p₁ := π₁ (W x y) C
  let p₂ := π₂ (W x y) C
  let A := arrowOpp x y
  let k := constantLabel (W x y) D x
  let F := (SimplicialCategoryProduct.map (𝟙 (W x y)) (Cₓ (C := C) x)) ≫
    SimplicialCategoryProduct.map A (𝟙 D)
  change F.comp SSet.{u} (coherentTwoVariableHom D hD) =
    p₁.comp SSet.{u} ((pair A k).comp SSet.{u} (coherentTwoVariableHom D hD))
  rw [← EnrichedFunctor.comp_assoc]
  congr 1

private abbrev τ₀ : KanCat.{u} := ⟨x ⟶[SSet.{u}] x, hD x x⟩
private abbrev τ₁ : KanCat.{u} := ⟨H x y, hD y x⟩

private def originalPoint : 𝟙_ SSet.{u} ⟶ onePointSpace.{u} ⟶[SSet.{u}] τ₀ x hD :=
  eId SSet.{u} x ≫ unitNatIso.hom.app (x ⟶[SSet.{u}] x)

private abbrev arrowComponent :
    H x y ⟶ (τ₀ x hD ⟶[SSet.{u}] τ₁ x y hD) :=
  (targetAtSource x y hD).map (a₀ x y) (a₁ x y)

set_option backward.isDefEq.respectTransparency false in
private theorem originalPoint_application (n : SimplexCategoryᵒᵖ) (k : (H x y).obj n) :
    (eComp SSet.{u} onePointSpace (τ₀ x hD) (τ₁ x y hD)).app n
      ((originalPoint x hD).app n PUnit.unit, (arrowComponent x y hD).app n k) =
        (unitNatIso.hom.app (H x y)).app n k := by
  let L := x ⟶[SSet.{u}] x
  let M := H x y
  let m : M ⟶ (ihom L).obj M := arrowComponent x y hD
  let p := (unitNatIso (C := SSet.{u})).hom
  have hh := unitNatIso_action M L
  change (ihom.ev L).app M ≫ p.app M =
    p.app L ▷ ((ihom L).obj M) ≫ MonoidalClosed.comp (𝟙_ SSet.{u}) L M at hh
  have hp := congrArg (fun t : L ⊗ (ihom L).obj M ⟶ (ihom (𝟙_ SSet.{u})).obj M ↦
    t.app n (idAt x n, m.app n k)) hh
  change (p.app M).app n (((ihom.ev L).app M).app n (idAt x n, m.app n k)) =
    (MonoidalClosed.comp (𝟙_ SSet.{u}) L M).app n ((p.app L).app n (idAt x n), m.app n k) at hp
  rw [RelativeNerve.kanComposition]
  change (MonoidalClosed.comp (𝟙_ SSet.{u}) L M).app n ((p.app L).app n (idAt x n), m.app n k) =
    (p.app M).app n k
  rw [← hp]
  congr 1
  let q := (pair (arrowOpp x y) (constantLabel (W x y) D x)).map (a₀ x y) (a₁ x y)
  change ((ihom.ev L).app M).app n (idAt x n,
    (MonoidalClosed.curry (homAction (B := D) (op x, x) (op y, x))).app n (q.app n k)) = k
  rw [eval_curry]
  change cmp (x := y) (y := x) (z := x) k (cmp (x := x) (y := x) (z := x) (idAt x n) (idAt x n)) = k
  rw [id_cmp, cmp_id]

private def retargetNatural {B : SmallSimplicialCategory.{u}}
    {U V V' : EnrichedFunctor SSet.{u} B KanCat.{u}} (h : V = V')
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) U V) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) U V' :=
  h ▸ η

private theorem retargetNatural_app {B : SmallSimplicialCategory.{u}}
    {U V V' : EnrichedFunctor SSet.{u} B KanCat.{u}} (h : V = V')
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) U V) (a : B) :
    HEq ((retargetNatural h η).app a) (η.app a) := by
  subst V'
  rfl

set_option backward.isDefEq.respectTransparency false in
private abbrev rawSourceFamilyPointing :=
  walkingArrowLabelTransformation _ (arrowComponent x y hD)
    (originalPoint x hD) (eId SSet.{u} (τ₁ x y hD)) (fun n k ↦
      (walkingLabel_e_comp_id onePointSpace (τ₁ x y hD) n _).trans
        (originalPoint_application x y hD n k).symm)

set_option backward.isDefEq.respectTransparency false in
private def sourceFamilyPointing :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (addedFamilyLabel x y hD) (targetAtSource x y hD) :=
  retargetNatural (walkingArrowLabel_of (targetAtSource x y hD)) (rawSourceFamilyPointing x y hD)

private abbrev sourceProductLabel :=
  (π₁ (W x y) C).comp SSet.{u} (addedFamilyLabel x y hD)

private abbrev productPoint := SimplicialCategoryProduct.map (𝟙 (W x y)) (Cₓ (C := C) x)

set_option backward.isDefEq.respectTransparency false in
private def sourceProductPointing :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (sourceProductLabel (C := C) x y hD)
      ((π₁ (W x y) C).comp SSet.{u} (targetAtSource x y hD)) := by
  let η := sourceFamilyPointing x y hD
  refine ⟨fun a ↦ η.app a.1, ?_⟩
  intro a b
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨⟩, k, l⟩
  exact congrArg (fun t : (𝟙_ SSet.{u}) ⊗ (a.1 ⟶[SSet.{u}] b.1) ⟶
      (addedFamilyLabel x y hD).obj a.1 ⟶[SSet.{u}] (targetAtSource x y hD).obj b.1 ↦
    t.app n (PUnit.unit, k)) (η.naturality a.1 b.1)

set_option backward.isDefEq.respectTransparency false in
private def productFamilyPointing :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (sourceProductLabel (C := C) x y hD)
      ((productPoint (C := C) x y).comp SSet.{u} (baseFamilyLabel x y hD)) :=
  retargetNatural (baseFamilyLabel_atSource (C := C) x y hD).symm (sourceProductPointing x y hD)

/-- The same enriched family on the entire collage extends the old Hom
action and acts on the added point by the closed-unit map. -/
def collageEnrichedFamily :
    EnrichedFunctor SSet.{u} (P (W x y) (simplicialCollage (Cₓ (C := C) x))) KanCat.{u} :=
  (productToCollage (A := W x y) (Cₓ x)).comp SSet.{u}
    (SimplicialEnrichedCollage.desc (productPoint x y)
      (sourceProductLabel x y hD) (baseFamilyLabel x y hD) (productFamilyPointing x y hD))

set_option backward.isDefEq.respectTransparency false in
theorem collageEnrichedFamily_target :
    (SimplicialCategoryProduct.map (𝟙 (W x y)) (collageTarget (Cₓ (C := C) x))).comp SSet.{u}
      (collageEnrichedFamily x y hD) = baseFamilyLabel x y hD := by
  rw [collageEnrichedFamily, ← EnrichedFunctor.comp_assoc]
  change ((SimplicialCategoryProduct.map (𝟙 (W x y)) (collageTarget (Cₓ (C := C) x))) ≫ _).comp
    SSet.{u} _ = _
  rw [productToCollage_target]
  exact SimplicialEnrichedCollage.targetInclusion_comp_desc _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem collageEnrichedFamily_source :
    (SimplicialCategoryProduct.map (𝟙 (W x y)) (collageSource (Cₓ (C := C) x))).comp SSet.{u}
      (collageEnrichedFamily x y hD) = sourceProductLabel x y hD := by
  rw [collageEnrichedFamily, ← EnrichedFunctor.comp_assoc]
  change ((SimplicialCategoryProduct.map (𝟙 (W x y)) (collageSource (Cₓ (C := C) x))) ≫ _).comp
    SSet.{u} _ = _
  rw [productToCollage_source]
  exact SimplicialEnrichedCollage.sourceInclusion_comp_desc _ _ _ _


private abbrev attachAt (w : W x y) (A : SmallSimplicialCategory.{u}) : A ⟶ P (W x y) A :=
  pair (constantLabel A (W x y) w) (𝟙 A)

set_option backward.isDefEq.respectTransparency false in
private theorem baseFamilyLabel_attachAt (w : W x y) :
    (attachAt x y w D).comp SSet.{u} (baseFamilyLabel x y hD) =
      covariantHomLabel ((arrowOpp x y).obj w).unop hD := by
  let U := arrowOpp x y
  let A := attachAt x y w D
  let c := constantLabel D (O D) (U.obj w)
  let T := coherentTwoVariableHom D hD
  change A.comp SSet.{u} ((SimplicialCategoryProduct.map U (𝟙 D)).comp SSet.{u} T) =
    (pair c (𝟙 D)).comp SSet.{u} T
  rw [← EnrichedFunctor.comp_assoc]
  apply congrArg (fun f : D ⟶ P (O D) D ↦ f.comp SSet.{u} T)
  change A ≫ SimplicialCategoryProduct.map U (𝟙 D) = pair c (𝟙 D)
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · change (A ≫ SimplicialCategoryProduct.map U (𝟙 D)) ≫ π₁ (O D) D =
      pair c (𝟙 D) ≫ π₁ (O D) D
    simp only [Category.assoc, A, SimplicialCategoryProduct.map, SimplicialCategoryProduct.pair_π₁]
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id]
    change (SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} w) ≫ U.map w w =
      SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} (U.obj w)
    rw [Category.assoc, EnrichedFunctor.map_id]
  · change (A ≫ SimplicialCategoryProduct.map U (𝟙 D)) ≫ π₂ (O D) D =
      pair c (𝟙 D) ≫ π₂ (O D) D
    simp [A, Category.assoc, SimplicialCategoryProduct.map]

set_option backward.isDefEq.respectTransparency false in
private theorem collageEnrichedFamily_leftPointing (c : C) :
    (productFamilyPointing x y hD).app (a₀ x y, c) = originalPoint x hD := by
  apply eq_of_heq
  refine (retargetNatural_app _ _ _).trans ?_
  exact retargetNatural_app (walkingArrowLabel_of (targetAtSource x y hD))
    (rawSourceFamilyPointing x y hD) (a₀ x y)

set_option backward.isDefEq.respectTransparency false in
private theorem collageEnrichedFamily_rightPointing (c : C) :
    (productFamilyPointing x y hD).app (a₁ x y, c) = eId SSet.{u} (τ₁ x y hD) := by
  apply eq_of_heq
  refine (retargetNatural_app _ _ _).trans ?_
  exact retargetNatural_app (walkingArrowLabel_of (targetAtSource x y hD))
    (rawSourceFamilyPointing x y hD) (a₁ x y)


private abbrev M := simplicialCollage (Cₓ (C := C) x)

private def familyAt (w : W x y) : EnrichedFunctor SSet.{u} (M (C := C) x) KanCat.{u} :=
  (attachAt x y w (M x)).comp SSet.{u} (collageEnrichedFamily x y hD)

set_option backward.isDefEq.respectTransparency false in
private theorem attachAt_naturality {A B : SmallSimplicialCategory.{u}} (w : W x y) (F : A ⟶ B) :
    F ≫ attachAt x y w B =
      attachAt x y w A ≫ SimplicialCategoryProduct.map (𝟙 (W x y)) F := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit (W x y) B)
  · change (F ≫ attachAt x y w B) ≫ π₁ (W x y) B =
      (attachAt x y w A ≫ SimplicialCategoryProduct.map (𝟙 (W x y)) F) ≫ π₁ (W x y) B
    simp only [attachAt, Category.assoc, SimplicialCategoryProduct.map,
      SimplicialCategoryProduct.pair_π₁, Category.comp_id]
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id]
    change F.map a b ≫ SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} w =
      SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} w
    rw [SemiCartesianMonoidalCategory.comp_toUnit_assoc]
  · change (F ≫ attachAt x y w B) ≫ π₂ (W x y) B =
      (attachAt x y w A ≫ SimplicialCategoryProduct.map (𝟙 (W x y)) F) ≫ π₂ (W x y) B
    simp [attachAt, Category.assoc, SimplicialCategoryProduct.map]

set_option backward.isDefEq.respectTransparency false in
private theorem familyAt_target (w : W x y) :
    (collageTarget (Cₓ (C := C) x)).comp SSet.{u} (familyAt x y hD w) =
      covariantHomLabel ((arrowOpp x y).obj w).unop hD := by
  rw [familyAt, ← EnrichedFunctor.comp_assoc]
  change ((collageTarget (Cₓ (C := C) x)) ≫ attachAt x y w _).comp SSet.{u} _ = _
  rw [attachAt_naturality]
  change ((attachAt x y w D).comp SSet.{u} _).comp SSet.{u} _ = _
  rw [EnrichedFunctor.comp_assoc, collageEnrichedFamily_target, baseFamilyLabel_attachAt]

private abbrev familyAtSourceObj (w : W x y) := (addedFamilyLabel x y hD).obj w

set_option backward.isDefEq.respectTransparency false in
private theorem familyAt_source (w : W x y) :
    (collageSource (Cₓ (C := C) x)).comp SSet.{u} (familyAt x y hD w) =
      EnrichedOver.constant SSet.{u} C (familyAtSourceObj x y hD w) := by
  rw [familyAt, ← EnrichedFunctor.comp_assoc]
  change ((collageSource (Cₓ (C := C) x)) ≫ attachAt x y w _).comp SSet.{u} _ = _
  rw [attachAt_naturality]
  change ((attachAt x y w C).comp SSet.{u} _).comp SSet.{u} _ = _
  rw [EnrichedFunctor.comp_assoc, collageEnrichedFamily_source, sourceProductLabel,
    ← EnrichedFunctor.comp_assoc]
  change ((attachAt x y w C) ≫ π₁ (W x y) C).comp SSet.{u} _ = _
  rw [attachAt, SimplicialCategoryProduct.pair_π₁]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  change (SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} w) ≫ (addedFamilyLabel x y hD).map w w =
    SemiCartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (familyAtSourceObj x y hD w))
  rw [Category.assoc, EnrichedFunctor.map_id, eHomEquiv_id]

set_option backward.isDefEq.respectTransparency false in
private theorem familyAt_bridge (w : W x y) (a : C) :
    (SimplicialEnrichedCollage.bridgeTransform (Cₓ x) (familyAt x y hD w)).app a =
      (productFamilyPointing x y hD).app (w, a) := by
  let F := Cₓ (C := C) x
  let R := productToCollage (A := W x y) F
  let A := attachAt x y w (M (C := C) x)
  let Z := SimplicialEnrichedCollage.desc (productPoint (C := C) x y) (sourceProductLabel x y hD)
    (baseFamilyLabel x y hD) (productFamilyPointing x y hD)
  have h : SimplicialEnrichedCollage.mixedEdge F a ≫ A.map (.inl a) (.inr x) ≫
      R.map (w, .inl a) (w, .inr x) = SimplicialEnrichedCollage.mixedEdge (productPoint x y) (w, a) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  change SimplicialEnrichedCollage.mixedEdge F a ≫ A.map (.inl a) (.inr x) ≫
    R.map (w, .inl a) (w, .inr x) ≫ Z.map (.inl (w, a)) (.inr (w, x)) = _
  have h' := congrArg (fun k ↦ k ≫ Z.map (.inl (w,a)) (.inr (w,x))) h
  calc
    _ = SimplicialEnrichedCollage.mixedEdge (productPoint x y) (w, a) ≫
        Z.map (.inl (w, a)) (.inr (w, x)) := by simpa only [Category.assoc] using h'
    _ = _ := SimplicialEnrichedCollage.mixedEdge_desc (productPoint (C := C) x y)
      (sourceProductLabel x y hD) (baseFamilyLabel x y hD) (productFamilyPointing x y hD) (w, a)


private theorem collageDataEq {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {S S' : EnrichedFunctor SSet.{u} C KanCat.{u}} {T T' : EnrichedFunctor SSet.{u} D KanCat.{u}}
    {a : GradedNatTrans (𝟙_ (Center SSet.{u})) S (F.comp SSet.{u} T)}
    {b : GradedNatTrans (𝟙_ (Center SSet.{u})) S' (F.comp SSet.{u} T')}
    (hS : S = S') (hT : T = T') (hA : ∀ c, HEq (a.app c) (b.app c)) :
    (⟨S, T, a⟩ : Σ R : EnrichedFunctor SSet.{u} C KanCat.{u},
      Σ U : EnrichedFunctor SSet.{u} D KanCat.{u},
        GradedNatTrans (𝟙_ (Center SSet.{u})) R (F.comp SSet.{u} U)) = ⟨S', T', b⟩ := by
  subst S'
  subst T'
  cases GradedNatTrans.ext (funext fun c ↦ eq_of_heq (hA c))
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem collageLabelEq {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (S T : EnrichedFunctor SSet.{u} (simplicialCollage F) KanCat.{u})
    (hS : (collageSource F).comp SSet.{u} S = (collageSource F).comp SSet.{u} T)
    (hT : (collageTarget F).comp SSet.{u} S = (collageTarget F).comp SSet.{u} T)
    (hA : ∀ c, HEq ((SimplicialEnrichedCollage.bridgeTransform F S).app c)
      ((SimplicialEnrichedCollage.bridgeTransform F T).app c)) :
    S = T :=
  (SimplicialEnrichedCollage.collageFunctorEquiv F).injective (collageDataEq F hS hT hA)

set_option backward.isDefEq.respectTransparency false in
/-- The source endpoint of the family is the original representable's left
Kan extension and retains the literal original identity on the bridge. -/
theorem familyAt_zero :
    familyAt (C := C) x y hD (a₀ x y) = covariantHomCollageLabel (C := C) x hD := by
  apply collageLabelEq
  · rw [familyAt_source, covariantHomCollageLabel_source]
    rfl
  · rw [familyAt_target, covariantHomCollageLabel_target]
    rfl
  · intro a
    apply heq_of_eq
    rw [familyAt_bridge, collageEnrichedFamily_leftPointing]
    exact (covariantHomCollageLabel_edge x hD a).symm

set_option backward.isDefEq.respectTransparency false in
/-- The target endpoint is the original second representable pulled back by
the literal collage retraction. -/
theorem familyAt_one :
    familyAt (C := C) x y hD (a₁ x y) =
      (collageRetraction (Cₓ (C := C) x)).comp SSet.{u} (covariantHomLabel y hD) := by
  apply collageLabelEq
  · rw [familyAt_source, ← EnrichedFunctor.comp_assoc]
    change _ = ((collageSource (Cₓ (C := C) x)) ≫ collageRetraction (Cₓ x)).comp SSet.{u} _
    change _ = ((SimplicialEnrichedCollage.sourceInclusion (Cₓ (C := C) x)).comp SSet.{u}
      (SimplicialEnrichedCollage.desc (Cₓ x) (Cₓ x) (𝟙 D) (identityCounit (Cₓ x)))).comp SSet.{u} _
    rw [SimplicialEnrichedCollage.sourceInclusion_comp_desc]
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id]
    change SemiCartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (τ₁ x y hD)) =
      (SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x) ≫ (covariantHomLabel y hD).map x x
    rw [eHomEquiv_id, Category.assoc, EnrichedFunctor.map_id]
    rfl
  · rw [familyAt_target, ← EnrichedFunctor.comp_assoc]
    change _ = ((collageTarget (Cₓ (C := C) x)) ≫ collageRetraction (Cₓ x)).comp SSet.{u} _
    rw [collageTarget_comp_retraction]
    change covariantHomLabel y hD = (EnrichedFunctor.id SSet.{u} D).comp SSet.{u} (covariantHomLabel y hD)
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id]
    exact (Category.id_comp _).symm
  · intro a
    apply heq_of_eq
    rw [familyAt_bridge, collageEnrichedFamily_rightPointing]
    let F := Cₓ (C := C) x
    change _ = SimplicialEnrichedCollage.mixedEdge F a ≫
      (collageRetraction F).map (.inl a) (.inr x) ≫ (covariantHomLabel y hD).map x x
    rw [← Category.assoc]
    change _ = (SimplicialEnrichedCollage.mixedEdge F a ≫
      (SimplicialEnrichedCollage.desc F F (𝟙 D) (identityCounit F)).map (.inl a) (.inr x)) ≫
      (covariantHomLabel y hD).map x x
    have hh := SimplicialEnrichedCollage.mixedEdge_desc F F (𝟙 D) (identityCounit F) a
    change SimplicialEnrichedCollage.mixedEdge F a ≫
      (SimplicialEnrichedCollage.desc F F (𝟙 D) (identityCounit F)).map (.inl a) (.inr x) =
        eId SSet.{u} x at hh
    rw [hh]
    rw [EnrichedFunctor.map_id]
    rfl

end
end HigherToposTheory
