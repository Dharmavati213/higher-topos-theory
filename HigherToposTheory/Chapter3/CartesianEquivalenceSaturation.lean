module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
public import HigherToposTheory.Chapter3.MarkedMappingPushouts
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory BraidedCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {S : SSet.{u}}

private abbrev cotensor (K : MarkedSSet.{u}) (Z : MarkedSSetOver S) : MarkedSSetOver S :=
  Over.mk (pullback.snd ((ihom K).map Z.hom) (MonoidalClosed.curry (snd K (sharp.obj S))))

private def cotensorHomEquiv (K : MarkedSSet.{u}) (X Z : MarkedSSetOver S) :
    (X ⟶ cotensor K Z) ≃ {φ : K ⊗ X.left ⟶ Z.left // φ ≫ Z.hom = snd _ _ ≫ X.hom} where
  toFun f := ⟨MonoidalClosed.uncurry (f.left ≫ pullback.fst _ _), by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      show f.left ≫ pullback.snd _ _ = X.hom from Over.w f,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]⟩
  invFun φ := Over.homMk (pullback.lift (MonoidalClosed.curry φ.1) X.hom (by
    rw [← MonoidalClosed.curry_natural_right, φ.2, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd])) (pullback.lift_snd _ _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift (MonoidalClosed.curry (MonoidalClosed.uncurry
          (f.left ≫ pullback.fst _ _))) X.hom _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, MonoidalClosed.curry_uncurry]
    · change pullback.lift _ X.hom _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd]
      exact (Over.w f).symm
  right_inv φ := by
    apply Subtype.ext
    change MonoidalClosed.uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, MonoidalClosed.uncurry_curry]

private theorem cotensorHomEquiv_natural (K : MarkedSSet.{u}) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (Z : MarkedSSetOver S) (g : Y ⟶ cotensor K Z) :
    (cotensorHomEquiv K X Z (f ≫ g)).val =
      K ◁ f.left ≫ (cotensorHomEquiv K Y Z g).val := by
  change MonoidalClosed.uncurry ((f.left ≫ g.left) ≫ pullback.fst _ _) = _
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
  rfl

private def cotensorRestriction {K L : MarkedSSet.{u}} (k : K ⟶ L) (Z : MarkedSSetOver S) :
    cotensor L Z ⟶ cotensor K Z :=
  (cotensorHomEquiv K (cotensor L Z) Z).symm
    ⟨k ▷ _ ≫ (cotensorHomEquiv L (cotensor L Z) Z (𝟙 _)).val,
      by rw [Category.assoc, (cotensorHomEquiv L (cotensor L Z) Z (𝟙 _)).property,
        whiskerRight_snd_assoc]⟩

private theorem cotensorHomEquiv_comp_restriction {K L : MarkedSSet.{u}} (k : K ⟶ L)
    (X Z : MarkedSSetOver S) (g : X ⟶ cotensor L Z) :
    (cotensorHomEquiv K X Z (g ≫ cotensorRestriction k Z)).val =
      k ▷ X.left ≫ (cotensorHomEquiv L X Z g).val := by
  rw [cotensorHomEquiv_natural, cotensorRestriction, Equiv.apply_symm_apply]
  have h := cotensorHomEquiv_natural L g Z (𝟙 (cotensor L Z))
  rw [Category.comp_id] at h
  change K ◁ g.left ≫ k ▷ _ ≫ _ = _
  rw [whisker_exchange_assoc, ← h]

private def sharpFamilyEquiv (K : SSet.{u}) (X Z : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Z : SSet.{u})) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Z.left // φ ≫ Z.hom = snd _ _ ≫ X.hom} :=
  (sharpHomEquivMarkedCore K (markedMapOver X Z)).symm.trans
    ((markedMapOverEquiv X Z (sharp.obj K)).trans (overBraidingEquiv X Z (sharp.obj K)))

private theorem sharpFamilyEquiv_parameter {K L : SSet.{u}} (k : K ⟶ L)
    (X Z : MarkedSSetOver S) (g : L ⟶ (sharpMapOver X Z : SSet.{u})) :
    (sharpFamilyEquiv K X Z (k ≫ g)).val = sharp.map k ▷ X.left ≫ (sharpFamilyEquiv L X Z g).val := by
  let q := (sharpHomEquivMarkedCore L (markedMapOver X Z)).symm g
  have he : (sharpHomEquivMarkedCore K (markedMapOver X Z)).symm (k ≫ g) = sharp.map k ≫ q := by
    apply hom_ext
    change (k ≫ g) ≫ (sharpMapOver X Z).ι = k ≫ g ≫ (sharpMapOver X Z).ι
    exact Category.assoc _ _ _
  change (β_ X.left (sharp.obj K)).inv ≫
      (markedMapOverEquiv X Z (sharp.obj K)
        ((sharpHomEquivMarkedCore K (markedMapOver X Z)).symm (k ≫ g))).val = _
  rw [he, markedMapOverEquiv_comp, ← braiding_inv_naturality_left_assoc]
  rfl

private theorem sharpFamilyEquiv_precomp (K : SSet.{u}) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (Z : MarkedSSetOver S) (g : K ⟶ (sharpMapOver Y Z : SSet.{u})) :
    (sharpFamilyEquiv K X Z (g ≫ sharpMapOverPrecomp f Z)).val =
      sharp.obj K ◁ f.left ≫ (sharpFamilyEquiv K Y Z g).val := by
  let q := (sharpHomEquivMarkedCore K (markedMapOver Y Z)).symm g
  have he : (sharpHomEquivMarkedCore K (markedMapOver X Z)).symm (g ≫ sharpMapOverPrecomp f Z) =
      q ≫ markedMapOverPrecomp f Z := by
    apply hom_ext
    change (g ≫ sharpMapOverPrecomp f Z) ≫ (sharpMapOver X Z).ι =
      (g ≫ (sharpMapOver Y Z).ι) ≫ flatMapOverPrecomp f Z
    rw [Category.assoc, sharpMapOverPrecomp_ι, Category.assoc]
  change (β_ X.left (sharp.obj K)).inv ≫
      (markedMapOverEquiv X Z (sharp.obj K)
        ((sharpHomEquivMarkedCore K (markedMapOver X Z)).symm (g ≫ sharpMapOverPrecomp f Z))).val = _
  rw [he, markedMapOverEquiv_comp_precomp, ← braiding_inv_naturality_right_assoc]
  rfl

private def sharpCotensorHomEquiv (K : SSet.{u}) (X Z : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Z : SSet.{u})) ≃ (X ⟶ cotensor (sharp.obj K) Z) :=
  (sharpFamilyEquiv K X Z).trans (cotensorHomEquiv (sharp.obj K) X Z).symm

private theorem sharpCotensorHomEquiv_parameter {K L : SSet.{u}} (k : K ⟶ L)
    (X Z : MarkedSSetOver S) (g : L ⟶ (sharpMapOver X Z : SSet.{u})) :
    sharpCotensorHomEquiv K X Z (k ≫ g) =
      sharpCotensorHomEquiv L X Z g ≫ cotensorRestriction (sharp.map k) Z := by
  apply (cotensorHomEquiv (sharp.obj K) X Z).injective
  apply Subtype.ext
  rw [cotensorHomEquiv_comp_restriction]
  simp only [sharpCotensorHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact sharpFamilyEquiv_parameter k X Z g

private theorem sharpCotensorHomEquiv_precomp (K : SSet.{u}) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (Z : MarkedSSetOver S) (g : K ⟶ (sharpMapOver Y Z : SSet.{u})) :
    sharpCotensorHomEquiv K X Z (g ≫ sharpMapOverPrecomp f Z) =
      f ≫ sharpCotensorHomEquiv K Y Z g := by
  apply (cotensorHomEquiv (sharp.obj K) X Z).injective
  apply Subtype.ext
  rw [cotensorHomEquiv_natural]
  simp only [sharpCotensorHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact sharpFamilyEquiv_precomp K f Z g

private theorem hasLiftingProperty_cotensorRestriction_iff {K L : SSet.{u}} (k : K ⟶ L)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (Z : MarkedSSetOver S) :
    HasLiftingProperty f (cotensorRestriction (sharp.map k) Z) ↔
      HasLiftingProperty k (sharpMapOverPrecomp f Z) := by
  constructor
  · intro h
    constructor
    intro a b sq
    let a' := sharpCotensorHomEquiv K Y Z a
    let b' := sharpCotensorHomEquiv L X Z b
    have w : CommSq b' f (cotensorRestriction (sharp.map k) Z) a' :=
      ⟨by rw [← sharpCotensorHomEquiv_parameter, ← sharpCotensorHomEquiv_precomp, sq.w]⟩
    obtain ⟨l⟩ := (h.sq_hasLift w).exists_lift
    let g := (sharpCotensorHomEquiv L Y Z).symm l.l
    have hg : sharpCotensorHomEquiv L Y Z g = l.l := Equiv.apply_symm_apply _ _
    refine ⟨⟨g, (sharpCotensorHomEquiv K Y Z).injective ?_,
      (sharpCotensorHomEquiv L X Z).injective ?_⟩⟩
    · rw [sharpCotensorHomEquiv_parameter, hg]
      exact l.fac_right
    · rw [sharpCotensorHomEquiv_precomp, hg]
      exact l.fac_left
  · intro h
    constructor
    intro a b sq
    let a' := (sharpCotensorHomEquiv L X Z).symm a
    let b' := (sharpCotensorHomEquiv K Y Z).symm b
    have ha : sharpCotensorHomEquiv L X Z a' = a := Equiv.apply_symm_apply _ _
    have hb : sharpCotensorHomEquiv K Y Z b' = b := Equiv.apply_symm_apply _ _
    have w : CommSq b' k (sharpMapOverPrecomp f Z) a' :=
      ⟨(sharpCotensorHomEquiv K X Z).injective (by
        rw [sharpCotensorHomEquiv_precomp, sharpCotensorHomEquiv_parameter, ha, hb, sq.w])⟩
    obtain ⟨l⟩ := (h.sq_hasLift w).exists_lift
    refine ⟨⟨sharpCotensorHomEquiv L Y Z l.l, ?_, ?_⟩⟩
    · rw [← sharpCotensorHomEquiv_precomp, l.fac_right, ha]
    · rw [← sharpCotensorHomEquiv_parameter, l.fac_left, hb]

private def cartesianEquivalenceTestMaps (S : SSet.{u}) : MorphismProperty (MarkedSSetOver S) :=
  .ofHoms fun t : (Σ Z : SSet.{u}, Σ p : Z ⟶ S, PLift (IsCartesianFibration p)) × ℕ ↦
    cotensorRestriction (sharp.map (boundary t.2).ι)
      (MarkedSSetOver.mk (natural t.1.2.1 t.1.2.2.down) t.1.2.1)

private theorem cartesianEquivalenceTestMaps_llp_iff {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (cartesianEquivalenceTestMaps S).llp f ↔
      ∀ (Z : SSet.{u}) (p : Z ⟶ S) (hp : IsCartesianFibration p),
        trivialKanFibrations
          (sharpMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) := by
  refine ⟨fun h Z p hp ↦ (trivialKanFibrations_iff _).2 (fun n ↦ ?_), fun h ↦ ?_⟩
  · let t : (Σ Z : SSet.{u}, Σ p : Z ⟶ S, PLift (IsCartesianFibration p)) × ℕ :=
      ⟨⟨Z, p, ⟨hp⟩⟩, n⟩
    exact (hasLiftingProperty_cotensorRestriction_iff (boundary n).ι f _).1
      (h _ (MorphismProperty.ofHoms.mk t))
  · rintro _ _ _ ⟨⟨⟨Z, p, ⟨hp⟩⟩, n⟩⟩
    exact (hasLiftingProperty_cotensorRestriction_iff (boundary n).ι f _).2
      ((trivialKanFibrations_iff _).1 (h Z p hp) n)

private theorem cartesianEquivalences_and_cofibrations_eq :
    cartesianEquivalences S ⊓ cofibrationsOver S =
      (cartesianEquivalenceTestMaps S).llp ⊓ cofibrationsOver S := by
  ext X Y f
  refine ⟨fun ⟨hf, hc⟩ ↦ ⟨(cartesianEquivalenceTestMaps_llp_iff f).2 (fun Z p hp ↦ ?_), hc⟩,
    fun ⟨hf, hc⟩ ↦ ⟨?_, hc⟩⟩
  · let E := MarkedSSetOver.mk (natural p hp) p
    let q := sharpMapOverPrecomp f E
    let : (sharpMapOver X E : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
    have hE : markedAnodyne.rlp E.hom := rlp_markedAnodyne_naturalHom hp
    have hq : rightFibrations q := by
      dsimp only [q]
      rw [sharpMapOverPrecomp_eq_markedCoreMap]
      exact rightFibrations_markedCoreMap (rlp_markedAnodyne_markedMapOverPrecomp f hc hE)
    refine (trivialKanFibrations_iff _).2 fun n ↦ ?_
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse q hq
      ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hf p hp)
      _ (monomorphisms.infer_property (boundary n).ι)
  · apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
    intro Z p hp
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact (cartesianEquivalenceTestMaps_llp_iff f).1 hf Z p hp

/-- Trivial cofibrations in the marked Cartesian classes are weakly saturated.
The proof uses the original sharp mapping tests and their relative cotensors. -/
public theorem isWeaklySaturated_cartesianEquivalences_cofibrations (S : SSet.{u}) :
    IsWeaklySaturated.{u} (cartesianEquivalences S ⊓ cofibrationsOver S) := by
  let : IsWeaklySaturated.{u} (cofibrationsOver S) :=
    isWeaklySaturated_inverseImage (Over.forgetAdjStar (sharp.obj S)) cofibrations
  rw [cartesianEquivalences_and_cofibrations_eq]
  refine (isWeaklySaturated_iff_of_hasCoproducts _).2 ⟨inferInstance, ?_, inferInstance⟩
  constructor
  intro J _ _ _ _
  rw [isStableUnderTransfiniteCompositionOfShape_iff]
  intro A B f h
  exact ⟨(cartesianEquivalenceTestMaps S).llp.transfiniteCompositionsOfShape_le J f
      (transfiniteCompositionsOfShape_monotone J inf_le_left f h),
    (cofibrationsOver S).transfiniteCompositionsOfShape_le J f
      (transfiniteCompositionsOfShape_monotone J inf_le_right f h)⟩

/-- Actual Cartesian equivalences are preserved by cobase change along marked
cofibrations over the same base. -/
public theorem isCartesianEquivalence_of_isPushout_of_cofibration
    {A B C D : MarkedSSetOver S} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (sq : IsPushout i j k l) (hi : cofibrationsOver S i) (hj : IsCartesianEquivalence j) :
    IsCartesianEquivalence k := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Z p hp
  let E := MarkedSSetOver.mk (natural p hp) p
  let q := sharpMapOverPrecomp i E
  let r := sharpMapOverPrecomp j E
  let : (sharpMapOver A E : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  let : (sharpMapOver B E : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  let : (sharpMapOver C E : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  let : (sharpMapOver D E : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  have hE : markedAnodyne.rlp E.hom := rlp_markedAnodyne_naturalHom hp
  have hq : rightFibrations q := by
    dsimp only [q]
    rw [sharpMapOverPrecomp_eq_markedCoreMap]
    exact rightFibrations_markedCoreMap (rlp_markedAnodyne_markedMapOverPrecomp i hi hE)
  let : HomotopicalAlgebra.Fibration q := fibration_of_rightFibrations_of_kanComplex q hq
  have hr : HasSimplicialHomotopyInverse r :=
    (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hj p hp
  have hw : HasSimplicialHomotopyInverse (pullback.snd r q) :=
    hasSimplicialHomotopyInverse_pullback_snd_of_fibration r q hr
  let pb := (isPullback_sharpMapOverPrecomp_of_isPushout sq E).flip
  let : (pullback r q).KanComplex := by
    let : HomotopicalAlgebra.Fibration (pullback.fst r q) := kanFibration_pullback_fst r q
    exact HomotopicalAlgebra.isFibrant_of_fibration (pullback.fst r q)
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  have h := pb.isoPullback_hom_snd
  rw [← h, Functor.map_comp]
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hw
  infer_instance

end

end HigherToposTheory.MarkedSSet
