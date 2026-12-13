module

public import HigherToposTheory.Chapter1.CoherentRealizationJoin
public import HigherToposTheory.Chapter2.PointBaseStraightening
public import HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import HigherToposTheory.Chapter2.SimplicialJoinSlice
import LeanFormalizations.Quasicategories.EnrichedJoinExtension
import Mathlib.CategoryTheory.Adjunction.Unique
import all HigherToposTheory.Chapter1.CoherentRealization

/-!
# Straightening over an ordinal

The ordinal on the right of the canonical augmentation in HTT Lemma 2.2.3.1
has constant simplicial homs. The augmentation forgets the flag of subsets
and keeps the unique ordinary arrow between its endpoints.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories (EnrichedJoin existsUnique_enrichedFactor existsUnique_enrichedExtension)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev constantCategory (C : Cat.{u, u}) : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} :=
  (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj C

private abbrev constantCategoryObjects (C : Cat.{u, u}) : FixedObjects (constantCategory C) where
  Obj := C
  objEquiv _ := Equiv.refl C
  naturality _ _ := rfl

/-- The simplicial enrichment with constant homs given by the ordinary hom sets. -/
def discreteSimplicialCategory (C : Cat.{u, u}) : SmallSimplicialCategory.{u} :=
  simplicialCategoryOfFixedObjects (constantCategoryObjects C)

private abbrev thickeningCategory (J : Type u) [LinearOrder J] : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (SimplicialThickening J)

private def thickeningToOrdinalAtDegree (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ) :
    degreeCat (thickeningCategory J) d ⥤ J where
  obj x := (show SimplicialThickening J from x).as
  map {x y} f := by
    let p : (nerve (SimplicialThickening.Path x.as y.as)).obj d := f
    exact homOfLE (SimplicialThickening.Path.le (p.obj 0))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def thickeningToOrdinalDegrees (J : Type u) [LinearOrder J] :
    degreewiseCategories.obj (thickeningCategory J) ⟶ constantCategory (Cat.of J) where
  app d := (thickeningToOrdinalAtDegree J d).toCatHom
  naturality _ _ _ := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro X Y f
    change @Eq ((show J from X.as) ⟶ (show J from Y.as)) _ _
    exact Subsingleton.elim _ _

/-- The simplicial augmentation of an ordinal thickening, acting in every hom degree. -/
def thickeningToOrdinal (J : Type u) [LinearOrder J] :
    EnrichedCat.of SSet.{u} (SimplicialThickening J) ⟶ discreteSimplicialCategory (Cat.of J) :=
  degreewiseCategoriesFullyFaithful.preimage
    (thickeningToOrdinalDegrees J ≫ (degreewiseCategoryOfFixedObjectsIso (constantCategoryObjects (Cat.of J))).inv)

/-- The augmentation of `C[Δ[n]]` to the discrete simplicial category `[n]`. -/
def coherentRealizationOrdinalAugmentation (n : ℕ) :
    coherentRealization.obj (Δ[n] : SSet.{u}) ⟶
      discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1)))) :=
  (coherentRealizationStdSimplexIso.app ⦋n⦌).hom ≫ thickeningToOrdinal (ULift.{u} (Fin (n + 1)))

/-- The standard final face whose first vertex is `r`. Its degree is `n - r`. -/
def ordinalFinalFace {n : ℕ} (r : Fin (n + 1)) :
    (Δ[n - r.val] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom {
    toFun i := ⟨r.val + i.val, by have := i.isLt; have := r.isLt; omega⟩
    monotone' _ _ h := Nat.add_le_add_left h r.val })

private abbrev coneBaseInclusion (X : SSet.{u}) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl X (Δ[0] : SSet.{u})
private abbrev ordinalBase {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :=
  coherentRealization.map p ≫ coherentRealizationOrdinalAugmentation n

/-- The actual enriched pushout defining the ordinal straightening diagram. -/
def ordinalStraighteningCategory {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    SmallSimplicialCategory.{u} :=
  pushout (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)

/-- The image of an original ordinal object in the pushout defining straightening. -/
def ordinalStraighteningVertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) : ordinalStraighteningCategory p :=
  (pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)).obj (ULift.up r)

/-- The image of the appended cone point in the same enriched pushout. -/
def ordinalStraighteningApex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    ordinalStraighteningCategory p :=
  let point := coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)
  let conePoint := (coherentRealization.map
    (LeanFormalizations.Quasicategories.simplicialJoinInr X (Δ[0] : SSet.{u}))).obj point
  (pushout.inl (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)).obj conePoint

/-- The straightening value at the ordinal label `r`, indexed by `n-r` in the opposite order. -/
abbrev ordinalStraightening {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) : SSet.{u} :=
  ordinalStraighteningVertex p r ⟶[SSet.{u}] ordinalStraighteningApex p

private def fullSimplicialSubcategory (C : SmallSimplicialCategory.{u}) (P : C → Prop) :
    SmallSimplicialCategory.{u} :=
  letI : EnrichedCategory SSet.{u} {x : C // P x} :=
    { Hom x y := x.val ⟶[SSet.{u}] y.val
      id x := eId SSet.{u} x.val
      comp x y z := eComp SSet.{u} x.val y.val z.val
      id_comp x y := e_id_comp SSet.{u} x.val y.val
      comp_id x y := e_comp_id SSet.{u} x.val y.val
      assoc w x y z := e_assoc SSet.{u} w.val x.val y.val z.val }
  EnrichedCat.of SSet.{u} {x : C // P x}

private def fullSimplicialInclusion (C : SmallSimplicialCategory.{u}) (P : C → Prop) :
    fullSimplicialSubcategory C P ⟶ C where
  obj x := x.val
  map _ _ := 𝟙 _
  map_id x := (EnrichedFunctor.id SSet.{u} C).map_id x.val
  map_comp x y z := (EnrichedFunctor.id SSet.{u} C).map_comp x.val y.val z.val

private abbrev pullbackBlock {A B D : SmallSimplicialCategory.{u}} (a : A ⟶ D) (j : B ⟶ D) :=
  fullSimplicialSubcategory A fun x ↦ a.obj x ∈ Set.range j.obj

private abbrev pullbackBlockInclusion {A B D : SmallSimplicialCategory.{u}} (a : A ⟶ D) (j : B ⟶ D) :
    pullbackBlock a j ⟶ A :=
  fullSimplicialInclusion A _

private theorem existsUnique_pullbackBlockProjection {A B D : SmallSimplicialCategory.{u}}
    (a : A ⟶ D) (j : B ⟶ D) (hi : Function.Injective j.obj) (hf : ∀ x y, IsIso (j.map x y)) :
    ∃! F : pullbackBlock a j ⟶ B, F ≫ j = pullbackBlockInclusion a j ≫ a :=
  existsUnique_enrichedFactor j hi hf (pullbackBlockInclusion a j ≫ a) (fun x ↦ x.property)

private def pullbackBlockMap {A A' B D : SmallSimplicialCategory.{u}} {a : A ⟶ D} {a' : A' ⟶ D}
    (j : B ⟶ D) (f : A ⟶ A') (h : f ≫ a' = a) : pullbackBlock a j ⟶ pullbackBlock a' j where
  obj x := ⟨f.obj x.val, by
    have w : a'.obj (f.obj x.val) = a.obj x.val := congrArg (fun k : A ⟶ D ↦ k.obj x.val) h
    change a'.obj (f.obj x.val) ∈ Set.range j.obj
    rw [w]
    exact x.property⟩
  map x y := f.map x.val y.val
  map_id x := f.map_id x.val
  map_comp x y z := f.map_comp x.val y.val z.val

private theorem pullbackBlockMap_comp_inclusion {A A' B D : SmallSimplicialCategory.{u}}
    {a : A ⟶ D} {a' : A' ⟶ D} (j : B ⟶ D) (f : A ⟶ A') (h : f ≫ a' = a) :
    pullbackBlockMap j f h ≫ pullbackBlockInclusion a' j = pullbackBlockInclusion a j ≫ f := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

section JoinBlocks

variable {A L R : SmallSimplicialCategory.{u}}
  (a : A ⟶ simplicialCategoryJoin L R)

private abbrev leftBlock (a : A ⟶ simplicialCategoryJoin L R) : SmallSimplicialCategory.{u} :=
  pullbackBlock a (simplicialCategoryJoinInl L R)

private abbrev rightBlock (a : A ⟶ simplicialCategoryJoin L R) : SmallSimplicialCategory.{u} :=
  pullbackBlock a (simplicialCategoryJoinInr L R)
private abbrev leftBlockInclusion : leftBlock a ⟶ A := pullbackBlockInclusion a _
private abbrev rightBlockInclusion : rightBlock a ⟶ A := pullbackBlockInclusion a _

private theorem existsUnique_leftBlockProjection :
    ∃! p : leftBlock a ⟶ L, p ≫ simplicialCategoryJoinInl L R = leftBlockInclusion a ≫ a :=
  existsUnique_pullbackBlockProjection a _ (fun _ _ h ↦ EnrichedJoin.left.inj h)
    (EnrichedJoin.simplicialPresentation L R).left

private theorem existsUnique_rightBlockProjection :
    ∃! p : rightBlock a ⟶ R, p ≫ simplicialCategoryJoinInr L R = rightBlockInclusion a ≫ a :=
  existsUnique_pullbackBlockProjection a _ (fun _ _ h ↦ EnrichedJoin.right.inj h)
    (EnrichedJoin.simplicialPresentation L R).right

private def leftBlockProjection : leftBlock a ⟶ L := (existsUnique_leftBlockProjection a).choose
private def rightBlockProjection : rightBlock a ⟶ R := (existsUnique_rightBlockProjection a).choose

private theorem leftBlockProjection_comp :
    leftBlockProjection a ≫ simplicialCategoryJoinInl L R = leftBlockInclusion a ≫ a :=
  (existsUnique_leftBlockProjection a).choose_spec.1

private theorem rightBlockProjection_comp :
    rightBlockProjection a ≫ simplicialCategoryJoinInr L R = rightBlockInclusion a ≫ a :=
  (existsUnique_rightBlockProjection a).choose_spec.1

private theorem joinBlockObjects : Function.Bijective
    (Sum.elim (leftBlockInclusion a).obj (rightBlockInclusion a).obj) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        obtain ⟨j, hj⟩ := x.property
        obtain ⟨k, hk⟩ := y.property
        have bad := hj.trans ((congrArg a.obj h).trans hk.symm)
        change (EnrichedJoin.left j : EnrichedJoin L R) = EnrichedJoin.right k at bad
        cases bad
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨j, hj⟩ := x.property
        obtain ⟨k, hk⟩ := y.property
        have bad := hj.trans ((congrArg a.obj h).trans hk.symm)
        change (EnrichedJoin.right j : EnrichedJoin L R) = EnrichedJoin.left k at bad
        cases bad
      | inr y => exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    cases h : a.obj x with
    | left j => exact ⟨.inl ⟨x, ⟨j, h.symm⟩⟩, rfl⟩
    | right j => exact ⟨.inr ⟨x, ⟨j, h.symm⟩⟩, rfl⟩

private def joinBlockBackward (y : rightBlock a) (x : leftBlock a) :
    IsInitial ((rightBlockInclusion a).obj y ⟶[SSet.{u}] (leftBlockInclusion a).obj x) := by
  let j := y.property.choose
  let k := x.property.choose
  have hj : (simplicialCategoryJoinInr L R).obj j = a.obj y.val := y.property.choose_spec
  have hk : (simplicialCategoryJoinInl L R).obj k = a.obj x.val := x.property.choose_spec
  apply IsInitial.ofStrict (a.map y.val x.val)
  rw [← hj, ← hk]
  exact (EnrichedJoin.simplicialPresentation L R).backward j k

private theorem existsUnique_extendJoinBlocks {L' R' : SmallSimplicialCategory.{u}}
    (fl : leftBlock a ⟶ L') (fr : rightBlock a ⟶ R') :
    ∃! f : A ⟶ simplicialCategoryJoin L' R',
      leftBlockInclusion a ≫ f = fl ≫ simplicialCategoryJoinInl L' R' ∧
      rightBlockInclusion a ≫ f = fr ≫ simplicialCategoryJoinInr L' R' :=
  existsUnique_enrichedExtension _ _ (joinBlockObjects a)
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
    (joinBlockBackward a) _ _
    (fun x y ↦ (EnrichedJoin.simplicialPresentation L' R').forward (fl.obj x) (fr.obj y))

private abbrev joinRightMap (L : SmallSimplicialCategory.{u})
    {R D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    simplicialCategoryJoin L D ⟶ simplicialCategoryJoin L R :=
  EnrichedJoin.mapPair SSet.{u} (𝟙 L) d

private theorem joinRightMap_left {D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    simplicialCategoryJoinInl L D ≫ joinRightMap L d = simplicialCategoryJoinInl L R := by
  have h := EnrichedJoin.inclLeft_comp_mapPair SSet.{u} (𝟙 L) d
  change _ = (𝟙 L : L ⟶ L) ≫ simplicialCategoryJoinInl L R at h
  exact h.trans (Category.id_comp _)

private theorem joinRightMap_right {D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    simplicialCategoryJoinInr L D ≫ joinRightMap L d = d ≫ simplicialCategoryJoinInr L R :=
  EnrichedJoin.inclRight_comp_mapPair SSet.{u} (𝟙 L) d

private theorem joinLift_restrictLeft {D : SmallSimplicialCategory.{u}} (d : D ⟶ R)
    (f : A ⟶ simplicialCategoryJoin L D) (hf : f ≫ joinRightMap L d = a) :
    leftBlockInclusion a ≫ f = leftBlockProjection a ≫ simplicialCategoryJoinInl L D := by
  let F := leftBlockInclusion a ≫ f
  have w : F ≫ joinRightMap L d = leftBlockInclusion a ≫ a := by simp [F, hf]
  have lands (x : leftBlock a) : ∃ z, (simplicialCategoryJoinInl L D).obj z = F.obj x := by
    cases h : F.obj x with
    | left z => exact ⟨z, rfl⟩
    | right z =>
      obtain ⟨k, hk⟩ := x.property
      have bad := congrArg (fun G : leftBlock a ⟶ simplicialCategoryJoin L R ↦ G.obj x) w
      change (joinRightMap L d).obj (F.obj x) = a.obj x.val at bad
      rw [h, ← hk] at bad
      change (EnrichedJoin.right (d.obj z) : EnrichedJoin L R) = EnrichedJoin.left k at bad
      cases bad
  obtain ⟨g, hg, _⟩ := existsUnique_enrichedFactor (simplicialCategoryJoinInl L D)
    (fun _ _ h ↦ EnrichedJoin.left.inj h) (EnrichedJoin.simplicialPresentation L D).left F lands
  change g ≫ simplicialCategoryJoinInl L D = F at hg
  have wg : g ≫ simplicialCategoryJoinInl L R = leftBlockInclusion a ≫ a := by
    rw [← joinRightMap_left d, ← Category.assoc, hg, w]
  have eq := (existsUnique_leftBlockProjection a).unique wg (leftBlockProjection_comp a)
  rw [← eq, hg]

private theorem existsUnique_rightJoinLift {D : SmallSimplicialCategory.{u}} (d : D ⟶ R)
    (g : rightBlock a ⟶ D) (hg : g ≫ d = rightBlockProjection a) :
    ∃! f : A ⟶ simplicialCategoryJoin L D,
      f ≫ joinRightMap L d = a ∧ rightBlockInclusion a ≫ f = g ≫ simplicialCategoryJoinInr L D := by
  obtain ⟨f, ⟨fl, fr⟩, hf⟩ := existsUnique_extendJoinBlocks a (leftBlockProjection a) g
  have w : f ≫ joinRightMap L d = a := by
    apply (existsUnique_extendJoinBlocks a (leftBlockProjection a) (rightBlockProjection a)).unique
    · constructor
      · rw [← Category.assoc, fl, Category.assoc, joinRightMap_left]
      · rw [← Category.assoc, fr, Category.assoc, joinRightMap_right, ← Category.assoc, hg]
    · exact ⟨(leftBlockProjection_comp a).symm, (rightBlockProjection_comp a).symm⟩
  exact ⟨f, ⟨w, fr⟩, fun e he ↦ hf e ⟨joinLift_restrictLeft a d e he.1, he.2⟩⟩

private abbrev rightBlockFunctor (L R : SmallSimplicialCategory.{u}) :
    Over (simplicialCategoryJoin L R) ⥤ Over R where
  obj X := Over.mk (rightBlockProjection X.hom)
  map {X Y} f := Over.homMk (pullbackBlockMap (simplicialCategoryJoinInr L R) f.left (Over.w f)) (by
    change _ ≫ rightBlockProjection Y.hom = rightBlockProjection X.hom
    apply (existsUnique_rightBlockProjection X.hom).unique _ (rightBlockProjection_comp X.hom)
    rw [Category.assoc, rightBlockProjection_comp, ← Category.assoc, pullbackBlockMap_comp_inclusion,
      Category.assoc, Over.w f])
  map_id X := by
    apply Over.OverMorphism.ext
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact Category.comp_id _
  map_comp f g := by
    apply Over.OverMorphism.ext
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact Category.comp_id _

private theorem joinRightMap_comp (L : SmallSimplicialCategory.{u})
    {B D E : SmallSimplicialCategory.{u}} (f : B ⟶ D) (g : D ⟶ E) :
    joinRightMap L (f ≫ g) = joinRightMap L f ≫ joinRightMap L g := by
  have h := EnrichedJoin.mapPair_comp SSet.{u} (𝟙 L) f (𝟙 L) g
  change EnrichedJoin.mapPair SSet.{u} ((𝟙 L : L ⟶ L) ≫ 𝟙 L) (f ≫ g) = _ at h
  rw [Category.id_comp] at h
  exact h

private abbrev joinRightFunctor (L R : SmallSimplicialCategory.{u}) :
    Over R ⥤ Over (simplicialCategoryJoin L R) where
  obj X := Over.mk (joinRightMap L X.hom)
  map f := Over.homMk (joinRightMap L f.left) (by
    dsimp
    rw [← joinRightMap_comp, Over.w f])
  map_id X := by
    apply Over.OverMorphism.ext
    exact EnrichedJoin.mapPair_id SSet.{u} L X.left
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact joinRightMap_comp L f.left g.left

private theorem existsUnique_rightJoinRestriction {D : SmallSimplicialCategory.{u}} (d : D ⟶ R)
    (f : A ⟶ simplicialCategoryJoin L D) (hf : f ≫ joinRightMap L d = a) :
    ∃! g : rightBlock a ⟶ D,
      g ≫ d = rightBlockProjection a ∧ rightBlockInclusion a ≫ f = g ≫ simplicialCategoryJoinInr L D := by
  let F := rightBlockInclusion a ≫ f
  have w : F ≫ joinRightMap L d = rightBlockInclusion a ≫ a := by simp [F, hf]
  have lands (x : rightBlock a) : ∃ z, (simplicialCategoryJoinInr L D).obj z = F.obj x := by
    cases h : F.obj x with
    | left z =>
      obtain ⟨k, hk⟩ := x.property
      have bad := congrArg (fun G : rightBlock a ⟶ simplicialCategoryJoin L R ↦ G.obj x) w
      change (joinRightMap L d).obj (F.obj x) = a.obj x.val at bad
      rw [h, ← hk] at bad
      change (EnrichedJoin.left z : EnrichedJoin L R) = EnrichedJoin.right k at bad
      cases bad
    | right z => exact ⟨z, rfl⟩
  have hfactor := existsUnique_enrichedFactor (simplicialCategoryJoinInr L D)
    (fun _ _ h ↦ EnrichedJoin.right.inj h) (EnrichedJoin.simplicialPresentation L D).right F lands
  obtain ⟨g, hg, huniq⟩ := hfactor
  change g ≫ simplicialCategoryJoinInr L D = F at hg
  have wg : (g ≫ d) ≫ simplicialCategoryJoinInr L R = rightBlockInclusion a ≫ a := by
    rw [Category.assoc, ← joinRightMap_right, ← Category.assoc, hg, w]
  have eq := (existsUnique_rightBlockProjection a).unique wg (rightBlockProjection_comp a)
  exact ⟨g, ⟨eq, hg.symm⟩, fun e he ↦ huniq e he.2.symm⟩

private def rightJoinLift (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (g : (rightBlockFunctor L R).obj X ⟶ Y) :
    X ⟶ (joinRightFunctor L R).obj Y :=
  let h := existsUnique_rightJoinLift X.hom Y.hom g.left (Over.w g)
  Over.homMk h.choose h.choose_spec.1.1

private theorem rightJoinLift_spec (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (g : (rightBlockFunctor L R).obj X ⟶ Y) :
    rightBlockInclusion X.hom ≫ (rightJoinLift L R g).left = g.left ≫ simplicialCategoryJoinInr L Y.left :=
  (existsUnique_rightJoinLift X.hom Y.hom g.left (Over.w g)).choose_spec.1.2

private def rightJoinRestriction (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (f : X ⟶ (joinRightFunctor L R).obj Y) :
    (rightBlockFunctor L R).obj X ⟶ Y :=
  let h := existsUnique_rightJoinRestriction X.hom Y.hom f.left (Over.w f)
  Over.homMk h.choose h.choose_spec.1.1

private theorem rightJoinRestriction_spec (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (f : X ⟶ (joinRightFunctor L R).obj Y) :
    rightBlockInclusion X.hom ≫ f.left = (rightJoinRestriction L R f).left ≫ simplicialCategoryJoinInr L Y.left :=
  (existsUnique_rightJoinRestriction X.hom Y.hom f.left (Over.w f)).choose_spec.1.2

private def rightBlockHomEquiv (L R : SmallSimplicialCategory.{u})
    (X : Over (simplicialCategoryJoin L R)) (Y : Over R) :
    ((rightBlockFunctor L R).obj X ⟶ Y) ≃ (X ⟶ (joinRightFunctor L R).obj Y) where
  toFun := rightJoinLift L R
  invFun := rightJoinRestriction L R
  left_inv g := by
    apply Over.OverMorphism.ext
    apply (existsUnique_rightJoinRestriction X.hom Y.hom (rightJoinLift L R g).left (Over.w _)).unique
    · exact ⟨Over.w _, rightJoinRestriction_spec L R _⟩
    · exact ⟨Over.w _, rightJoinLift_spec L R _⟩
  right_inv f := by
    apply Over.OverMorphism.ext
    apply (existsUnique_rightJoinLift X.hom Y.hom (rightJoinRestriction L R f).left (Over.w _)).unique
    · exact ⟨Over.w _, rightJoinLift_spec L R _⟩
    · exact ⟨Over.w _, rightJoinRestriction_spec L R _⟩

private def rightBlockAdjunction (L R : SmallSimplicialCategory.{u}) :
    rightBlockFunctor L R ⊣ joinRightFunctor L R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := rightBlockHomEquiv L R
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply Over.OverMorphism.ext
      change (rightJoinRestriction L R (f ≫ g)).left =
        (((rightBlockFunctor L R).map f) ≫ rightJoinRestriction L R g).left
      apply (existsUnique_rightJoinRestriction X'.hom Y.hom (f ≫ g).left (Over.w _)).unique
      · exact ⟨Over.w _, rightJoinRestriction_spec L R _⟩
      · refine ⟨Over.w (((rightBlockFunctor L R).map f) ≫ rightJoinRestriction L R g), ?_⟩
        have h : ((rightBlockFunctor L R).map f).left ≫ rightBlockInclusion X.hom =
            rightBlockInclusion X'.hom ≫ f.left :=
          pullbackBlockMap_comp_inclusion _ f.left (Over.w f)
        change rightBlockInclusion X'.hom ≫ f.left ≫ g.left =
          (((rightBlockFunctor L R).map f).left ≫ (rightJoinRestriction L R g).left) ≫ _
        rw [← Category.assoc, ← h, Category.assoc, rightJoinRestriction_spec L R g, Category.assoc]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply Over.OverMorphism.ext
      change (rightJoinLift L R (f ≫ g)).left = (rightJoinLift L R f ≫ (joinRightFunctor L R).map g).left
      apply (existsUnique_rightJoinLift X.hom Y'.hom (f ≫ g).left (Over.w _)).unique
      · exact ⟨Over.w _, rightJoinLift_spec L R _⟩
      · refine ⟨Over.w (rightJoinLift L R f ≫ (joinRightFunctor L R).map g), ?_⟩
        change rightBlockInclusion X.hom ≫ (rightJoinLift L R f).left ≫ joinRightMap L g.left =
          (f.left ≫ g.left) ≫ _
        rw [← Category.assoc, rightJoinLift_spec L R f, Category.assoc, joinRightMap_right, Category.assoc] }

end JoinBlocks

local notation "nerveJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "nerveJoinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private abbrev smallNerve := simplicialNerveFunctor.{u}

private def bundledNerveJoinIso (L R : SmallSimplicialCategory.{u}) :
    smallNerve.obj (simplicialCategoryJoin L R) ≅ nerveJoin (smallNerve.obj L) (smallNerve.obj R) :=
  simplicialNerveJoinIso (ForgetEnrichment SSet.{u} L) (ForgetEnrichment SSet.{u} R)

private theorem bundledNerveJoinIso_right (L R : SmallSimplicialCategory.{u}) :
    nerveJoinInr (smallNerve.obj L) (smallNerve.obj R) ≫ (bundledNerveJoinIso L R).inv =
      smallNerve.map (simplicialCategoryJoinInr L R) :=
  LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inr
    (ForgetEnrichment SSet.{u} L) (ForgetEnrichment SSet.{u} R)

private theorem bundledNerveJoinIso_right_naturality (L : SmallSimplicialCategory.{u})
    {R D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    smallNerve.map (joinRightMap L d) ≫ (bundledNerveJoinIso L R).hom =
      (bundledNerveJoinIso L D).hom ≫ simplicialJoinMapRight (smallNerve.obj L) (smallNerve.map d) := by
  have h := LeanFormalizations.Quasicategories.simplicialNerveJoinIso_naturality
    (C := ForgetEnrichment SSet.{u} L) (D := ForgetEnrichment SSet.{u} D)
    (E := ForgetEnrichment SSet.{u} L) (F := ForgetEnrichment SSet.{u} R) (𝟙 L) d
  change _ = _ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (smallNerve.map (𝟙 L) ×ₘ smallNerve.map d) at h
  rw [smallNerve.map_id] at h
  exact h

private abbrev realizeOver (C : SmallSimplicialCategory.{u}) : Over (smallNerve.obj C) ⥤ Over C :=
  Over.post coherentRealization ⋙ Over.map (coherentRealizationAdjunction.counit.app C)

private abbrev nerveOver (C : SmallSimplicialCategory.{u}) : Over C ⥤ Over (smallNerve.obj C) :=
  Over.post smallNerve

private abbrev realizeOverAdjunction (C : SmallSimplicialCategory.{u}) : realizeOver C ⊣ nerveOver C :=
  Over.postAdjunctionRight coherentRealizationAdjunction

private def nerveJoinRightOverIso (L R : SmallSimplicialCategory.{u}) :
    joinRightFunctor L R ⋙ nerveOver (simplicialCategoryJoin L R) ⋙ Over.map (bundledNerveJoinIso L R).hom ≅
      nerveOver R ⋙ simplicialJoinRightOver (smallNerve.obj L) (smallNerve.obj R) :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (bundledNerveJoinIso L X.left)
    ((bundledNerveJoinIso_right_naturality L X.hom).symm)) (by
      intro X Y f
      apply Over.OverMorphism.ext
      exact bundledNerveJoinIso_right_naturality L f.left)

private abbrev simplicialThenRealizeRight (L R : SmallSimplicialCategory.{u}) :
    Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R)) ⥤ Over R :=
  Over.pullback (nerveJoinInr (smallNerve.obj L) (smallNerve.obj R)) ⋙ realizeOver R

private abbrev realizeThenEnrichedRight (L R : SmallSimplicialCategory.{u}) :
    Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R)) ⥤ Over R :=
  (Over.map (bundledNerveJoinIso L R).inv ⋙ realizeOver (simplicialCategoryJoin L R)) ⋙ rightBlockFunctor L R

private abbrev simplicialThenRealizeAdjunction (L R : SmallSimplicialCategory.{u}) :
    simplicialThenRealizeRight L R ⊣ nerveOver R ⋙ simplicialJoinRightOver (smallNerve.obj L) (smallNerve.obj R) :=
  (simplicialJoinRightOverAdjunction (smallNerve.obj L) (smallNerve.obj R)).comp (realizeOverAdjunction R)

private abbrev realizeThenEnrichedAdjunction (L R : SmallSimplicialCategory.{u}) :
    realizeThenEnrichedRight L R ⊣ nerveOver R ⋙ simplicialJoinRightOver (smallNerve.obj L) (smallNerve.obj R) :=
  let changeBase := (Over.mapIso (bundledNerveJoinIso L R).symm).toAdjunction
  ((changeBase.comp (realizeOverAdjunction (simplicialCategoryJoin L R))).comp (rightBlockAdjunction L R)).ofNatIsoRight
    (nerveJoinRightOverIso L R)

private def coherentRealizationRightBlockIso (L R : SmallSimplicialCategory.{u}) :
    simplicialThenRealizeRight L R ≅ realizeThenEnrichedRight L R :=
  (simplicialThenRealizeAdjunction L R).leftAdjointUniq (realizeThenEnrichedAdjunction L R)

private abbrev realizedJoinBase (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) : Over (simplicialCategoryJoin L R) :=
  (realizeOver (simplicialCategoryJoin L R)).obj ((Over.map (bundledNerveJoinIso L R).inv).obj X)

private abbrev nerveJoinRightInclusion (L R : SmallSimplicialCategory.{u}) :=
  nerveJoinInr (smallNerve.obj L) (smallNerve.obj R)

private theorem realizeRightPullback_fst (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) ≫ (realizedJoinBase L R X).hom =
      ((simplicialThenRealizeRight L R).obj X).hom ≫ simplicialCategoryJoinInr L R := by
  have hb : (pullback.fst X.hom (nerveJoinRightInclusion L R) ≫ X.hom) ≫ (bundledNerveJoinIso L R).inv =
      pullback.snd X.hom (nerveJoinRightInclusion L R) ≫ smallNerve.map (simplicialCategoryJoinInr L R) := by
    rw [pullback.condition, Category.assoc, bundledNerveJoinIso_right]
  change coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) ≫
      (coherentRealization.map (X.hom ≫ (bundledNerveJoinIso L R).inv) ≫
        coherentRealizationAdjunction.counit.app (simplicialCategoryJoin L R)) =
    (coherentRealization.map (pullback.snd X.hom (nerveJoinRightInclusion L R)) ≫
      coherentRealizationAdjunction.counit.app R) ≫ simplicialCategoryJoinInr L R
  have hc := coherentRealizationAdjunction.counit_naturality (simplicialCategoryJoinInr L R)
  change coherentRealization.map (smallNerve.map (simplicialCategoryJoinInr L R)) ≫
    coherentRealizationAdjunction.counit.app (simplicialCategoryJoin L R) = _ at hc
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Category.assoc, hb,
    CategoryTheory.Functor.map_comp, Category.assoc, hc, Category.assoc]

private theorem existsUnique_realizeRightBlockComparison (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    ∃! f : ((simplicialThenRealizeRight L R).obj X).left ⟶ rightBlock (realizedJoinBase L R X).hom,
      f ≫ rightBlockInclusion (realizedJoinBase L R X).hom =
        coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) := by
  apply existsUnique_enrichedFactor (rightBlockInclusion (realizedJoinBase L R X).hom)
    (fun _ _ h ↦ Subtype.ext h) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
  intro x
  let z := ((simplicialThenRealizeRight L R).obj X).hom.obj x
  exact ⟨⟨_, z, (congrArg (fun G ↦ G.obj x) (realizeRightPullback_fst L R X)).symm⟩, rfl⟩

private theorem rightBlockAdjunction_unit_restriction (L R : SmallSimplicialCategory.{u})
    (X : Over (simplicialCategoryJoin L R)) :
    rightBlockInclusion X.hom ≫ ((rightBlockAdjunction L R).unit.app X).left =
      simplicialCategoryJoinInr L (rightBlock X.hom) := by
  change _ ≫ (rightJoinLift L R (𝟙 ((rightBlockFunctor L R).obj X))).left = _
  rw [rightJoinLift_spec]
  exact Category.id_comp _

private theorem realizeThenEnrichedAdjunction_unit_left (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    ((realizeThenEnrichedAdjunction L R).unit.app X).left =
      coherentRealizationAdjunction.unit.app X.left ≫
        smallNerve.map ((rightBlockAdjunction L R).unit.app (realizedJoinBase L R X)).left ≫
          (bundledNerveJoinIso L (rightBlock (realizedJoinBase L R X).hom)).hom := by
  change ((𝟙 _ ≫ coherentRealizationAdjunction.unit.app X.left) ≫
    smallNerve.map ((rightBlockAdjunction L R).unit.app (realizedJoinBase L R X)).left) ≫
      (bundledNerveJoinIso L (rightBlock (realizedJoinBase L R X).hom)).hom = _
  rw [Category.id_comp, Category.assoc]

private theorem realizesRightBlockIso_transpose (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    let A := realizedJoinBase L R X
    let B := rightBlock A.hom
    let i := ((rightBlockAdjunction L R).unit.app A).left
    let f := ((coherentRealizationRightBlockIso L R).hom.app X).left
    let t := pullback.fst X.hom (nerveJoinRightInclusion L R)
    (coherentRealization.map t) ≫ i = f ≫ simplicialCategoryJoinInr L B := by
  dsimp only
  have hm := Adjunction.homEquiv_leftAdjointUniq_hom_app (simplicialThenRealizeAdjunction L R)
    (realizeThenEnrichedAdjunction L R) X
  change (simplicialThenRealizeAdjunction L R).homEquiv _ _
    ((coherentRealizationRightBlockIso L R).hom.app X) = _ at hm
  dsimp only [simplicialThenRealizeAdjunction] at hm
  rw [Adjunction.comp_homEquiv] at hm
  change (simplicialJoinRightOverAdjunction (smallNerve.obj L) (smallNerve.obj R)).homEquiv _ _
    ((realizeOverAdjunction R).homEquiv _ _ ((coherentRealizationRightBlockIso L R).hom.app X)) = _ at hm
  have h := simplicialJoinRightOverAdjunction_homEquiv_restriction
    ((realizeOverAdjunction R).homEquiv _ _ ((coherentRealizationRightBlockIso L R).hom.app X))
  rw [hm] at h
  change pullback.fst _ _ ≫ ((realizeThenEnrichedAdjunction L R).unit.app X).left =
    ((realizeOverAdjunction R).homEquiv _ _ ((coherentRealizationRightBlockIso L R).hom.app X)).left ≫ _ at h
  rw [realizeThenEnrichedAdjunction_unit_left, Adjunction.homEquiv_unit] at h
  change _ = (coherentRealizationAdjunction.unit.app _ ≫
    smallNerve.map ((coherentRealizationRightBlockIso L R).hom.app X).left) ≫ _ at h
  have hh := congrArg (fun k ↦ k ≫ (bundledNerveJoinIso L (rightBlock (realizedJoinBase L R X).hom)).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
  let B := rightBlock (realizedJoinBase L R X).hom
  change _ = _ ≫ _ ≫ nerveJoinRightInclusion L B ≫ (bundledNerveJoinIso L B).inv at hh
  rw [bundledNerveJoinIso_right L B] at hh
  have hn := (coherentRealizationAdjunction.unit_naturality
    (pullback.fst X.hom (nerveJoinRightInclusion L R))).symm
  change _ ≫ coherentRealizationAdjunction.unit.app X.left =
    coherentRealizationAdjunction.unit.app _ ≫ smallNerve.map (coherentRealization.map _) at hn
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp]
  rw [← Category.assoc (pullback.fst X.hom (nerveJoinRightInclusion L R))
    (coherentRealizationAdjunction.unit.app X.left), hn, Category.assoc] at hh
  exact hh

private theorem realizesRightBlockIso_comp_inclusion (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    ((coherentRealizationRightBlockIso L R).hom.app X).left ≫ rightBlockInclusion (realizedJoinBase L R X).hom =
      coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) := by
  let A := realizedJoinBase L R X
  let B := rightBlock A.hom
  let f := ((coherentRealizationRightBlockIso L R).hom.app X).left
  obtain ⟨g, hg, _⟩ := existsUnique_realizeRightBlockComparison L R X
  have e : g ≫ simplicialCategoryJoinInr L B = f ≫ simplicialCategoryJoinInr L B := by
    calc
      _ = (g ≫ rightBlockInclusion A.hom) ≫ ((rightBlockAdjunction L R).unit.app A).left := by
        rw [Category.assoc, rightBlockAdjunction_unit_restriction]
      _ = _ := by rw [hg]; exact realizesRightBlockIso_transpose L R X
  have h := existsUnique_enrichedFactor (simplicialCategoryJoinInr L B)
    (fun _ _ eq ↦ EnrichedJoin.right.inj eq) (EnrichedJoin.simplicialPresentation L B).right
    (f ≫ simplicialCategoryJoinInr L B) (fun x ↦ ⟨f.obj x, rfl⟩)
  have eg := h.unique e rfl
  change f ≫ rightBlockInclusion A.hom = _
  rw [← eg, hg]

private def discreteSimplicialMap {C D : Cat.{u, u}} (F : C ⟶ D) :
    discreteSimplicialCategory C ⟶ discreteSimplicialCategory D :=
  degreewiseCategoriesFullyFaithful.preimage
    ((degreewiseCategoryOfFixedObjectsIso (constantCategoryObjects C)).hom ≫
      (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map F ≫
      (degreewiseCategoryOfFixedObjectsIso (constantCategoryObjects D)).inv)

private theorem discreteSimplicialMap_obj {C D : Cat.{u, u}} (F : C ⟶ D)
    (x : discreteSimplicialCategory C) : (discreteSimplicialMap F).obj x = F.toFunctor.obj x := by
  have h := degreewiseCategoriesFullyFaithful.map_preimage
    ((degreewiseCategoryOfFixedObjectsIso (constantCategoryObjects C)).hom ≫
      (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map F ≫
      (degreewiseCategoryOfFixedObjectsIso (constantCategoryObjects D)).inv)
  exact congrArg (fun η ↦ (η.app (op ⦋0⦌)).toFunctor.obj x) h

private theorem thickeningToOrdinal_obj (J : Type u) [LinearOrder J] (x : SimplicialThickening J) :
    (thickeningToOrdinal J).obj x = x.as := by
  have h := degreewiseCategoriesFullyFaithful.map_preimage
    (thickeningToOrdinalDegrees J ≫ (degreewiseCategoryOfFixedObjectsIso (constantCategoryObjects (Cat.of J))).inv)
  exact congrArg (fun η ↦ (η.app (op ⦋0⦌)).toFunctor.obj x) h

private abbrev discreteOrdinal (J : Type u) [LinearOrder J] := discreteSimplicialCategory (Cat.of J)

private def ordinalNerveSimplex (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ)
    (F : (smallNerve.obj (discreteOrdinal J)).obj d) : (nerve J).obj d := by
  let E : EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) ⟶
      discreteOrdinal J := F
  let j (i : Fin (d.unop.len + 1)) : J := E.obj ⟨⟨i⟩⟩
  have mono : Monotone j := by
    intro i k h
    let x : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))) := ⟨⟨i⟩⟩
    let y : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))) := ⟨⟨k⟩⟩
    let p := nerveEquiv.symm (thickeningEndpointPath x.as y.as h)
    exact leOfHom ((E.map x y).app (op ⦋0⦌) p)
  exact mono.functor

private def ordinalNerveSimplexInv (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ)
    (F : (nerve J).obj d) : (smallNerve.obj (discreteOrdinal J)).obj d :=
  let v : ULift.{u} (Fin (d.unop.len + 1)) ⥤ Fin (d.unop.len + 1) :=
    (show Monotone ULift.down from fun _ _ h ↦ h).functor
  thickeningToOrdinal _ ≫ discreteSimplicialMap (v ⋙ F).toCatHom

private def ordinalNerveSimplexEquiv (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ) :
    (smallNerve.obj (discreteOrdinal J)).obj d ≃ (nerve J).obj d where
  toFun := ordinalNerveSimplex J d
  invFun := ordinalNerveSimplexInv J d
  left_inv F := by
    refine EnrichedFunctor.ext _ (fun x ↦ ?_) fun x y ↦ ?_
    · change (discreteSimplicialMap _).obj ((thickeningToOrdinal _).obj x) = F.obj x
      rw [discreteSimplicialMap_obj]
      exact congrArg _ (thickeningToOrdinal_obj _ x)
    · ext n : 2
      ext t
      change @Eq (@Quiver.Hom J (inferInstance : Quiver J) (F.obj x) (F.obj y)) _ _
      exact (Preorder.subsingleton_hom (α := J) (F.obj x) (F.obj y)).elim _ _
  right_inv F := by
    apply nerve.ext_of_isThin
    funext x
    change (discreteSimplicialMap _).obj ((thickeningToOrdinal _).obj _) = _
    rw [discreteSimplicialMap_obj, thickeningToOrdinal_obj]
    rfl

private def discreteOrdinalNerveIso (J : Type u) [LinearOrder J] :
    smallNerve.obj (discreteOrdinal J) ≅ nerve J :=
  NatIso.ofComponents (fun d ↦ (ordinalNerveSimplexEquiv J d).toIso) (by
    intro m n α
    apply ConcreteCategory.hom_ext
    intro F
    apply nerve.ext_of_isThin
    rfl)

private abbrev lowerOrdinal {J : Type u} [LinearOrder J] (r : J) := {j : J // j < r}
private abbrev upperOrdinal {J : Type u} [LinearOrder J] (r : J) := {j : J // r ≤ j}

private abbrev lowerOrdinalInclusion {J : Type u} [LinearOrder J] (r : J) :
    discreteOrdinal (lowerOrdinal r) ⟶ discreteOrdinal J :=
  discreteSimplicialMap (show lowerOrdinal r ⥤ J from (show Monotone Subtype.val from fun _ _ h ↦ h).functor).toCatHom

private abbrev upperOrdinalInclusion {J : Type u} [LinearOrder J] (r : J) :
    discreteOrdinal (upperOrdinal r) ⟶ discreteOrdinal J :=
  discreteSimplicialMap (show upperOrdinal r ⥤ J from (show Monotone Subtype.val from fun _ _ h ↦ h).functor).toCatHom

private theorem lowerOrdinalInclusion_obj {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (lowerOrdinal r)) : (lowerOrdinalInclusion r).obj x = x.val :=
  discreteSimplicialMap_obj _ x

private theorem upperOrdinalInclusion_obj {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (upperOrdinal r)) : (upperOrdinalInclusion r).obj x = x.val :=
  discreteSimplicialMap_obj _ x

private theorem discreteOrdinalHomSubsingleton {J : Type u} [LinearOrder J] (x y : discreteOrdinal J)
    (d : SimplexCategoryᵒᵖ) : Subsingleton ((x ⟶[SSet.{u}] y).obj d) :=
  Preorder.subsingleton_hom (α := J) x y

private def discreteOrdinalHomTerminal {J : Type u} [LinearOrder J] {x y : discreteOrdinal J}
    (h : (show J from x) ≤ (show J from y)) : IsTerminal (x ⟶[SSet.{u}] y) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ ⟨fun _ ↦ ↾fun _ ↦ @homOfLE J _ x y h, ?_⟩) ?_
  · intro _ d _
    apply ConcreteCategory.hom_ext
    intro _
    exact (discreteOrdinalHomSubsingleton x y d).elim _ _
  · intro T f
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro _
    exact (discreteOrdinalHomSubsingleton x y d).elim _ _

private def discreteOrdinalHomInitial {J : Type u} [LinearOrder J] {x y : discreteOrdinal J}
    (h : (show J from y) < (show J from x)) : IsInitial (x ⟶[SSet.{u}] y) :=
  SSet.isInitialOfNotNonempty (fun ⟨f⟩ ↦ h.not_ge (@leOfHom J _ x y f))

private theorem discreteOrdinalEmbedding_full {J K : Type u} [LinearOrder J] [LinearOrder K]
    {f : J →o K} (hf : StrictMono f) (x y : discreteOrdinal J) :
    IsIso ((discreteSimplicialMap (f.monotone.functor.toCatHom)).map x y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun _ _ _ ↦ (discreteOrdinalHomSubsingleton x y d).elim _ _, fun q ↦ ?_⟩
  have hq : f (show J from x) ≤ f (show J from y) := by
    have hq := @leOfHom K _ ((discreteSimplicialMap (f.monotone.functor.toCatHom)).obj x)
      ((discreteSimplicialMap (f.monotone.functor.toCatHom)).obj y) q
    rw [discreteSimplicialMap_obj, discreteSimplicialMap_obj] at hq
    exact hq
  exact ⟨@homOfLE J _ x y (hf.le_iff_le.mp hq), (discreteOrdinalHomSubsingleton _ _ d).elim _ _⟩

private abbrev ordinalBlocks {J : Type u} [LinearOrder J] (r : J) :=
  simplicialCategoryJoin (discreteOrdinal (lowerOrdinal r)) (discreteOrdinal (upperOrdinal r))

private def ordinalBlocksComparison {J : Type u} [LinearOrder J] (r : J) :
    ordinalBlocks r ⟶ discreteOrdinal J :=
  EnrichedJoin.desc SSet.{u} (lowerOrdinalInclusion r) (upperOrdinalInclusion r) (by
    intro x y
    apply discreteOrdinalHomTerminal
    rw [lowerOrdinalInclusion_obj, upperOrdinalInclusion_obj]
    exact x.property.le.trans y.property)

private theorem ordinalBlocksComparison_left {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (lowerOrdinal r)) : (ordinalBlocksComparison r).obj (.left x) = x.val :=
  lowerOrdinalInclusion_obj r x

private theorem ordinalBlocksComparison_right {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (upperOrdinal r)) : (ordinalBlocksComparison r).obj (.right x) = x.val :=
  upperOrdinalInclusion_obj r x

private theorem ordinalBlocksComparison_bijective {J : Type u} [LinearOrder J] (r : J) :
    Function.Bijective (ordinalBlocksComparison r).obj := by
  constructor
  · rintro (x | x) (y | y) h
    · rw [ordinalBlocksComparison_left, ordinalBlocksComparison_left] at h
      exact congrArg EnrichedJoin.left (Subtype.ext h)
    · rw [ordinalBlocksComparison_left, ordinalBlocksComparison_right] at h
      exact (x.property.not_ge (h ▸ y.property)).elim
    · rw [ordinalBlocksComparison_right, ordinalBlocksComparison_left] at h
      exact (y.property.not_ge (h ▸ x.property)).elim
    · rw [ordinalBlocksComparison_right, ordinalBlocksComparison_right] at h
      exact congrArg EnrichedJoin.right (Subtype.ext h)
  · intro x
    by_cases h : (show J from x) < r
    · exact ⟨.left ⟨x, h⟩, ordinalBlocksComparison_left _ _⟩
    · exact ⟨.right ⟨x, le_of_not_gt h⟩, ordinalBlocksComparison_right _ _⟩

private theorem ordinalBlocksComparison_full {J : Type u} [LinearOrder J] (r : J) (x y : ordinalBlocks r) :
    IsIso ((ordinalBlocksComparison r).map x y) := by
  cases x with
  | left x =>
    cases y with
    | left y =>
      exact discreteOrdinalEmbedding_full (f := ⟨Subtype.val, fun _ _ h ↦ h⟩)
        (fun _ _ h ↦ h) x y
    | right y =>
      apply isIso_of_isTerminal (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_ SSet.{u}))
      apply discreteOrdinalHomTerminal
      rw [ordinalBlocksComparison_left, ordinalBlocksComparison_right]
      exact x.property.le.trans y.property
  | right x =>
    cases y with
    | left y =>
      apply isIso_of_isInitial (initialIsInitial : IsInitial (⊥_ SSet.{u}))
      apply discreteOrdinalHomInitial
      rw [ordinalBlocksComparison_left, ordinalBlocksComparison_right]
      exact y.property.trans_le x.property
    | right y =>
      exact discreteOrdinalEmbedding_full (f := ⟨Subtype.val, fun _ _ h ↦ h⟩)
        (fun _ _ h ↦ h) x y

private def ordinalBlocksIso {J : Type u} [LinearOrder J] (r : J) :
    ordinalBlocks r ≅ discreteOrdinal J := by
  let f := ordinalBlocksComparison r
  let hbij := ordinalBlocksComparison_bijective r
  let hfull := ordinalBlocksComparison_full r
  let hi := existsUnique_enrichedFactor f hbij.injective hfull (𝟙 (discreteOrdinal J)) hbij.surjective
  let g : discreteOrdinal J ⟶ ordinalBlocks r := hi.choose
  have hg : g ≫ f = 𝟙 _ := hi.choose_spec.1
  let hh := existsUnique_enrichedFactor f hbij.injective hfull f (fun x ↦ ⟨x, rfl⟩)
  have hcomp : (f ≫ g) ≫ f = f := by rw [Category.assoc, hg, Category.comp_id]
  have hid : (𝟙 (ordinalBlocks r)) ≫ f = f := Category.id_comp f
  have hfg : f ≫ g = 𝟙 _ := hh.unique hcomp hid
  exact ⟨f, g, hfg, hg⟩

private theorem coherentRealizationAdjunction_generator {X : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (F : coherentRealization.obj X ⟶ C) {d : SimplexCategory} (a : SSet.stdSimplex.obj d ⟶ X) :
    (coherentRealizationAdjunction.homEquiv X C F).app (op d) (SSet.yonedaEquiv a) =
      (coherentRealizationStdSimplexIso.app d).inv ≫ coherentRealization.map a ≫ F := by
  let adj := Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})
  have he := congrArg (fun g : X ⟶ smallNerve.obj C ↦ g.app (op d) (SSet.yonedaEquiv a))
    (Adjunction.homEquiv_ofNatIsoRight_apply adj restrictedNerveIso F)
  change (coherentRealizationAdjunction.homEquiv X C F).app (op d) (SSet.yonedaEquiv a) =
    ((adj.homEquiv X C F).app (op d) (SSet.yonedaEquiv a)).down at he
  let L := uliftYoneda.{u}.leftKanExtension cosimplicialThickening.{u}
  let F' : L.obj X ⟶ C := F
  have h := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u}) F' (SSet.yonedaEquiv a)
  have hh := congrArg ULift.down h
  change _ = (coherentRealizationStdSimplexIso.app d).inv ≫
    L.map (uliftYonedaEquiv.symm (SSet.yonedaEquiv a)) ≫ F' at hh
  rw [show uliftYonedaEquiv.symm (SSet.yonedaEquiv a) = a from SSet.yonedaEquiv.symm_apply_apply a] at hh
  exact he.trans hh

private theorem discreteOrdinalNerveIso_naturality {J K : Type u} [LinearOrder J] [LinearOrder K]
    (f : J ⥤ K) :
    smallNerve.map (discreteSimplicialMap f.toCatHom) ≫ (discreteOrdinalNerveIso K).hom =
      (discreteOrdinalNerveIso J).hom ≫ nerveMap f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro F
  apply nerve.ext_of_isThin
  funext i
  exact discreteSimplicialMap_obj f.toCatHom (F.obj ⟨⟨i⟩⟩)

private theorem ordinalAugmentation_mate (n : ℕ) :
    coherentRealizationAdjunction.homEquiv (Δ[n] : SSet.{u}) _ (coherentRealizationOrdinalAugmentation n) ≫
      (discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1)))).hom = (SSet.stdSimplex.isoNerve n).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  let a : d.unop ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv z
  have ha : SSet.yonedaEquiv (SSet.stdSimplex.map a) = z :=
    (SSet.yonedaEquiv_map a).trans (SSet.stdSimplex.objEquiv.symm_apply_apply z)
  have h := coherentRealizationAdjunction_generator (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.map a)
  have hn := (coherentRealizationStdSimplexIso.inv.naturality a).symm
  change (coherentRealizationStdSimplexIso.app d.unop).inv ≫
    coherentRealization.map (SSet.stdSimplex.map a) = cosimplicialThickening.map a ≫
      (coherentRealizationStdSimplexIso.app ⦋n⦌).inv at hn
  have hc : (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫ coherentRealizationOrdinalAugmentation n =
    thickeningToOrdinal (ULift.{u} (Fin (n + 1))) :=
    Iso.inv_hom_id_assoc _ _
  rw [ha, ← Category.assoc, hn, Category.assoc, hc] at h
  apply nerve.ext_of_isThin
  funext i
  change (((discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1)))).hom.app d)
    ((coherentRealizationAdjunction.homEquiv (Δ[n] : SSet.{u}) _ (coherentRealizationOrdinalAugmentation n)).app d z)).obj i = _
  rw [h]
  exact thickeningToOrdinal_obj _ _

end

end HigherToposTheory
