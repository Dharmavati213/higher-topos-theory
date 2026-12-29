module

public import HigherToposTheory.Chapter4.RelativeFatJoin
import HigherToposTheory.Chapter4.FatUndercategory
public import LeanFormalizations.Quasicategories.SimplicialSliceExponentials
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Parametrized fat undercategories

The relative fat undercategory of `p : K ⟶ Y` over `S` represents maps out of
`K ⋄ₛ Z` whose restriction to `K` is `p`. Its cylinder data are encoded in a
slice exponential, with both endpoints imposed by a pullback.
See [HTT §4.2.2, printed pp. 242–243](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=260).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (simplicialSliceMonoidalClosed)
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory simplicialSliceMonoidalClosed

open RelativeFatJoin (pairs first second cylinder cylinderOver)

variable {S : SSet.{u}} {K Y Z : Over S}

private abbrev intervalProduct (K : Over S) : Over S :=
  Over.mk (fst K.left (Δ[1] : SSet.{u}) ≫ K.hom)

private def endpointMap (i : Fin 2) (X : SSet.{u}) : X ⟶ X ⊗ Δ[1] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

private def endpoint (i : Fin 2) (K : Over S) : K ⟶ intervalProduct K :=
  Over.homMk (endpointMap i K.left) (by simp [endpointMap])

/-- Move the interval factor past the variable input in the actual join cylinder. -/
private def cylinderIso (K Z : Over S) : cylinderOver K Z ≅ intervalProduct K ⊗ Z := by
  let m : cylinder K Z ⟶ (intervalProduct K ⊗ Z).left :=
    pullback.lift (lift (fst _ _ ≫ first K Z) (snd _ _)) (fst _ _ ≫ second K Z) (by
      simp [Category.assoc, pullback.condition])
  let n : (intervalProduct K ⊗ Z).left ⟶ cylinder K Z :=
    lift (pullback.lift (pullback.fst _ _ ≫ fst _ _) (pullback.snd _ _) (by
      simpa [Category.assoc] using pullback.condition (f := (intervalProduct K).hom) (g := Z.hom)))
      (pullback.fst _ _ ≫ snd _ _)
  refine Over.isoMk ⟨m, n, ?_, ?_⟩ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp [m, n, Category.assoc, first, second]
    · simp [m, n]
  · apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [m, n, Category.assoc, first, second]
    · simp [m, n, Category.assoc, first, second]
  · simp [m, Category.assoc, first]

private theorem endpointMap_cylinderIso (i : Fin 2) (K Z : Over S) :
    endpointMap i (pairs K Z) ≫ (cylinderIso K Z).hom.left = (endpoint i K ▷ Z).left := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Over.whiskerRight_left_fst_assoc]
      simp [cylinderIso, endpoint, endpointMap, first]
    · simp only [Category.assoc, Over.whiskerRight_left_fst_assoc]
      simp [cylinderIso, endpoint, endpointMap]
  · rw [Over.whiskerRight_left_snd]
    simp [cylinderIso, endpointMap, Category.assoc, second]

private def endRestrictions (K Y : Over S) :
    (ihom (intervalProduct K)).obj Y ⟶ (ihom K).obj Y ⊗ (ihom K).obj Y :=
  lift ((pre (endpoint 0 K)).app Y) ((pre (endpoint 1 K)).app Y)

private def endValues (p : K ⟶ Y) : Y ⟶ (ihom K).obj Y ⊗ (ihom K).obj Y :=
  lift (curry (fst K Y ≫ p)) (curry (snd K Y))

/-- The fat undercategory of `p` relative to the base `S`, as an object over `S`. -/
def obj (p : K ⟶ Y) : Over S := pullback (endValues p) (endRestrictions K Y)

/-- The projection that remembers the free right endpoint. -/
def projection (p : K ⟶ Y) : obj p ⟶ Y :=
  pullback.fst (endValues p) (endRestrictions K Y)

private def path (p : K ⟶ Y) : obj p ⟶ (ihom (intervalProduct K)).obj Y :=
  pullback.snd (endValues p) (endRestrictions K Y)

private theorem path_pre₀ (p : K ⟶ Y) :
    path p ≫ (pre (endpoint 0 K)).app Y = projection p ≫ curry (fst K Y ≫ p) := by
  have eq := congrArg (· ≫ fst ((ihom K).obj Y) ((ihom K).obj Y))
    (pullback.condition (f := endValues p) (g := endRestrictions K Y))
  change (projection p ≫ endValues p) ≫ _ = (path p ≫ endRestrictions K Y) ≫ _ at eq
  simp only [Category.assoc] at eq
  rw [show endValues p ≫ fst _ _ = curry (fst K Y ≫ p) from CartesianMonoidalCategory.lift_fst _ _,
    show endRestrictions K Y ≫ fst _ _ = (pre (endpoint 0 K)).app Y from
      CartesianMonoidalCategory.lift_fst _ _] at eq
  exact eq.symm

private theorem path_pre₁ (p : K ⟶ Y) :
    path p ≫ (pre (endpoint 1 K)).app Y = projection p ≫ curry (snd K Y) := by
  have eq := congrArg (· ≫ snd ((ihom K).obj Y) ((ihom K).obj Y))
    (pullback.condition (f := endValues p) (g := endRestrictions K Y))
  change (projection p ≫ endValues p) ≫ _ = (path p ≫ endRestrictions K Y) ≫ _ at eq
  simp only [Category.assoc] at eq
  rw [show endValues p ≫ snd _ _ = curry (snd K Y) from CartesianMonoidalCategory.lift_snd _ _,
    show endRestrictions K Y ≫ snd _ _ = (pre (endpoint 1 K)).app Y from
      CartesianMonoidalCategory.lift_snd _ _] at eq
  exact eq.symm

private def cylinderEnd (i : Fin 2) (K Z : Over S) : K ⊗ Z ⟶ cylinderOver K Z :=
  Over.homMk (endpointMap i (pairs K Z)) (by
    change endpointMap i (pairs K Z) ≫ (fst _ _ ≫ first K Z ≫ K.hom) = first K Z ≫ K.hom
    simp [endpointMap])

@[reassoc (attr := simp)]
private theorem cylinderEnd_iso (i : Fin 2) (K Z : Over S) :
    cylinderEnd i K Z ≫ (cylinderIso K Z).hom = endpoint i K ▷ Z :=
  Over.OverMorphism.ext (endpointMap_cylinderIso i K Z)

@[reassoc]
private theorem cylinderEnd_zero_middle (K Z : Over S) :
    cylinderEnd 0 K Z ≫ RelativeFatJoin.middleOver K Z =
      fst K Z ≫ RelativeFatJoin.inlOver K Z := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, RelativeFatJoin.middleOver_left, RelativeFatJoin.inlOver_left, Over.fst_left]
  exact RelativeFatJoin.ι₀_middle K Z

@[reassoc]
private theorem cylinderEnd_one_middle (K Z : Over S) :
    cylinderEnd 1 K Z ≫ RelativeFatJoin.middleOver K Z =
      snd K Z ≫ RelativeFatJoin.inrOver K Z := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, RelativeFatJoin.middleOver_left, RelativeFatJoin.inrOver_left, Over.snd_left]
  exact RelativeFatJoin.ι₁_middle K Z

private def cylinderExtension (p : K ⟶ Y) (f : Z ⟶ obj p) : cylinderOver K Z ⟶ Y :=
  (cylinderIso K Z).hom ≫ uncurry (f ≫ path p)

private theorem cylinderEnd_extension (i : Fin 2) (p : K ⟶ Y) (f : Z ⟶ obj p) :
    cylinderEnd i K Z ≫ cylinderExtension p f =
      uncurry ((f ≫ path p) ≫ (pre (endpoint i K)).app Y) := by
  rw [cylinderExtension, ← Category.assoc, cylinderEnd_iso, uncurry_pre_app]

private theorem zero_extension (p : K ⟶ Y) (f : Z ⟶ obj p) :
    SSet.ι₀ ≫ (cylinderExtension p f).left = first K Z ≫ p.left := by
  change (cylinderEnd 0 K Z ≫ cylinderExtension p f).left = (fst K Z ≫ p).left
  congr 1
  rw [cylinderEnd_extension, Category.assoc, path_pre₀, ← Category.assoc,
    uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem one_extension (p : K ⟶ Y) (f : Z ⟶ obj p) :
    SSet.ι₁ ≫ (cylinderExtension p f).left = second K Z ≫ (f ≫ projection p).left := by
  change (cylinderEnd 1 K Z ≫ cylinderExtension p f).left = (snd K Z ≫ f ≫ projection p).left
  congr 1
  rw [cylinderEnd_extension, Category.assoc, path_pre₁, ← Category.assoc,
    uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]

/-- Extend the fixed diagram along the relative fat join using a map to the representer. -/
def extend (p : K ⟶ Y) (f : Z ⟶ obj p) : RelativeFatJoin.obj K Z ⟶ Y :=
  RelativeFatJoin.descOver K Z p (cylinderExtension p f) (f ≫ projection p)
    (zero_extension p f) (one_extension p f)

@[reassoc (attr := simp)]
theorem inl_extend (p : K ⟶ Y) (f : Z ⟶ obj p) :
    RelativeFatJoin.inlOver K Z ≫ extend p f = p := by rw [extend, RelativeFatJoin.inlOver_descOver]

@[reassoc (attr := simp)]
theorem inr_extend (p : K ⟶ Y) (f : Z ⟶ obj p) :
    RelativeFatJoin.inrOver K Z ≫ extend p f = f ≫ projection p := by rw [extend, RelativeFatJoin.inrOver_descOver]

@[reassoc (attr := simp)]
private theorem middle_extend (p : K ⟶ Y) (f : Z ⟶ obj p) :
    RelativeFatJoin.middleOver K Z ≫ extend p f = cylinderExtension p f := by rw [extend, RelativeFatJoin.middleOver_descOver]

private def extensionPath (d : RelativeFatJoin.obj K Z ⟶ Y) :
    Z ⟶ (ihom (intervalProduct K)).obj Y :=
  curry ((cylinderIso K Z).inv ≫ RelativeFatJoin.middleOver K Z ≫ d)

private lemma uncurry_path_end (i : Fin 2) (d : RelativeFatJoin.obj K Z ⟶ Y) :
    uncurry (extensionPath d ≫ (pre (endpoint i K)).app Y) =
      cylinderEnd i K Z ≫ RelativeFatJoin.middleOver K Z ≫ d := by
  rw [uncurry_pre_app, extensionPath, uncurry_curry, ← cylinderEnd_iso, Category.assoc,
    Iso.hom_inv_id_assoc]

private def classify (p : K ⟶ Y) (d : RelativeFatJoin.obj K Z ⟶ Y)
    (hd : RelativeFatJoin.inlOver K Z ≫ d = p) : Z ⟶ obj p :=
  pullback.lift (RelativeFatJoin.inrOver K Z ≫ d) (extensionPath d) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, endValues, endRestrictions, CartesianMonoidalCategory.lift_fst]
      apply uncurry_injective
      rw [uncurry_path_end, cylinderEnd_zero_middle_assoc, hd,
        ← Category.assoc (RelativeFatJoin.inrOver K Z) d, uncurry_natural_left, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · simp only [Category.assoc, endValues, endRestrictions, CartesianMonoidalCategory.lift_snd]
      apply uncurry_injective
      rw [uncurry_path_end, cylinderEnd_one_middle_assoc,
        ← Category.assoc (RelativeFatJoin.inrOver K Z) d, uncurry_natural_left, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd])

private theorem classify_projection (p : K ⟶ Y) (d : RelativeFatJoin.obj K Z ⟶ Y)
    (hd : RelativeFatJoin.inlOver K Z ≫ d = p) :
    classify p d hd ≫ projection p = RelativeFatJoin.inrOver K Z ≫ d := by
  unfold classify projection
  exact pullback.lift_fst _ _ _

private theorem classify_path (p : K ⟶ Y) (d : RelativeFatJoin.obj K Z ⟶ Y)
    (hd : RelativeFatJoin.inlOver K Z ≫ d = p) : classify p d hd ≫ path p = extensionPath d := by
  unfold classify path
  exact pullback.lift_snd _ _ _

/-- The defining representability of the relative fat undercategory over `S`. -/
def homEquiv (p : K ⟶ Y) (Z : Over S) :
    (Z ⟶ obj p) ≃ { d : RelativeFatJoin.obj K Z ⟶ Y // RelativeFatJoin.inlOver K Z ≫ d = p } where
  toFun f := ⟨extend p f, inl_extend p f⟩
  invFun d := classify p d.val d.property
  left_inv f := by
    change classify p (extend p f) (inl_extend p f) = f
    apply pullback.hom_ext (f := endValues p) (g := endRestrictions K Y)
    · change classify p (extend p f) _ ≫ projection p = f ≫ projection p
      rw [classify_projection, inr_extend]
    · change classify p (extend p f) _ ≫ path p = f ≫ path p
      rw [classify_path, extensionPath, middle_extend]
      simp [cylinderExtension]
  right_inv d := by
    apply Subtype.ext
    apply RelativeFatJoin.hom_ext_over
    · exact (inl_extend p _).trans d.property.symm
    · rw [middle_extend, cylinderExtension, classify_path, extensionPath]
      simp
    · rw [inr_extend, classify_projection]

@[simp]
theorem homEquiv_apply_val (p : K ⟶ Y) (f : Z ⟶ obj p) :
    (homEquiv p Z f).val = extend p f := by unfold homEquiv; rfl

private theorem cylinderIso_naturality {Z' : Over S} (f : Z ⟶ Z') :
    RelativeFatJoin.cylinderMapRight K Z f ≫ (cylinderIso K Z').hom =
      (cylinderIso K Z).hom ≫ (intervalProduct K ◁ f) := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, RelativeFatJoin.cylinderMapRight_left]
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, Over.whiskerLeft_left_fst_assoc] <;> simp [cylinderIso, first]
  · simp only [Category.assoc, Over.whiskerLeft_left_snd]
    simp [Category.assoc, cylinderIso, second]

/-- Restricting a map into the representer restricts the represented diagram
along the actual map of relative fat joins. -/
theorem extend_naturality (p : K ⟶ Y) {Z' : Over S} (f : Z ⟶ Z') (a : Z' ⟶ obj p) :
    extend p (f ≫ a) = RelativeFatJoin.mapRight K Z f ≫ extend p a := by
  apply RelativeFatJoin.hom_ext_over
  · simp
  · simp only [middle_extend, RelativeFatJoin.middleOver_mapRight_assoc, cylinderExtension]
    rw [Category.assoc f, uncurry_natural_left, ← Category.assoc (cylinderIso K Z).hom,
      ← cylinderIso_naturality, Category.assoc]
  · simp [Category.assoc]

section BaseChange

variable {T : SSet.{u}} (g : T ⟶ S)

local notation "F" => Over.pullback g

private def intervalBaseChange (A : Over S) : (F).obj (intervalProduct A) ≅ intervalProduct ((F).obj A) := by
  let m : ((F).obj (intervalProduct A)).left ⟶ (intervalProduct ((F).obj A)).left :=
    lift (pullback.lift (pullback.fst _ _ ≫ fst _ _) (pullback.snd _ _) (by
      simpa [Category.assoc] using pullback.condition (f := (intervalProduct A).hom) (g := g)))
      (pullback.fst _ _ ≫ snd _ _)
  let n : (intervalProduct ((F).obj A)).left ⟶ ((F).obj (intervalProduct A)).left :=
    pullback.lift (lift (fst _ _ ≫ pullback.fst A.hom g) (snd _ _)) (fst _ _ ≫ pullback.snd A.hom g)
      (by simp [Category.assoc, pullback.condition])
  refine Over.isoMk ⟨m, n, ?_, ?_⟩ ?_
  · apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [m, n, Category.assoc]
    · simp [m, n, Category.assoc]
  · apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp [m, n, Category.assoc]
    · simp [m, n]
  · simp [m]

@[reassoc]
private theorem endpoint_intervalBaseChange (i : Fin 2) (A : Over S) :
    (F).map (endpoint i A) ≫ (intervalBaseChange g A).hom = endpoint i ((F).obj A) := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  apply CartesianMonoidalCategory.hom_ext
  · apply pullback.hom_ext <;> simp [intervalBaseChange, endpoint, endpointMap, Category.assoc]
  · simp [intervalBaseChange, endpoint, endpointMap]

private def preIso (A B : Over S) (e : A ≅ B) (V : Over S) :
    (ihom A).obj V ≅ (ihom B).obj V where
  hom := (pre e.inv).app V
  inv := (pre e.hom).app V
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, uncurry_id_eq_ev]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, uncurry_id_eq_ev]

local instance : MonoidalClosedFunctor F :=
  LeanFormalizations.Quasicategories.simplicialSlicePullback_monoidalClosed g

private def pathComparison (K Y : Over S) :
    (F).obj ((ihom (intervalProduct K)).obj Y) ≅ (ihom (intervalProduct ((F).obj K))).obj ((F).obj Y) :=
  asIso ((expComparison F (intervalProduct K)).app Y) ≪≫
    preIso _ _ (intervalBaseChange g K) ((F).obj Y)

private def endpointsComparison (K Y : Over S) :
    (F).obj ((ihom K).obj Y ⊗ (ihom K).obj Y) ≅
      (ihom ((F).obj K)).obj ((F).obj Y) ⊗ (ihom ((F).obj K)).obj ((F).obj Y) :=
  asIso (CartesianMonoidalCategory.prodComparison F ((ihom K).obj Y) ((ihom K).obj Y)) ≪≫
    (asIso ((expComparison F K).app Y) ⊗ᵢ asIso ((expComparison F K).app Y))

private theorem pathComparison_pre (i : Fin 2) (K Y : Over S) :
    (pathComparison g K Y).hom ≫ (pre (endpoint i ((F).obj K))).app ((F).obj Y) =
      (F).map ((pre (endpoint i K)).app Y) ≫ (expComparison F K).app Y := by
  have nat := congrArg (fun f => f.app Y) (expComparison_whiskerLeft F (endpoint i K))
  change (expComparison F (intervalProduct K)).app Y ≫ (pre ((F).map (endpoint i K))).app ((F).obj Y) =
    (F).map ((pre (endpoint i K)).app Y) ≫ (expComparison F K).app Y at nat
  rw [← nat]
  simp only [pathComparison, Iso.trans_hom, asIso_hom, preIso, Category.assoc]
  congr 1
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_pre, uncurry_pre]
  simp only [Functor.comp_obj]
  rw [← comp_whiskerRight_assoc, ← endpoint_intervalBaseChange g i K, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem endRestrictions_baseChange (K Y : Over S) :
    (F).map (endRestrictions K Y) ≫ (endpointsComparison g K Y).hom =
      (pathComparison g K Y).hom ≫ endRestrictions ((F).obj K) ((F).obj Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [endpointsComparison, endRestrictions, pathComparison_pre]
    rw [← (F).map_comp_assoc, CartesianMonoidalCategory.lift_fst]
  · simp [endpointsComparison, endRestrictions, pathComparison_pre]
    rw [← (F).map_comp_assoc, CartesianMonoidalCategory.lift_snd]

private theorem uncurry_map_curry {A B V : Over S} (h : A ⊗ B ⟶ V) :
    uncurry ((F).map (curry h) ≫ (expComparison F A).app V) =
      inv (CartesianMonoidalCategory.prodComparison F A B) ≫ (F).map h := by
  rw [uncurry_eq, whiskerLeft_comp, Category.assoc, expComparison_ev,
    ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← (F).map_comp, ← uncurry_eq, uncurry_curry]

private theorem endValues_baseChange (p : K ⟶ Y) :
    (F).map (endValues p) ≫ (endpointsComparison g K Y).hom = endValues ((F).map p) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [endpointsComparison, endValues, Iso.trans_hom, asIso_hom, tensorIso_hom,
      Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.prodComparison_fst_assoc, CartesianMonoidalCategory.lift_fst]
    rw [← (F).map_comp_assoc, CartesianMonoidalCategory.lift_fst]
    apply uncurry_injective
    rw [uncurry_map_curry, uncurry_curry, Functor.map_comp,
      CartesianMonoidalCategory.inv_prodComparison_map_fst_assoc]
  · simp only [endpointsComparison, endValues, Iso.trans_hom, asIso_hom, tensorIso_hom,
      Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.prodComparison_snd_assoc, CartesianMonoidalCategory.lift_snd]
    rw [← (F).map_comp_assoc, CartesianMonoidalCategory.lift_snd]
    apply uncurry_injective
    rw [uncurry_map_curry, uncurry_curry, CartesianMonoidalCategory.inv_prodComparison_map_snd]

private theorem obj_isPullback (p : K ⟶ Y) :
    IsPullback (projection p) (path p) (endValues p) (endRestrictions K Y) :=
  IsPullback.of_hasPullback _ _

private theorem baseChange_isPullback (p : K ⟶ Y) :
    IsPullback ((F).map (projection p)) ((F).map (path p) ≫ (pathComparison g K Y).hom)
      (endValues ((F).map p)) (endRestrictions ((F).obj K) ((F).obj Y)) :=
  ((obj_isPullback p).map F).of_iso (Iso.refl _) (Iso.refl _) (pathComparison g K Y)
    (endpointsComparison g K Y) (by simp) (by simp)
    (by simpa using endValues_baseChange g p) (endRestrictions_baseChange g K Y)

/-- Pullback of the relative fat undercategory along any map of bases. -/
def baseChangeIso (p : K ⟶ Y) : (F).obj (obj p) ≅ obj ((F).map p) :=
  IsPullback.isoIsPullback _ _ (baseChange_isPullback g p) (obj_isPullback ((F).map p))

@[reassoc (attr := simp)]
theorem baseChangeIso_projection (p : K ⟶ Y) :
    (baseChangeIso g p).hom ≫ projection ((F).map p) = (F).map (projection p) :=
  IsPullback.isoIsPullback_hom_fst _ _ (baseChange_isPullback g p) (obj_isPullback ((F).map p))

private theorem baseChangeIso_path (p : K ⟶ Y) :
    (baseChangeIso g p).hom ≫ path ((F).map p) = (F).map (path p) ≫ (pathComparison g K Y).hom :=
  IsPullback.isoIsPullback_hom_snd _ _ (baseChange_isPullback g p) (obj_isPullback ((F).map p))


@[reassoc]
private theorem pullback_map_fst {A B : Over S} (f : A ⟶ B) :
    ((F).map f).left ≫ pullback.fst B.hom g = pullback.fst A.hom g ≫ f.left := by
  change pullback.lift (pullback.fst A.hom g ≫ f.left) (pullback.snd A.hom g) _ ≫ _ = _
  exact pullback.lift_fst _ _ _

@[reassoc]
private theorem pullback_map_snd {A B : Over S} (f : A ⟶ B) :
    ((F).map f).left ≫ pullback.snd B.hom g = pullback.snd A.hom g :=
  Over.w ((F).map f)

private theorem cylinderBaseChange_comparison (K Z : Over S) :
    (RelativeFatJoin.cylinderOverBaseChangeIso K Z g).hom ≫ (F).map (cylinderIso K Z).hom ≫
        CartesianMonoidalCategory.prodComparison F (intervalProduct K) Z =
      (cylinderIso ((F).obj K) ((F).obj Z)).hom ≫ (intervalBaseChange g K).inv ▷ (F).obj Z := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← (F).map_comp]
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.pullback_map_left, Over.fst_left,
      RelativeFatJoin.cylinderOverBaseChangeIso_hom_left]
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, pullback.lift_fst_assoc, Over.whiskerRight_left_fst_assoc]
        rw [RelativeFatJoin.cylinderBaseChangeIso_fst_assoc K Z g]
        simp [Category.assoc, cylinderIso, intervalBaseChange]
        exact congrArg (fst (pairs ((F).obj K) ((F).obj Z)) (Δ[1] : SSet.{u}) ≫ ·)
          (RelativeFatJoin.pairsBaseChangeIso_fst_first K Z g)
      · simp only [Category.assoc, pullback.lift_fst_assoc, Over.whiskerRight_left_fst_assoc]
        rw [RelativeFatJoin.cylinderBaseChangeIso_fst_assoc K Z g]
        simp [Category.assoc, cylinderIso, intervalBaseChange]
    · simp only [Category.assoc, pullback.lift_snd, Over.whiskerRight_left_fst_assoc]
      rw [RelativeFatJoin.cylinderBaseChangeIso_snd K Z g, RelativeFatJoin.pairsBaseChangeIso_snd]
      simp [Category.assoc, cylinderIso, intervalBaseChange]
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← (F).map_comp,
      CartesianMonoidalCategory.whiskerRight_snd]
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.snd_left, RelativeFatJoin.cylinderOverBaseChangeIso_hom_left]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback_map_fst g, Over.comp_left, Over.snd_left]
      rw [RelativeFatJoin.cylinderBaseChangeIso_fst_assoc K Z g]
      simp [Category.assoc, cylinderIso]
      exact congrArg (fst (pairs ((F).obj K) ((F).obj Z)) (Δ[1] : SSet.{u}) ≫ ·)
        (RelativeFatJoin.pairsBaseChangeIso_fst_second K Z g)
    · simp only [Category.assoc, pullback_map_snd g]
      rw [RelativeFatJoin.cylinderBaseChangeIso_snd K Z g, RelativeFatJoin.pairsBaseChangeIso_snd]
      simp [Category.assoc, cylinderIso, first, second]
      exact congrArg (fst (pairs ((F).obj K) ((F).obj Z)) (Δ[1] : SSet.{u}) ≫ ·)
        (pullback.condition (f := ((F).obj K).hom) (g := ((F).obj Z).hom))

private theorem cylinderExtension_baseChange (p : K ⟶ Y) (a : Z ⟶ obj p) :
    cylinderExtension ((F).map p) ((F).map a ≫ (baseChangeIso g p).hom) =
      (RelativeFatJoin.cylinderOverBaseChangeIso K Z g).hom ≫ (F).map (cylinderExtension p a) := by
  have h := congrArg (· ≫ inv (CartesianMonoidalCategory.prodComparison F (intervalProduct K) Z))
    (cylinderBaseChange_comparison g K Z)
  have h' : (cylinderIso ((F).obj K) ((F).obj Z)).hom ≫ (intervalBaseChange g K).inv ▷ (F).obj Z ≫
        inv (CartesianMonoidalCategory.prodComparison F (intervalProduct K) Z) =
      (RelativeFatJoin.cylinderOverBaseChangeIso K Z g).hom ≫ (F).map (cylinderIso K Z).hom := by
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h.symm
  have eval : uncurry ((F).map (a ≫ path p) ≫ (expComparison F (intervalProduct K)).app Y) =
      inv (CartesianMonoidalCategory.prodComparison F (intervalProduct K) Z) ≫ (F).map (uncurry (a ≫ path p)) :=
    by simpa only [curry_uncurry] using uncurry_map_curry g (uncurry (a ≫ path p))
  simp only [cylinderExtension, Category.assoc, baseChangeIso_path, pathComparison, Iso.trans_hom,
    asIso_hom, preIso]
  rw [← (F).map_comp_assoc, ← Category.assoc ((F).map (a ≫ path p)), uncurry_pre_app, eval]
  simpa only [Category.assoc, Functor.map_comp] using
    congrArg (· ≫ (F).map (uncurry (a ≫ path p))) h'

/-- The comparison under pullback carries the represented map across the actual
base-change isomorphism of the relative fat join. -/
theorem extend_baseChange (p : K ⟶ Y) (a : Z ⟶ obj p) :
    extend ((F).map p) ((F).map a ≫ (baseChangeIso g p).hom) =
      (RelativeFatJoin.baseChangeIso K Z g).hom ≫ (F).map (extend p a) := by
  apply RelativeFatJoin.hom_ext_over
  · rw [inl_extend, RelativeFatJoin.inl_baseChangeIso_assoc, ← (F).map_comp, inl_extend]
  · have h : RelativeFatJoin.middleOver ((F).obj K) ((F).obj Z) ≫ (RelativeFatJoin.baseChangeIso K Z g).hom =
        (RelativeFatJoin.cylinderOverBaseChangeIso K Z g).hom ≫ (F).map (RelativeFatJoin.middleOver K Z) := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, RelativeFatJoin.middleOver_left, RelativeFatJoin.cylinderOverBaseChangeIso_hom_left]
      exact RelativeFatJoin.middle_baseChangeIso K Z g
    rw [middle_extend, cylinderExtension_baseChange, ← Category.assoc, h, Category.assoc,
      ← (F).map_comp, middle_extend]
  · rw [inr_extend, Category.assoc, baseChangeIso_projection, RelativeFatJoin.inr_baseChangeIso_assoc,
      ← (F).map_comp, ← (F).map_comp, inr_extend]

end BaseChange

end

end HigherToposTheory.ParametrizedFatUndercategory
