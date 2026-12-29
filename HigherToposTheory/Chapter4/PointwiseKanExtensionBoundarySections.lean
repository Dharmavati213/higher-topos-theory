module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryFat
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections

/-!
# Prescribed sections of a fat undercategory

An ordinary fat undercategory lifting problem over the parameter-boundary
comparison specifies two sections in the parametrized fat undercategory.
The pullback equations make those sections compatible and allow a filler
over the parameter to be read back into the original lifting problem.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open ParametrizedFatUndercategory

variable {K A B D E S T : SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of the fat undercategory over the comparison. -/
def boundaryFamilyFatFst (j : T ⟶ S) (p : D ⟶ E) (q : K ⟶ (ihom S).obj D) :
    fatUndercategory (q ≫ (boundaryFamilyComparison j p).π) ⟶
      fatUndercategory (q ≫ (pre j).app D) :=
  fatUndercategoryChange (q ≫ (boundaryFamilyComparison j p).π) (𝟙 K)
    (boundaryFamilyComparison j p).fst (by
      rw [Category.id_comp, Category.assoc]
      exact congrArg (fun k ↦ q ≫ k) (boundaryFamilyComparison j p).π_fst)

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of the fat undercategory over the comparison. -/
def boundaryFamilyFatSnd (j : T ⟶ S) (p : D ⟶ E) (q : K ⟶ (ihom S).obj D) :
    fatUndercategory (q ≫ (boundaryFamilyComparison j p).π) ⟶
      fatUndercategory (q ≫ (ihom S).map p) :=
  fatUndercategoryChange (q ≫ (boundaryFamilyComparison j p).π) (𝟙 K)
    (boundaryFamilyComparison j p).snd (by
      rw [Category.id_comp, Category.assoc]
      exact congrArg (fun k ↦ q ≫ k) (boundaryFamilyComparison j p).π_snd)

set_option backward.isDefEq.respectTransparency false in
/-- The first projection postcomposes the represented extension with the
first leg of the actual comparison pullback. -/
theorem fatUndercategoryHomEquiv_boundaryFamilyFatFst
    (j : T ⟶ S) (p : D ⟶ E) (q : K ⟶ (ihom S).obj D)
    (b : B ⟶ fatUndercategory (q ≫ (boundaryFamilyComparison j p).π)) :
    (fatUndercategoryHomEquiv _ B (b ≫ boundaryFamilyFatFst j p q)).val =
      (fatUndercategoryHomEquiv _ B b).val ≫ (boundaryFamilyComparison j p).fst := by
  rw [boundaryFamilyFatFst, fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The second projection postcomposes the represented extension with the
second leg of the actual comparison pullback. -/
theorem fatUndercategoryHomEquiv_boundaryFamilyFatSnd
    (j : T ⟶ S) (p : D ⟶ E) (q : K ⟶ (ihom S).obj D)
    (b : B ⟶ fatUndercategory (q ≫ (boundaryFamilyComparison j p).π)) :
    (fatUndercategoryHomEquiv _ B (b ≫ boundaryFamilyFatSnd j p q)).val =
      (fatUndercategoryHomEquiv _ B b).val ≫ (boundaryFamilyComparison j p).snd := by
  rw [boundaryFamilyFatSnd, fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The first comparison leg after postcomposition is parameter restriction. -/
@[reassoc]
theorem fatPostcomp_boundaryFamilyFatFst (j : T ⟶ S) (p : D ⟶ E)
    (q : K ⟶ (ihom S).obj D) :
    fatUndercategoryPostcomp q (boundaryFamilyComparison j p).π ≫ boundaryFamilyFatFst j p q =
      fatUndercategoryPostcomp q ((pre j).app D) := by
  let π : (ihom S).obj D ⟶ _ := (boundaryFamilyComparison j p).π
  have h (a : fatUndercategory q ⟶ fatUndercategory q) :
      (a ≫ fatUndercategoryPostcomp q π) ≫ boundaryFamilyFatFst j p q =
        a ≫ fatUndercategoryPostcomp q ((pre j).app D) := by
    apply (fatUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_boundaryFamilyFatFst, fatUndercategoryHomEquiv_postcomp,
      fatUndercategoryHomEquiv_postcomp, Category.assoc]
    exact congrArg (fun k ↦ (fatUndercategoryHomEquiv _ _ a).val ≫ k) (boundaryFamilyComparison j p).π_fst
  simpa only [Category.id_comp] using h (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The second comparison leg after postcomposition is target postcomposition. -/
@[reassoc]
theorem fatPostcomp_boundaryFamilyFatSnd (j : T ⟶ S) (p : D ⟶ E)
    (q : K ⟶ (ihom S).obj D) :
    fatUndercategoryPostcomp q (boundaryFamilyComparison j p).π ≫ boundaryFamilyFatSnd j p q =
      fatUndercategoryPostcomp q ((ihom S).map p) := by
  let π : (ihom S).obj D ⟶ _ := (boundaryFamilyComparison j p).π
  have h (a : fatUndercategory q ⟶ fatUndercategory q) :
      (a ≫ fatUndercategoryPostcomp q π) ≫ boundaryFamilyFatSnd j p q =
        a ≫ fatUndercategoryPostcomp q ((ihom S).map p) := by
    apply (fatUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_boundaryFamilyFatSnd, fatUndercategoryHomEquiv_postcomp,
      fatUndercategoryHomEquiv_postcomp, Category.assoc]
    exact congrArg (fun k ↦ (fatUndercategoryHomEquiv _ _ a).val ≫ k) (boundaryFamilyComparison j p).π_snd
  simpa only [Category.id_comp] using h (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback legs determine a map into the fat undercategory of the comparison. -/
theorem boundaryFamilyFat_hom_ext (j : T ⟶ S) (p : D ⟶ E)
    (q : K ⟶ (ihom S).obj D) {a b : B ⟶ fatUndercategory (q ≫ (boundaryFamilyComparison j p).π)}
    (hfst : a ≫ boundaryFamilyFatFst j p q = b ≫ boundaryFamilyFatFst j p q)
    (hsnd : a ≫ boundaryFamilyFatSnd j p q = b ≫ boundaryFamilyFatSnd j p q) : a = b := by
  apply (fatUndercategoryHomEquiv _ B).injective
  apply Subtype.ext
  apply (boundaryFamilyComparison j p).hom_ext
  · simpa only [fatUndercategoryHomEquiv_boundaryFamilyFatFst] using
      congrArg (fun k ↦ (fatUndercategoryHomEquiv _ B k).val) hfst
  · simpa only [fatUndercategoryHomEquiv_boundaryFamilyFatSnd] using
      congrArg (fun k ↦ (fatUndercategoryHomEquiv _ B k).val) hsnd

/-- Put the absolute target section over the unchanged parameter base. -/
def boundaryFamilyTargetSection (q : K ⟶ (ihom S).obj D) (p : D ⟶ E)
    (b : B ⟶ fatUndercategory (q ≫ (ihom S).map p)) :
    constantShape B S ⟶ obj (parameterHomEquiv S K D q ≫ constantShapeMap S p) :=
  sectionHomEquiv (q ≫ (ihom S).map p) B b ≫ eqToHom (congrArg obj (parameterHomEquiv_postcomp q p))

/-- Applying the absolute comparison to a postcomposed section computes
postcomposition in the parametrized fat undercategory. -/
theorem boundaryFamilyTargetSection_postcomp (q : K ⟶ (ihom S).obj D) (p : D ⟶ E)
    (b : B ⟶ fatUndercategory q) :
    boundaryFamilyTargetSection q p (b ≫ fatUndercategoryPostcomp q ((ihom S).map p)) =
      sectionHomEquiv q B b ≫ postcomp (parameterHomEquiv S K D q) (constantShapeMap S p) := by
  rw [boundaryFamilyTargetSection, sectionHomEquiv_postcomp]
  simp

/-- The target section commutes with restriction in the probe coordinate. -/
theorem boundaryFamilyTargetSection_precomp (q : K ⟶ (ihom S).obj D) (p : D ⟶ E)
    (i : A ⟶ B) (b : B ⟶ fatUndercategory (q ≫ (ihom S).map p)) :
    boundaryFamilyTargetSection q p (i ≫ b) = constantShapeMap S i ≫ boundaryFamilyTargetSection q p b := by
  simp only [boundaryFamilyTargetSection, sectionHomEquiv_precomp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction in the parameter of the target section commutes with the
comparison pullback's first and second legs. -/
theorem boundaryFamilyTargetSection_restrict (j : T ⟶ S) (p : D ⟶ E)
    (q : K ⟶ (ihom S).obj D)
    (b : B ⟶ fatUndercategory (q ≫ (boundaryFamilyComparison j p).π)) :
    sectionHomEquivOver q j B (b ≫ boundaryFamilyFatFst j p q) ≫
        postcomp (parameterHomEquiv S K D q) (constantShapeMap S p) =
      probeRestriction B j ≫ boundaryFamilyTargetSection q p (b ≫ boundaryFamilyFatSnd j p q) := by
  have h : (b ≫ boundaryFamilyFatFst j p q) ≫
      fatUndercategoryChange (q ≫ (pre j).app D) (𝟙 K) ((ihom T).map p)
        ((Category.id_comp _).trans (parameterPostcomp_restrict q j p)) =
      (b ≫ boundaryFamilyFatSnd j p q) ≫
        fatUndercategoryPostcomp (q ≫ (ihom S).map p) ((pre j).app E) := by
    apply (fatUndercategoryHomEquiv _ B).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
      fatUndercategoryHomEquiv_postcomp, fatUndercategoryHomEquiv_boundaryFamilyFatFst,
      fatUndercategoryHomEquiv_boundaryFamilyFatSnd, Category.assoc, Category.assoc]
    exact congrArg (fun k ↦ (fatUndercategoryHomEquiv _ B b).val ≫ k)
      (boundaryFamilyComparison j p).isPullback.w
  have hh := congrArg (sectionHomEquivOver (q ≫ (ihom S).map p) j B) h
  rw [sectionHomEquivOver_postcomp, sectionHomEquivOver_restrict] at hh
  have hh' := congrArg (fun k ↦ k ≫ eqToHom (congrArg obj (parameterHomEquiv_postcomp q p))) hh
  simpa [boundaryFamilyTargetSection, Category.assoc] using hh'

set_option backward.isDefEq.respectTransparency false in
/-- The three sections represented by the original lifting problem form
the two compatible faces of a product-boundary lifting problem. -/
theorem boundaryFamilySections_compatible (i : A ⟶ B) (j : T ⟶ S) (p : D ⟶ E)
    (q : K ⟶ (ihom S).obj D)
    {a : A ⟶ fatUndercategory q}
    {b : B ⟶ fatUndercategory (q ≫ (boundaryFamilyComparison j p).π)}
    (sq : CommSq a i (fatUndercategoryPostcomp q (boundaryFamilyComparison j p).π) b) :
    let aS := sectionHomEquiv q A a
    let bS := sectionHomEquivOver q j B (b ≫ boundaryFamilyFatFst j p q)
    let gS := boundaryFamilyTargetSection q p (b ≫ boundaryFamilyFatSnd j p q)
    let φ := postcomp (parameterHomEquiv S K D q) (constantShapeMap S p)
    (i ▷ T ≫ bS.left = A ◁ j ≫ aS.left) ∧
      (aS.left ≫ φ.left = i ▷ S ≫ gS.left) ∧
      (bS.left ≫ φ.left = B ◁ j ≫ gS.left) := by
  dsimp only
  have hf : a ≫ fatUndercategoryPostcomp q ((pre j).app D) =
      i ≫ (b ≫ boundaryFamilyFatFst j p q) := by
    rw [← fatPostcomp_boundaryFamilyFatFst j p q, ← Category.assoc, sq.w, Category.assoc]
  have hs : a ≫ fatUndercategoryPostcomp q ((ihom S).map p) =
      i ≫ (b ≫ boundaryFamilyFatSnd j p q) := by
    rw [← fatPostcomp_boundaryFamilyFatSnd j p q, ← Category.assoc, sq.w, Category.assoc]
  have hf' := congrArg (sectionHomEquivOver q j A) hf
  rw [sectionHomEquivOver_restrict, sectionHomEquivOver_precomp] at hf'
  have hs' := congrArg (boundaryFamilyTargetSection q p) hs
  rw [boundaryFamilyTargetSection_postcomp, boundaryFamilyTargetSection_precomp] at hs'
  refine ⟨?_, congrArg Over.Hom.left hs', ?_⟩
  · simpa only [Over.comp_left, probeMap_left, probeRestriction_left] using
      congrArg Over.Hom.left hf'.symm
  · simpa only [Over.comp_left, probeRestriction_left] using
      congrArg Over.Hom.left (boundaryFamilyTargetSection_restrict j p q b)

set_option backward.isDefEq.respectTransparency false in
/-- A product filler that satisfies the three strict equations gives a
lift against the original ordinary fat undercategory comparison. -/
theorem hasLift_boundaryFamilyFat_of_productExtension (i : A ⟶ B) (j : T ⟶ S) (p : D ⟶ E)
    (q : K ⟶ (ihom S).obj D)
    {a : A ⟶ fatUndercategory q}
    {b : B ⟶ fatUndercategory (q ≫ (boundaryFamilyComparison j p).π)}
    (sq : CommSq a i (fatUndercategoryPostcomp q (boundaryFamilyComparison j p).π) b)
    (F : B ⊗ S ⟶ (obj (parameterHomEquiv S K D q)).left)
    (ha : i ▷ S ≫ F = (sectionHomEquiv q A a).left)
    (hb : B ◁ j ≫ F = (sectionHomEquivOver q j B (b ≫ boundaryFamilyFatFst j p q)).left)
    (hg : F ≫ (postcomp (parameterHomEquiv S K D q) (constantShapeMap S p)).left =
      (boundaryFamilyTargetSection q p (b ≫ boundaryFamilyFatSnd j p q)).left) : sq.HasLift := by
  let φ := postcomp (parameterHomEquiv S K D q) (constantShapeMap S p)
  let gS := boundaryFamilyTargetSection q p (b ≫ boundaryFamilyFatSnd j p q)
  have hbase : F ≫ (obj (parameterHomEquiv S K D q)).hom = snd B S := by
    rw [← Over.w φ, ← Category.assoc, hg]
    exact Over.w gS
  let Fover : constantShape B S ⟶ obj (parameterHomEquiv S K D q) := Over.homMk F hbase
  let lift := (sectionHomEquiv q B).symm Fover
  have hlift : sectionHomEquiv q B lift = Fover := (sectionHomEquiv q B).apply_symm_apply Fover
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · apply (sectionHomEquiv q A).injective
    rw [sectionHomEquiv_precomp, hlift]
    apply Over.OverMorphism.ext
    exact ha
  · apply boundaryFamilyFat_hom_ext j p q
    · apply (sectionHomEquivOver q j B).injective
      rw [Category.assoc, fatPostcomp_boundaryFamilyFatFst]
      rw [sectionHomEquivOver_restrict, hlift]
      apply Over.OverMorphism.ext
      rw [Over.comp_left, probeRestriction_left]
      exact hb
    · have hinj : Function.Injective (boundaryFamilyTargetSection (B := B) q p) := by
        intro x y e
        apply (sectionHomEquiv (q ≫ (ihom S).map p) B).injective
        exact (cancel_mono (eqToHom (congrArg obj (parameterHomEquiv_postcomp q p)))).1 e
      apply hinj
      rw [Category.assoc, fatPostcomp_boundaryFamilyFatSnd, boundaryFamilyTargetSection_postcomp, hlift]
      apply Over.OverMorphism.ext
      exact hg

end

end HigherToposTheory.PointwiseKanExtension
