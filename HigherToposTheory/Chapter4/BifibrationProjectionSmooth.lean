/-
`emptyInclusion` and the skeletal induction in `isSmooth_at_skeleton` adapt
`kanTest_skeleton` in LeanFormalizations/Quasicategories/KanSimplexCriterion.lean at
add9228c0df77a23adcc9653d123929c556bdde1 and its slice gluing in
`isRightCofinal_pullback_skeleton` in HigherToposTheory/Chapter4/SmoothMaps.lean.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter4.Cofinality

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter4.SmoothMaps
import all HigherToposTheory.Chapter4.SmoothFilteredColimits
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonGluing
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Over

/-!
# Smooth projections of bifibrations

[HTT Proposition 4.1.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=252)
(April 2017, printed p. 234). The first projection of a bifibration over `S ⊗ T`
is smooth. We use the colimit of the skeleta of `T`, with all cells of a given
dimension attached at once. Pullback over `T` preserves this colimit and the
attaching pushouts. In the standard simplex case the opposite bifibration gives
a Cartesian fibration over `Sᵒᵖ`.

The skeletal step uses the same Mathlib cell decomposition as the cofinality
criterion in `HigherToposTheory.Chapter4.SmoothMaps`.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint
  simplicialPullbackComparisonNatTrans)
open scoped MonoidalCategory Simplicial

universe u

namespace HigherToposTheory

private theorem isSmooth_of_isColimit_discrete {S : SSet.{u}} {J : Type u}
    {D : Discrete J ⥤ Over S} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, IsSmooth (D.obj j).hom) : IsSmooth c.pt.hom := by
  intro A B f hf
  let P := Over.pullback A.hom ⋙ Over.forget A.left
  let Q := Over.pullback B.hom ⋙ Over.forget B.left
  let τ : P ⟶ Q := simplicialPullbackComparisonNatTrans f.left f.w
  let : (Over.pullback A.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A.hom
  let : (Over.pullback B.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint B.hom
  apply (isRightAnodyne_pullbackComparison_iff f c.pt).2
  apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
  exact IsStableUnderColimitsOfShape.condition
    (W := LeanFormalizations.Quasicategories.rightFibrations.llp) _ _ _ _
    (isColimitOfPreserves P hc) (isColimitOfPreserves Q hc) (Functor.whiskerLeft D τ)
    (fun j ↦ (isRightAnodyne_iff_rightAnodyneExtensions _).1
      ((isRightAnodyne_pullbackComparison_iff f (D.obj j)).1 (h j f hf)))
    (τ.app c.pt) (fun j ↦ τ.naturality (c.ι.app j))

private abbrev stageDiagram {J : Type u} [SmallCategory J] {D : J ⥤ SSet.{u}}
    (c : Cocone D) {T : SSet.{u}} (v : c.pt ⟶ T) : J ⥤ Over T :=
  Over.lift D (c.ι ≫ (Functor.const J).map v)

private def stageCocone {J : Type u} [SmallCategory J] {D : J ⥤ SSet.{u}}
    (c : Cocone D) {T : SSet.{u}} (v : c.pt ⟶ T) : Cocone (stageDiagram c v) where
  pt := Over.mk v
  ι.app j := Over.homMk (c.ι.app j)
  ι.naturality j k f := Over.OverMorphism.ext (by
    change D.map f ≫ c.ι.app k = c.ι.app j
    exact c.w f)

private theorem isSmooth_at_coproduct {T S : SSet.{u}} (F : Over T ⥤ Over S)
    [PreservesColimits F] {I : Type u} (K : I → SSet.{u}) (v : (∐ K) ⟶ T)
    (h : ∀ i, IsSmooth (F.obj (Over.mk (Sigma.ι K i ≫ v))).hom) :
    IsSmooth (F.obj (Over.mk v)).hom := by
  let c := Cofan.mk (∐ K) (Sigma.ι K)
  have hc : IsColimit (stageCocone c v) :=
    isColimitOfReflects (Over.forget T) (coproductIsCoproduct K)
  exact isSmooth_of_isColimit_discrete (isColimitOfPreserves F hc) (fun i ↦ h i.as)

private theorem isSmooth_of_over_iso {S : SSet.{u}} {U V : Over S} (e : U ≅ V)
    (h : IsSmooth U.hom) : IsSmooth V.hom := by
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).map e.inv))
  rw [← Over.w e.inv]
  exact (isSmooth_of_isIso e.inv.left).comp h

private theorem isSmooth_of_initial_over {S : SSet.{u}} {U : Over S} (h : IsInitial U) :
    IsSmooth U.hom := by
  let D : Discrete PEmpty.{u + 1} ⥤ Over S := Discrete.functor fun j ↦ j.elim
  let c : Cocone D := Cofan.mk U fun j ↦ j.elim
  have hc : IsColimit c := {
    desc s := h.to s.pt
    fac _ j := j.as.elim
    uniq _ f _ := h.hom_ext f _ }
  exact isSmooth_of_isColimit_discrete hc fun j ↦ j.as.elim

private theorem isSmooth_obj_of_isPushout {S T : SSet.{u}} (F : Over T ⥤ Over S)
    [PreservesColimits F] [F.PreservesMonomorphisms] {A B C P : Over T}
    {f : A ⟶ B} {g : A ⟶ C} {b : B ⟶ P} {c : C ⟶ P} [Mono f]
    (h : IsPushout f g b c) (hA : IsSmooth (F.obj A).hom)
    (hB : IsSmooth (F.obj B).hom) (hC : IsSmooth (F.obj C).hom) :
    IsSmooth (F.obj P).hom := by
  let : Mono ((F ⋙ Over.forget S).map f) := inferInstanceAs (Mono (F.map f).left)
  exact isSmooth_of_isPushout (h.map (F ⋙ Over.forget S)) (Over.w (F.map f))
    (Over.w (F.map g)) (Over.w (F.map b)) (Over.w (F.map c)) hA hB hC

private abbrev emptyInclusion (T : SSet.{u}) : ((⊥ : T.Subcomplex) : SSet.{u}) ⟶ T :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
private theorem isSmooth_at_skeleton {S T : SSet.{u}} (F : Over T ⥤ Over S)
    [PreservesColimits F] [F.PreservesMonomorphisms]
    (h : ∀ (n : ℕ) (v : (Δ[n] : SSet.{u}) ⟶ T), IsSmooth (F.obj (Over.mk v)).hom)
    (n : ℕ) {K : SSet.{u}} (v : K ⟶ T) :
    IsSmooth (F.obj (Over.mk ((skeletonOfMono (emptyInclusion K) n).ι ≫ v))).hom := by
  induction n generalizing K with
  | zero =>
    have e := Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex K).isoBot.symm
    let A := Over.mk ((skeletonOfMono (emptyInclusion K) 0).ι ≫ v)
    have hA : IsInitial A := IsInitial.ofUniqueHom
      (fun B ↦ Over.homMk (e.to B.left) (e.hom_ext _ _))
      (fun B f ↦ Over.OverMorphism.ext (e.hom_ext _ _))
    exact isSmooth_of_initial_over (hA.isInitialObj F)
  | succ n ih =>
    let D := (∂Δ[n] : SSet.{u})
    have ht : skeletonOfMono (emptyInclusion D) n = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
      intro d hd a _
      rw [skeletonOfMono_obj_eq_top _ hd]
      exact Set.mem_univ a
    let e := Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D
    have hD (δ : D ⟶ T) : IsSmooth (F.obj (Over.mk δ)).hom := by
      have he : e.hom ≫ δ = (skeletonOfMono (emptyInclusion D) n).ι ≫ δ := by
        dsimp only [e]
        rw [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]
      exact isSmooth_of_over_iso (F.mapIso (Over.isoMk e he)) (ih δ)
    let k := emptyInclusion K
    let y := (skeletonOfMono k n).ι ≫ v
    let z := (skeletonOfMono k (n + 1)).ι ≫ v
    let b := b k n ≫ z
    let a := l k n ≫ b
    let hpo := isPushout k n
    have hr : r k n ≫ z = y := by
      dsimp only [z, y]
      rw [← Category.assoc]
      rfl
    have ht' : t k n ≫ y = a := by
      rw [← hr, ← Category.assoc, hpo.w]
      simp only [a, b, Category.assoc]
    let tOver : Over.mk a ⟶ Over.mk y := Over.homMk (t k n) ht'
    let lOver : Over.mk a ⟶ Over.mk b := Over.homMk (l k n)
    let bOver : Over.mk b ⟶ Over.mk z := Over.homMk (relativeCellComplexOfMono.b k n)
    let rOver : Over.mk y ⟶ Over.mk z := Over.homMk (r k n) hr
    let : Mono (l k n) := inferInstanceAs (Mono (Limits.Sigma.map _))
    let : Mono lOver := Over.mono_of_mono_left _
    have hPushout : IsPushout lOver tOver bOver rOver :=
      IsPushout.of_map_of_faithful (Over.forget T) hpo.flip
    exact isSmooth_obj_of_isPushout F hPushout
      (isSmooth_at_coproduct F (fun _ : Cell k n ↦ D) a (fun _ ↦ hD _))
      (isSmooth_at_coproduct F (fun _ : Cell k n ↦ (Δ[n] : SSet.{u})) b (fun _ ↦ h n _))
      (ih v)

private theorem isSmooth_obj_of_isSmooth_obj_simplex {S T : SSet.{u}} (F : Over T ⥤ Over S)
    [PreservesColimits F] [F.PreservesMonomorphisms]
    (h : ∀ (n : ℕ) (v : (Δ[n] : SSet.{u}) ⟶ T), IsSmooth (F.obj (Over.mk v)).hom)
    {K : SSet.{u}} (v : K ⟶ T) : IsSmooth (F.obj (Over.mk v)).hom := by
  let R := SSet.relativeCellComplex K
  let e : AsSmall.{u} ℕ ≌ ℕ := AsSmall.equiv.symm
  let c := stageCocone ((Cocone.mk K R.incl).whisker e.functor) v
  have hc : IsColimit c := isColimitOfReflects (Over.forget T)
    (R.isColimit.whiskerEquivalence e)
  exact isSmooth_of_isColimit_of_filtered (isColimitOfPreserves F hc)
    (fun n ↦ isSmooth_at_skeleton F h (e.functor.obj n) v)

private theorem isSmooth_of_bifibration_of_quasicategory {X S T : SSet.{u}}
    [T.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p) :
    IsSmooth (p ≫ fst S T) := by
  let : T.op.Quasicategory := quasicategory_op
  apply (isProper_op_iff_isSmooth _).1
  rw [← bifibrationOp_snd]
  exact isProper_of_isCartesianFibration
    (((isBifibration_iff_bifibrationOp p).1 hp).isCartesianFibration_snd)

private noncomputable abbrev projectionPullback {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) :
    Over T ⥤ Over S :=
  Over.pullback (p ≫ snd S T) ⋙ Over.map (p ≫ fst S T)

private theorem isSmooth_projectionPullback_of_quasicategory {X S T V : SSet.{u}}
    [V.Quasicategory] {p : X ⟶ S ⊗ T} (hp : IsBifibration p) (v : V ⟶ T) :
    IsSmooth ((projectionPullback p).obj (Over.mk v)).hom := by
  let q := p ≫ snd S T
  let a := p ≫ fst S T
  let w := lift (pullback.snd v q ≫ a) (pullback.fst v q)
  have hBottom : IsPullback (snd S V) ((𝟙 S) ⊗ₘ v) v (snd S T) := by
    apply IsPullback.mk' (by simp)
    · intro Y f g hfst hsnd
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst S T) hsnd
      · exact hfst
    · intro Y f g h
      refine ⟨lift (g ≫ fst S T) f, by simp, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using h
  have hOuter : IsPullback (pullback.snd v q) (w ≫ snd S V) (p ≫ snd S T) v := by
    simpa [w, q] using (IsPullback.of_hasPullback v q).flip
  have hw : IsPullback (pullback.snd v q) w p ((𝟙 S) ⊗ₘ v) :=
    hOuter.of_bot (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [w, a]
      · simp [w, q, pullback.condition]) hBottom.flip
  change IsSmooth (pullback.snd v q ≫ a)
  rw [← CartesianMonoidalCategory.lift_fst (pullback.snd v q ≫ a) (pullback.fst v q)]
  exact isSmooth_of_bifibration_of_quasicategory (hp.of_isPullback hw)

/-- HTT Proposition 4.1.2.16. The composite of a bifibration over `S ⊗ T` with the
first projection is smooth, for arbitrary simplicial sets `S` and `T`. -/
theorem IsBifibration.isSmooth_fst {X S T : SSet.{u}} {p : X ⟶ S ⊗ T}
    (hp : IsBifibration p) : IsSmooth (p ≫ fst S T) := by
  let q := p ≫ snd S T
  let a := p ≫ fst S T
  let F := projectionPullback p
  let : (Over.pullback q).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint q
  let : (Over.pullback q).IsRightAdjoint := (Over.mapPullbackAdj q).isRightAdjoint
  let : PreservesColimits F := inferInstanceAs
    (PreservesColimits (Over.pullback q ⋙ Over.map a))
  let : F.PreservesMonomorphisms := ⟨fun f _ ↦ by
    let : Mono ((Over.pullback q).map f) := preserves_mono_of_preservesLimit _ _
    let : Mono (F.map f).left :=
      inferInstanceAs (Mono ((Over.pullback q).map f).left)
    exact Over.mono_of_mono_left (F.map f)⟩
  have h : IsSmooth (F.obj (Over.mk (𝟙 T))).hom :=
    isSmooth_obj_of_isSmooth_obj_simplex F
      (fun _ v ↦ isSmooth_projectionPullback_of_quasicategory hp v) (𝟙 T)
  change IsSmooth (pullback.snd (𝟙 T) q ≫ a) at h
  let e := asIso (pullback.snd (𝟙 T) q)
  have hEq : a = e.inv ≫ pullback.snd (𝟙 T) q ≫ a := by
    change a = e.inv ≫ e.hom ≫ a
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [show p ≫ fst S T = a from rfl, hEq]
  exact (isSmooth_of_isIso e.inv).comp h

end HigherToposTheory
