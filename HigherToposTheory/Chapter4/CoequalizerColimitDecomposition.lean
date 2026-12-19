module

public import HigherToposTheory.Chapter4.DiagramDecompositionTrivialFibration
public import HigherToposTheory.Chapter4.CofinalUndercategories
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.RightAnodyneJoins
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# Colimits over quotients identifying two disjoint subcomplexes

[HTT Proposition 4.4.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=317),
April 2017, printed p. 299.

The walking parallel pair indexes the embeddings over their simplicial coequalizer. We prove
that its nerve is right anodyne in the decomposition by two actual pushouts. First we adjoin the
join of `A` with the nerve of the undercategory of the source object. This retains both
labelled arrows and the two copies of simplices over the target. We then attach the cone of
`K` along the cone of `A ⨿ A`.

Proposition 4.2.3.4 extends the given colimit cones to the decomposition. The two restrictions
of cocones give the comparison, and the labelled edge cells determine the induced arrows
up to homotopy.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet MorphismProperty
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

namespace CoequalizerColimitDecomposition

variable {A K : SSet.{u}} (i₀ i₁ : A ⟶ K)

/-- The fold description of the actual simplicial coequalizer. -/
theorem isPushout_coequalizer :
    IsPushout (coprod.desc i₀ i₁) (coprod.desc (𝟙 A) (𝟙 A))
      (coequalizer.π i₀ i₁) (i₀ ≫ coequalizer.π i₀ i₁) :=
  isPushout_coequalizer_coprod i₀ i₁

/-- Disjoint subcomplexes have disjoint images in each simplex degree. -/
theorem degreewiseDisjoint (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (d : SimplexCategoryᵒᵖ) (a b : A.obj d) : i₀.app d a ≠ i₁.app d b := by
  intro e
  have hf : i₀.app d a ∈ ((Subcomplex.range i₀) ⊓ (Subcomplex.range i₁)).obj d := by
    exact ⟨⟨a, rfl⟩, ⟨b, e.symm⟩⟩
  exact h.le_bot d hf

/-- Evaluation of the coproduct is the disjoint union of the two sets of simplices. -/
private def coprodObjIso (d : SimplexCategoryᵒᵖ) :
    (A ⨿ A).obj d ≅ (A.obj d ⊕ A.obj d) :=
  (PreservesColimitPair.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) A A).symm ≪≫
    Types.binaryCoproductIso (A.obj d) (A.obj d)

/-- The two simplex embeddings give a single monomorphism from the coproduct. -/
theorem mono_coprodDesc [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) :
    Mono (coprod.desc i₀ i₁) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ ?_
  let e := coprodObjIso (A := A) d
  have he₀ : (↾Sum.inl : A.obj d ⟶ (A.obj d ⊕ A.obj d)) ≫ e.inv =
      (coprod.inl : A ⟶ A ⨿ A).app d := by
    change ↾Sum.inl ≫ (Types.binaryCoproductIso (A.obj d) (A.obj d)).inv ≫
      coprodComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) A A = _
    rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_inv]
    exact inl_coprodComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) A A
  have he₁ : (↾Sum.inr : A.obj d ⟶ (A.obj d ⊕ A.obj d)) ≫ e.inv =
      (coprod.inr : A ⟶ A ⨿ A).app d := by
    change ↾Sum.inr ≫ (Types.binaryCoproductIso (A.obj d) (A.obj d)).inv ≫
      coprodComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) A A = _
    rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_inv]
    exact inr_coprodComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) A A
  let f : (A.obj d ⊕ A.obj d) ⟶ K.obj d := ↾(Sum.elim (i₀.app d) (i₁.app d))
  have hf : e.inv ≫ (coprod.desc i₀ i₁).app d = f := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | inl x =>
      change ((↾Sum.inl) ≫ e.inv ≫ (coprod.desc i₀ i₁).app d) x = _
      rw [← Category.assoc, he₀, ← NatTrans.comp_app, coprod.inl_desc]
      rfl
    | inr x =>
      change ((↾Sum.inr) ≫ e.inv ≫ (coprod.desc i₀ i₁).app d) x = _
      rw [← Category.assoc, he₁, ← NatTrans.comp_app, coprod.inr_desc]
      rfl
  have hm₀ : Function.Injective (i₀.app d) := (mono_iff_injective _).1 inferInstance
  have hm₁ : Function.Injective (i₁.app d) := (mono_iff_injective _).1 inferInstance
  have : Mono f := (mono_iff_injective _).2 (by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (hm₀ hab)
      | inr y => exact (degreewiseDisjoint i₀ i₁ h d x y hab).elim
    | inr x =>
      cases b with
      | inl y => exact (degreewiseDisjoint i₀ i₁ h d y x hab.symm).elim
      | inr y => exact congrArg Sum.inr (hm₁ hab))
  rw [← Iso.hom_inv_id_assoc e ((coprod.desc i₀ i₁).app d), hf]
  infer_instance

private def quotientObjIso (d : SimplexCategoryᵒᵖ) :
    (coequalizer i₀ i₁).obj d ≅ Function.Coequalizer (i₀.app d) (i₁.app d) :=
  (PreservesCoequalizer.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) i₀ i₁).symm ≪≫
    Types.coequalizerIso (i₀.app d) (i₁.app d)

private theorem quotientObjIso_π (d : SimplexCategoryᵒᵖ) :
    (coequalizer.π i₀ i₁).app d ≫ (quotientObjIso i₀ i₁ d).hom =
      ↾(Function.Coequalizer.mk (i₀.app d) (i₁.app d)) := by
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  change E.map (coequalizer.π i₀ i₁) ≫ (PreservesCoequalizer.iso E i₀ i₁).inv ≫ _ = _
  rw [map_π_preserves_coequalizer_inv_assoc]
  exact Types.coequalizerIso_π_comp_hom _ _

private theorem quotientObjIso_π_apply (d : SimplexCategoryᵒᵖ) (x : K.obj d) :
    (quotientObjIso i₀ i₁ d).hom ((coequalizer.π i₀ i₁).app d x) =
      Function.Coequalizer.mk (i₀.app d) (i₁.app d) x :=
  ConcreteCategory.congr_hom (quotientObjIso_π i₀ i₁ d) x

private theorem quotient_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((coequalizer.π i₀ i₁).app d) := by
  intro z
  let e := quotientObjIso i₀ i₁ d
  obtain ⟨x, hx⟩ := Quot.exists_rep (e.hom z)
  exact ⟨x, (mono_iff_injective e.hom).1 inferInstance
    ((quotientObjIso_π_apply i₀ i₁ d x).trans hx)⟩

private theorem quotient_normal_form [Mono i₀]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (d : SimplexCategoryᵒᵖ) : ∃ nf : K.obj d → K.obj d,
      (∀ a, nf (i₀.app d a) = i₁.app d a) ∧
      (∀ x, x ∉ Set.range (i₀.app d) → nf x = x) ∧
      (∀ x y, (coequalizer.π i₀ i₁).app d x = (coequalizer.π i₀ i₁).app d y →
        nf x = nf y) := by
  classical
  let nf : K.obj d → K.obj d := fun x ↦
    if hx : ∃ a, i₀.app d a = x then i₁.app d hx.choose else x
  have hi₀ : Function.Injective (i₀.app d) := (mono_iff_injective _).1 inferInstance
  have hn₀ (a : A.obj d) : nf (i₀.app d a) = i₁.app d a := by
    have ha : ∃ b, i₀.app d b = i₀.app d a := ⟨a, rfl⟩
    change (if hx : ∃ b, i₀.app d b = i₀.app d a then i₁.app d hx.choose else _) = _
    rw [dite_eq_left ha, hi₀ ha.choose_spec]
  have hn₁ (x : K.obj d) (hx : x ∉ Set.range (i₀.app d)) : nf x = x := dite_eq_right hx
  let lift : Function.Coequalizer (i₀.app d) (i₁.app d) → K.obj d :=
    Quot.lift nf (by
      rintro _ _ ⟨a⟩
      rw [hn₀, hn₁]
      rintro ⟨b, hb⟩
      exact degreewiseDisjoint i₀ i₁ h d b a hb)
  refine ⟨nf, hn₀, hn₁, fun x y he ↦ ?_⟩
  have he' : Function.Coequalizer.mk (i₀.app d) (i₁.app d) x =
      Function.Coequalizer.mk (i₀.app d) (i₁.app d) y := by
    rw [← quotientObjIso_π_apply, ← quotientObjIso_π_apply, he]
  exact congrArg lift he'

private theorem quotient_prefix_injective [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((i₀ ≫ coequalizer.π i₀ i₁).app d) := by
  obtain ⟨nf, h₀, _, hq⟩ := quotient_normal_form i₀ i₁ h d
  intro a b he
  have hi₁ : Function.Injective (i₁.app d) := (mono_iff_injective _).1 inferInstance
  exact hi₁ ((h₀ a).symm.trans ((hq _ _ he).trans (h₀ b)))

open DiagramDecomposition
open LeanFormalizations.Quasicategories (IsInitial.leftAnodyneExtensions_point rightFibrations)
open DiagramDecompositionRetraction.Assembly (Shape reindex)

/-- The parallel diagrams of the two inclusions over their actual coequalizer. -/
abbrev quotientDiagram : AsSmall.{u} WalkingParallelPair ⥤ Over (coequalizer i₀ i₁) :=
  AsSmall.down ⋙ parallelPair
    (Over.homMk (U := Over.mk (i₀ ≫ coequalizer.π i₀ i₁))
      (V := Over.mk (coequalizer.π i₀ i₁)) i₀ rfl)
    (Over.homMk (U := Over.mk (i₀ ≫ coequalizer.π i₀ i₁))
      (V := Over.mk (coequalizer.π i₀ i₁)) i₁ (coequalizer.condition i₀ i₁).symm)

/-! ### First pushout, adjoining the join at the source -/

private abbrev ParallelPair := AsSmall.{u} WalkingParallelPair

private abbrev source : ParallelPair.{u} := ⟨WalkingParallelPair.zero⟩

private abbrev target : ParallelPair.{u} := ⟨WalkingParallelPair.one⟩

private abbrev indexSpan : Under source.{u} ⥤ ParallelPair.{u} := Under.forget source

private abbrev constantDiagram : Under source.{u} ⥤ Over A :=
  (Functor.const _).obj (Over.mk (𝟙 A))

private def constantDiagramHom : DiagramHom (constantDiagram (A := A)) (quotientDiagram i₀ i₁) where
  base := i₀ ≫ coequalizer.π i₀ i₁
  index := indexSpan
  lift j := ((quotientDiagram i₀ i₁).map j.hom).left
  lift_hom j := (Over.w ((quotientDiagram i₀ i₁).map j.hom)).trans (Category.id_comp _).symm
  lift_naturality {j j'} f := by
    change 𝟙 ((quotientDiagram i₀ i₁).obj source).left ≫
      ((quotientDiagram i₀ i₁).map j'.hom).left =
      ((quotientDiagram i₀ i₁).map j.hom).left ≫ ((quotientDiagram i₀ i₁).map f.right).left
    rw [Category.id_comp, ← Over.comp_left, ← Functor.map_comp, Under.w f]

private def liftChain {n : ℕ} (c : ComposableArrows ParallelPair.{u} n)
    (a : source.{u} ⟶ c.obj 0) : ComposableArrows (Under source.{u}) n :=
  Under.lift c
    { app j := a ≫ c.map (homOfLE (Fin.zero_le j))
      naturality j j' f := by
        simp only [Functor.const_obj_map, Category.assoc, ← Functor.map_comp]
        rw [show homOfLE (Fin.zero_le j) ≫ f = homOfLE (Fin.zero_le j') from
          Subsingleton.elim _ _]
        exact Category.id_comp _ }

private theorem liftChain_forget {n : ℕ} (c : ComposableArrows ParallelPair.{u} n)
    (a : source.{u} ⟶ c.obj 0) : liftChain c a ⋙ indexSpan = c := rfl

private theorem liftChain_reconstruct {n : ℕ} (c : ComposableArrows (Under source.{u}) n) :
    liftChain (c ⋙ indexSpan) (c.obj 0).hom = c := by
  have hobj (j : Fin (n + 1)) :
      (liftChain (c ⋙ indexSpan) (c.obj 0).hom).obj j = c.obj j := by
    change Under.mk ((c.obj 0).hom ≫ (c.map (homOfLE (Fin.zero_le j))).right) = c.obj j
    rw [Under.w]
    rfl
  refine Functor.ext_of_iso (NatIso.ofComponents (fun j ↦ eqToIso (hobj j)) ?_) hobj
  intro j k f
  apply Under.UnderMorphism.ext
  change (c.map f).right ≫ (eqToHom (hobj k)).right =
    (eqToHom (hobj j)).right ≫ (c.map f).right
  rw [Under.eqToHom_right, Under.eqToHom_right]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem liftPiece_injective [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (j : ParallelPair.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (fun v : (source.{u} ⟶ j) × A.obj d ↦
      ((quotientDiagram i₀ i₁).map v.1).left.app d v.2) := by
  have hi₀ : Function.Injective (i₀.app d) := (mono_iff_injective _).1 inferInstance
  have hi₁ : Function.Injective (i₁.app d) := (mono_iff_injective _).1 inferInstance
  obtain ⟨j⟩ := j
  rintro ⟨⟨a⟩, x⟩ ⟨⟨b⟩, y⟩ hxy
  change WalkingParallelPairHom .zero j at a b
  cases a <;> cases b
  · exact Prod.ext rfl (hi₀ hxy)
  · exact (degreewiseDisjoint i₀ i₁ h d x y hxy).elim
  · exact (degreewiseDisjoint i₀ i₁ h d y x hxy.symm).elim
  · exact Prod.ext rfl (hi₁ hxy)
  · exact Prod.ext rfl hxy

private theorem constantDiagramHom_mixed_injective [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) (k l : ℕ) :
    Function.Injective (fun x : MixedData (constantDiagram (A := A)) k l ↦
      (constantDiagramHom i₀ i₁).mixed x) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ hab
  have hc : a ⋙ indexSpan = b ⋙ indexSpan := congrArg MixedData.chain hab
  have he := MixedData.mk.inj hab
  -- Use the equality of forgotten chains to compare the two initial arrows and lifts.
  have hh : HEq (a.obj 0).hom (b.obj 0).hom ∧ x = y := by
    let E : ParallelPair.{u} → Type u := fun j ↦ (source.{u} ⟶ j) × A.obj (op ⦋k⦌)
    let f (j : ParallelPair.{u}) (z : E j) :=
      ((quotientDiagram i₀ i₁).map z.1).left.app (op ⦋k⦌) z.2
    have hj : (a.obj 0).right = (b.obj 0).right := congrArg (fun f ↦ f.obj 0) hc
    have hf : HEq (f (a.obj 0).right ⟨(a.obj 0).hom, x⟩)
        (f (b.obj 0).right ⟨(b.obj 0).hom, y⟩) := he.2
    have hi {j j' : ParallelPair.{u}} (e : j = j') (z : E j) (z' : E j')
        (eq : HEq (f j z) (f j' z')) : HEq z.1 z'.1 ∧ z.2 = z'.2 := by
      subst j'
      obtain rfl := liftPiece_injective i₀ i₁ h j _ (eq_of_heq eq)
      exact ⟨HEq.rfl, rfl⟩
    exact hi hj _ _ hf
  obtain ⟨hα, rfl⟩ := hh
  have h_ab : a = b := by
    rw [← liftChain_reconstruct a, ← liftChain_reconstruct b]
    congr
  subst b
  rfl

private def constantCutHom :
    (joinFamily A (nerve (Under source.{u}))).Hom
      (cutFamily (constantDiagram (A := A))) where
  app s := match s with
    | .leftOnly _ => id
    | .rightOnly _ => id
    | .mixed _ _ => fun x ↦ ⟨x.2, x.1⟩
  comm {a b} f x := by
    cases a <;> cases b
    all_goals
      first
      | exact Fin.elim0 (f.front 0)
      | exact Fin.elim0 (f.back 0)
      | rfl

private def constantJoinComparison :
    simplicialJoin A (nerve (Under source.{u})) ⟶
      decompositionSSet (constantDiagram (A := A)) :=
  concreteJoinComparison _ _ ≫ (constantCutHom (A := A)).toSSetHom

private theorem constantJoinComparison_inr :
    simplicialJoinInr A (nerve (Under source.{u})) ≫
      constantJoinComparison (A := A) = nerveInclusion (constantDiagram (A := A)) := by
  rw [constantJoinComparison, ← Category.assoc, simplicialJoinInr_concreteJoinComparison]
  rfl

private def constantCutInv :
    (cutFamily (constantDiagram (A := A))).Hom
      (joinFamily A (nerve (Under source.{u}))) where
  app s := match s with
    | .leftOnly _ => id
    | .rightOnly _ => id
    | .mixed _ _ => fun x ↦ (x.lift, x.chain)
  comm {a b} f x := by
    cases a <;> cases b
    all_goals
      first
      | exact Fin.elim0 (f.front 0)
      | exact Fin.elim0 (f.back 0)
      | rfl

private instance : IsIso (constantCutHom (A := A)).toSSetHom where
  out := ⟨(constantCutInv (A := A)).toSSetHom, by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨s, h, x⟩ := x
    cases s <;> rfl, by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨s, h, x⟩ := x
    cases s <;> rfl⟩

private instance : IsIso (constantJoinComparison (A := A)) := by
  unfold constantJoinComparison
  infer_instance

private theorem isRightAnodyne_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsRightAnodyne f) (hg : IsRightAnodyne g) : IsRightAnodyne (f ≫ g) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hf hg ⊢
  exact rightFibrations.llp.comp_mem _ _ hf hg

private theorem isRightAnodyne_nerveInclusion_constant :
    IsRightAnodyne (nerveInclusion (constantDiagram (A := A))) := by
  let J := Under source.{u}
  let N := nerve J
  let b : (Δ[0] : SSet.{u}) ⟶ N := SSet.const (nerveEquiv.symm (Under.mk (𝟙 source)))
  have hi := (isInitial_nerve_iff_nonempty_isInitial (C := J) (Under.mk (𝟙 source))).2 ⟨Under.mkIdInitial⟩
  have hb : anodyneExtensions b :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      hi.leftAnodyneExtensions_point
  let f : (⊥_ SSet.{u}) ⟶ A := initial.to A
  have : Mono f := inferInstance
  have hf := isRightAnodyne_simplicialJoin_map_of_anodyne_vertex f b hb
  let : IsIso (simplicialJoinInr (⊥_ SSet.{u}) N) :=
    (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) N).isIso_hom
  have h₁ : IsRightAnodyne (simplicialJoinInr (⊥_ SSet.{u}) N) := by
    rw [isRightAnodyne_iff_rightAnodyneExtensions]
    exact llp_of_isIso _ _
  have h₂ := isRightAnodyne_comp h₁ hf
  rw [simplicialJoinInr_naturality, Category.id_comp] at h₂
  have h₃ : IsRightAnodyne (constantJoinComparison (A := A)) := by
    rw [isRightAnodyne_iff_rightAnodyneExtensions]
    exact llp_of_isIso _ _
  rw [← constantJoinComparison_inr]
  exact isRightAnodyne_comp h₂ h₃

private theorem rightOnly_size {l n : ℕ} (h : (Shape.rightOnly l).total = n + 1) : l = n := by
  simpa only [Shape.total, Shape.frontCount, Shape.backCount, Nat.zero_add,
    Nat.add_right_cancel_iff] using h

private def middle : (decompositionSSet (quotientDiagram i₀ i₁)).Subcomplex :=
  Subcomplex.range (nerveInclusion (quotientDiagram i₀ i₁)) ⊔
    Subcomplex.range (constantDiagramHom i₀ i₁).map

private def nerveToMiddle : nerve ParallelPair.{u} ⟶ (middle i₀ i₁ : SSet.{u}) :=
  Subcomplex.lift (nerveInclusion (quotientDiagram i₀ i₁)) le_sup_left

private def constantToMiddle : decompositionSSet (constantDiagram (A := A)) ⟶
    (middle i₀ i₁ : SSet.{u}) :=
  Subcomplex.lift (constantDiagramHom i₀ i₁).map le_sup_right

private theorem nerveToMiddle_comm :
    nerveMap indexSpan ≫ nerveToMiddle i₀ i₁ =
      nerveInclusion (constantDiagram (A := A)) ≫ constantToMiddle i₀ i₁ := by
  rw [← cancel_mono (middle i₀ i₁).ι]
  simp only [nerveToMiddle, constantToMiddle, Category.assoc]
  exact (constantDiagramHom i₀ i₁).nerveInclusion_comp_map.symm

private instance : Mono (nerveToMiddle i₀ i₁) :=
  mono_of_mono_fac (Subcomplex.lift_ι _ _)

private theorem isPushout_middle [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) :
    IsPushout (nerveMap indexSpan) (nerveInclusion (constantDiagram (A := A)))
      (nerveToMiddle i₀ i₁) (constantToMiddle i₀ i₁) where
  w := nerveToMiddle_comm i₀ i₁
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono'
      (t := (nerveMap indexSpan).app (op ⦋n⦌))
      (l := (nerveInclusion (constantDiagram (A := A))).app (op ⦋n⦌))
      (r := (nerveToMiddle i₀ i₁).app (op ⦋n⦌))
      (b := (constantToMiddle i₀ i₁).app (op ⦋n⦌)) ?_ ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨congr_app (nerveToMiddle_comm i₀ i₁) _, fun c c' h ↦
        (mono_iff_injective _).1 inferInstance h.2, ?_⟩
      intro c x he
      obtain ⟨s, hs, z⟩ := x
      have he' := congrArg Subtype.val he
      change (nerveInclusion (quotientDiagram i₀ i₁)).app _ c =
        (constantDiagramHom i₀ i₁).map.app _ ⟨s, hs, z⟩ at he'
      cases s with
      | leftOnly k => cases (CutFamily.Simplex.mk.inj he').1
      | rightOnly l =>
        have hl : l = n := rightOnly_size hs
        subst l
        exact ⟨z, (eq_of_heq (CutFamily.Simplex.mk.inj he').2).symm, rfl⟩
      | mixed k l => cases (CutFamily.Simplex.mk.inj he').1
    · ext ⟨x, hx⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨a, ha⟩ | ⟨b, hb⟩ := hx
      · exact Or.inl ⟨a, Subtype.ext ha⟩
      · exact Or.inr ⟨b, Subtype.ext hb⟩
    · rintro ⟨s, hs, x⟩ ⟨s', hs', y⟩ hx hy he
      have he' := congrArg Subtype.val he
      obtain ⟨rfl, hxy⟩ := CutFamily.Simplex.mk.inj he'
      have heq := eq_of_heq hxy
      cases s with
      | leftOnly k =>
        exact congrArg (CutFamily.Simplex.mk (D := cutFamily (constantDiagram (A := A))) _ hs)
          (quotient_prefix_injective i₀ i₁ h (op ⦋k⦌) heq)
      | rightOnly l =>
        have hl : l = n := rightOnly_size hs
        subst l
        exact (hx ⟨x, rfl⟩).elim
      | mixed k l =>
        exact congrArg (CutFamily.Simplex.mk (D := cutFamily (constantDiagram (A := A))) _ hs)
          (constantDiagramHom_mixed_injective i₀ i₁ h k l heq)⟩

private theorem isRightAnodyne_nerveToMiddle [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) :
    IsRightAnodyne (nerveToMiddle i₀ i₁) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  change rightFibrations.llp (nerveToMiddle i₀ i₁)
  exact MorphismProperty.of_isPushout (isPushout_middle i₀ i₁ h)
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_nerveInclusion_constant (A := A)))

/-! ### Second pushout, attaching the cone at the target -/

private def pointMap {B D : SSet.{u}} (f : B ⟶ D) : DiagramHom (pointDiagram B) (pointDiagram D) where
  base := f
  index := 𝟭 _
  lift _ := f
  lift_hom _ := by
    change f ≫ 𝟙 D = 𝟙 B ≫ f
    rw [Category.id_comp, Category.comp_id]
  lift_naturality _ := by
    change 𝟙 B ≫ f = f ≫ 𝟙 D
    rw [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem pointMap_coneComparison {B D : SSet.{u}} (f : B ⟶ D) :
    coneComparison B ≫ (pointMap f).map =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneComparison D := by
  have hu : LeanFormalizations.Quasicategories.UniqueMixedSimplices
      (f ≫ prefixInclusion (pointDiagram D)) (conePoint D) := by
    intro p q x y
    simpa only [Category.assoc] using uniqueMixedSimplices_pointDiagram (x ≫ f) y
  have hl₁ : simplicialJoinInl B Δ[0] ≫ coneComparison B ≫ (pointMap f).map =
      f ≫ prefixInclusion (pointDiagram D) := by
    rw [← Category.assoc, simplicialJoinInl_coneComparison]
    exact (pointMap f).prefixInclusion_comp_map
  have hl₂ : simplicialJoinInl B Δ[0] ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneComparison D =
      f ≫ prefixInclusion (pointDiagram D) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_coneComparison]
  have hr₁ : simplicialJoinInr B Δ[0] ≫ coneComparison B ≫ (pointMap f).map = conePoint D := by
    rw [← Category.assoc, simplicialJoinInr_coneComparison, SSet.const_comp]
    exact congrArg SSet.const ((pointMap f).map_vertex _)
  have hr₂ : simplicialJoinInr B Δ[0] ≫
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneComparison D = conePoint D := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinInr_coneComparison]
  exact hu.existsUnique.unique ⟨hl₁, hr₁⟩ ⟨hl₂, hr₂⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isRightAnodyne_pointMap {B D : SSet.{u}} (f : B ⟶ D) [Mono f] :
    IsRightAnodyne (pointMap f).map := by
  have hi {X Y : SSet.{u}} (g : X ⟶ Y) [IsIso g] : IsRightAnodyne g :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2 (llp_of_isIso _ _)
  rw [← Category.id_comp (pointMap f).map, ← IsIso.inv_hom_id (coneComparison B), Category.assoc,
    pointMap_coneComparison]
  exact isRightAnodyne_comp (hi _) (isRightAnodyne_comp
    (isRightAnodyne_simplicialJoin_map_point f) (hi _))

private abbrev targetMap :
    decompositionSSet (pointDiagram K) ⟶ decompositionSSet (quotientDiagram i₀ i₁) :=
  (pointHom (quotientDiagram i₀ i₁) target).map

private theorem chain_from_target_const {l : ℕ} (c : ComposableArrows ParallelPair.{u} l)
    (h : c.obj 0 = target) : c = (Functor.const _).obj target := by
  have hobj (j : Fin (l + 1)) : c.obj j = target := by
    have f : target ⟶ c.obj j := eqToHom h.symm ≫ c.map (homOfLE (Fin.zero_le j))
    have ht (Y : ParallelPair.{u}) (f : target ⟶ Y) : Y = target := by
      obtain ⟨y⟩ := Y
      obtain ⟨f⟩ := f
      change WalkingParallelPairHom .one y at f
      cases f
      rfl
    exact ht _ f
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  let j : Fin (l + 1) := ⟨i, by omega⟩
  let k : Fin (l + 1) := ⟨i + 1, by omega⟩
  have uniqueHom (X Y : ParallelPair.{u}) (hX : X = target) (hY : Y = target) :
      Subsingleton (X ⟶ Y) := by
    subst X Y
    constructor
    rintro ⟨f⟩ ⟨g⟩
    change WalkingParallelPairHom .one .one at f g
    cases f
    cases g
    rfl
  exact (uniqueHom (c.obj j) (c.obj k) (hobj j) (hobj k)).elim _ _

private theorem coprodDesc_range (d : SimplexCategoryᵒᵖ) (x : K.obj d) :
    x ∈ Set.range ((coprod.desc i₀ i₁).app d) ↔
      x ∈ Set.range (i₀.app d) ∪ Set.range (i₁.app d) := by
  have h₀ := congr_app (coprod.inl_desc i₀ i₁) d
  have h₁ := congr_app (coprod.inr_desc i₀ i₁) d
  constructor
  · rintro ⟨z, rfl⟩
    have hc := isColimitOfHasBinaryCoproductOfPreservesColimit
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) A A
    obtain ⟨⟨j⟩, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc z
    cases j
    · exact Or.inl ⟨a, (ConcreteCategory.congr_hom h₀ a).symm⟩
    · exact Or.inr ⟨a, (ConcreteCategory.congr_hom h₁ a).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(coprod.inl : A ⟶ A ⨿ A).app d a, ConcreteCategory.congr_hom h₀ a⟩
    · exact ⟨(coprod.inr : A ⟶ A ⨿ A).app d a, ConcreteCategory.congr_hom h₁ a⟩

private abbrev attachingMap : decompositionSSet (pointDiagram (A ⨿ A)) ⟶
    decompositionSSet (pointDiagram K) :=
  (pointMap (coprod.desc i₀ i₁)).map

private instance [Mono (coprod.desc i₀ i₁)] : Mono (attachingMap i₀ i₁) :=
  (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦ (mono_iff_injective _).2 (by
    rintro ⟨s, hs, x⟩ ⟨s', hs', y⟩ hxy
    obtain ⟨rfl, he⟩ := CutFamily.Simplex.mk.inj hxy
    have hi (k : ℕ) : Function.Injective ((coprod.desc i₀ i₁).app (op ⦋k⦌)) :=
      (mono_iff_injective _).1 inferInstance
    cases s with
    | leftOnly k =>
      exact congrArg (CutFamily.Simplex.mk _ hs) (hi k (eq_of_heq he))
    | rightOnly l =>
      exact congrArg (CutFamily.Simplex.mk _ hs) (Functor.punit_ext' _ _)
    | mixed k l =>
      obtain ⟨c, a⟩ := x
      obtain ⟨c', b⟩ := y
      obtain rfl := Functor.punit_ext' c c'
      have hv := (MixedData.mk.inj (eq_of_heq he)).2
      exact congrArg (fun x ↦ CutFamily.Simplex.mk (D := cutFamily (pointDiagram (A ⨿ A))) _ hs ⟨c, x⟩) (hi k (eq_of_heq hv)))

private theorem prefix_target_in_middle (n : ℕ) (x : K _⦋n⦌) :
    (targetMap i₀ i₁).app (op ⦋n⦌) (⟨.leftOnly n, rfl, x⟩ :
      (cutFamily (pointDiagram K)).Simplex n) ∈ (middle i₀ i₁).obj _ →
      (coequalizer.π i₀ i₁).app _ x ∈ Set.range ((i₀ ≫ coequalizer.π i₀ i₁).app (op ⦋n⦌)) := by
  rintro (⟨c, hc⟩ | ⟨⟨s, hs, y⟩, hy⟩)
  · cases (CutFamily.Simplex.mk.inj hc).1
  · obtain ⟨rfl, he⟩ := CutFamily.Simplex.mk.inj hy
    exact ⟨y, eq_of_heq he⟩

private theorem prefix_range [Mono i₀] (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (d : SimplexCategoryᵒᵖ) (x : K.obj d)
    (hx : (coequalizer.π i₀ i₁).app d x ∈ Set.range ((i₀ ≫ coequalizer.π i₀ i₁).app d)) :
    x ∈ Set.range ((coprod.desc i₀ i₁).app d) := by
  classical
  rw [coprodDesc_range]
  by_cases h₀ : x ∈ Set.range (i₀.app d)
  · exact Or.inl h₀
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨nf, hn₀, hn₁, hn⟩ := quotient_normal_form i₀ i₁ h d
    exact Or.inr ⟨a, (hn₀ a).symm.trans ((hn _ _ ha).trans (hn₁ x h₀))⟩

private theorem targetMap_prefix_in_middle (k n : ℕ) (hs : (Shape.leftOnly k).total = n + 1)
    (x : K _⦋k⦌) (hx : x ∈ Set.range ((coprod.desc i₀ i₁).app (op ⦋k⦌))) :
    (targetMap i₀ i₁).app (op ⦋n⦌) (⟨.leftOnly k, hs, x⟩ :
      (cutFamily (pointDiagram K)).Simplex n) ∈ (middle i₀ i₁).obj _ := by
  refine Or.inr ?_
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := (coprodDesc_range i₀ i₁ _ x).1 hx
  · exact ⟨⟨.leftOnly k, hs, a⟩, rfl⟩
  · refine ⟨⟨.leftOnly k, hs, a⟩, ?_⟩
    exact congrArg (CutFamily.Simplex.mk _ hs)
      (ConcreteCategory.congr_hom (congr_app (coequalizer.condition i₀ i₁) (op ⦋k⦌)) a)

private theorem targetMap_mixed_in_middle (k l n : ℕ) (hs : (Shape.mixed k l).total = n + 1)
    (c : ComposableArrows (Discrete PUnit.{u + 1}) l) (x : K _⦋k⦌)
    (hx : x ∈ Set.range ((coprod.desc i₀ i₁).app (op ⦋k⦌))) :
    (targetMap i₀ i₁).app (op ⦋n⦌) (⟨.mixed k l, hs, ⟨c, x⟩⟩ :
      (cutFamily (pointDiagram K)).Simplex n) ∈ (middle i₀ i₁).obj _ := by
  refine Or.inr ?_
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := (coprodDesc_range i₀ i₁ _ x).1 hx
  · exact ⟨⟨.mixed k l, hs, ⟨(Functor.const _).obj
      (Under.mk (⟨WalkingParallelPairHom.left⟩ : source.{u} ⟶ target)), a⟩⟩, rfl⟩
  · exact ⟨⟨.mixed k l, hs, ⟨(Functor.const _).obj
      (Under.mk (⟨WalkingParallelPairHom.right⟩ : source.{u} ⟶ target)), a⟩⟩, rfl⟩

private theorem target_after_attachment :
    Subcomplex.range (attachingMap i₀ i₁ ≫ targetMap i₀ i₁) ≤ middle i₀ i₁ := by
  rintro ⟨⟨n⟩⟩ _ ⟨⟨s, hs, x⟩, rfl⟩
  cases s with
  | leftOnly k => exact targetMap_prefix_in_middle i₀ i₁ k n hs _ ⟨x, rfl⟩
  | rightOnly l =>
    obtain rfl : l = n := by simpa only [Shape.total, Shape.frontCount, Shape.backCount,
      Nat.zero_add, Nat.add_right_cancel_iff] using hs
    exact Or.inl ⟨(Functor.const _).obj target, rfl⟩
  | mixed k l => exact targetMap_mixed_in_middle i₀ i₁ k l n hs _ _ ⟨x.lift, rfl⟩

private def attachmentToMiddle : decompositionSSet (pointDiagram (A ⨿ A)) ⟶
    (middle i₀ i₁ : SSet.{u}) :=
  Subcomplex.lift (attachingMap i₀ i₁ ≫ targetMap i₀ i₁) (target_after_attachment i₀ i₁)

private theorem pointMap_range_of_target_in_middle [Mono i₀]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    (n : ℕ) (x : (decompositionSSet (pointDiagram K)) _⦋n⦌)
    (hx : (targetMap i₀ i₁).app (op ⦋n⦌) x ∈ (middle i₀ i₁).obj (op ⦋n⦌)) :
    x ∈ Set.range ((attachingMap i₀ i₁).app (op ⦋n⦌)) := by
  obtain ⟨s, hs, x⟩ := x
  cases s with
  | leftOnly k =>
    have hk : k = n := Nat.succ.inj hs
    subst k
    obtain ⟨a, rfl⟩ := prefix_range i₀ i₁ h _ x (prefix_target_in_middle i₀ i₁ n x hx)
    exact ⟨⟨.leftOnly n, hs, a⟩, rfl⟩
  | rightOnly l => exact ⟨⟨.rightOnly l, hs, x⟩, rfl⟩
  | mixed k l =>
    obtain ⟨c, x⟩ := x
    have hx' : x ∈ Set.range ((coprod.desc i₀ i₁).app (op ⦋k⦌)) := by
      obtain ⟨d, hd⟩ | ⟨⟨s, hs', Y⟩, hY⟩ := hx
      · cases (CutFamily.Simplex.mk.inj hd).1
      obtain ⟨rfl, hxy⟩ := CutFamily.Simplex.mk.inj hY
      obtain ⟨c', y⟩ := Y
      obtain ⟨he, hf⟩ := MixedData.mk.inj (eq_of_heq hxy)
      have hc : (c'.obj 0).right = target := congrArg (fun F ↦ F.obj 0) he
      have hmem (j : ParallelPair.{u}) (hj : j = target) (a : source.{u} ⟶ j)
          (y : A _⦋k⦌) (ha : HEq (((quotientDiagram i₀ i₁).map a).left.app _ y) x) :
          x ∈ Set.range ((coprod.desc i₀ i₁).app (op ⦋k⦌)) := by
        subst j
        rw [coprodDesc_range]
        obtain ⟨a⟩ := a
        change WalkingParallelPairHom .zero .one at a
        cases a
        · exact Or.inl ⟨y, eq_of_heq ha⟩
        · exact Or.inr ⟨y, eq_of_heq ha⟩
      exact hmem _ hc (c'.obj 0).hom y hf
    obtain ⟨a, rfl⟩ := hx'
    exact ⟨⟨.mixed k l, hs, ⟨c, a⟩⟩, rfl⟩

private theorem target_and_middle_cover (n : ℕ) (x : (decompositionSSet
    (quotientDiagram i₀ i₁)) _⦋n⦌) :
    x ∈ (middle i₀ i₁).obj (op ⦋n⦌) ∨
      x ∈ Set.range ((targetMap i₀ i₁).app (op ⦋n⦌)) := by
  obtain ⟨s, hs, z⟩ := x
  cases s with
  | leftOnly k =>
    obtain ⟨a, rfl⟩ := quotient_surjective i₀ i₁ (op ⦋k⦌) z
    exact Or.inr ⟨⟨.leftOnly k, hs, a⟩, rfl⟩
  | rightOnly l =>
    have hl : l = n := rightOnly_size hs
    subst l
    exact Or.inl (Or.inl ⟨z, rfl⟩)
  | mixed k l =>
    obtain ⟨c, x⟩ := z
    have hcases : c.obj 0 = source ∨ c.obj 0 = target := by
      let j := c.obj 0
      change j = source ∨ j = target
      obtain ⟨j⟩ := j
      cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h | h
    · let a : source.{u} ⟶ c.obj 0 := eqToHom h.symm
      let b := liftChain c a
      have ha : (b.obj 0).hom = a := by
        change a ≫ c.map (homOfLE (Fin.zero_le (0 : Fin (l + 1)))) = a
        have h₀ : c.map (homOfLE (Fin.zero_le (0 : Fin (l + 1)))) = 𝟙 (c.obj 0) :=
          c.map_id _
        rw [h₀, Category.comp_id]
      have hx (j : ParallelPair.{u}) (e : j = source)
          (x : ((quotientDiagram i₀ i₁).obj j).left _⦋k⦌) :
          ∃ y : A _⦋k⦌, ((quotientDiagram i₀ i₁).map (eqToHom e.symm)).left.app _ y = x := by
        subst j
        refine ⟨x, ?_⟩
        rw [eqToHom_refl]
        have hm := (quotientDiagram i₀ i₁).map_id source
        rw [hm]
        rfl
      obtain ⟨y, hy⟩ := hx _ h x
      refine Or.inl (Or.inr ⟨⟨.mixed k l, hs, ⟨b, y⟩⟩, ?_⟩)
      exact congrArg (fun z ↦ CutFamily.Simplex.mk (D := cutFamily (quotientDiagram i₀ i₁))
        _ hs (MixedData.mk c z)) ((congrArg (fun a : source.{u} ⟶ c.obj 0 ↦
          ((quotientDiagram i₀ i₁).map a).left.app (op ⦋k⦌) y) ha).trans hy)
    · obtain rfl := chain_from_target_const c h
      exact Or.inr ⟨⟨.mixed k l, hs, ⟨(Functor.const _).obj ⟨⟨⟩⟩, x⟩⟩, rfl⟩

private theorem targetMap_injective_off_attachment [Mono i₀]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) (n : ℕ)
    (x y : (decompositionSSet (pointDiagram K)) _⦋n⦌)
    (hx : x ∉ Set.range ((attachingMap i₀ i₁).app (op ⦋n⦌)))
    (hy : y ∉ Set.range ((attachingMap i₀ i₁).app (op ⦋n⦌)))
    (e : (targetMap i₀ i₁).app (op ⦋n⦌) x = (targetMap i₀ i₁).app (op ⦋n⦌) y) : x = y := by
  obtain ⟨s, hs, x⟩ := x
  obtain ⟨s', hs', y⟩ := y
  obtain ⟨rfl, he⟩ := CutFamily.Simplex.mk.inj e
  cases s with
  | leftOnly k =>
    obtain ⟨nf, _, hfix, hn⟩ := quotient_normal_form i₀ i₁ h (op ⦋k⦌)
    have ho (z : K _⦋k⦌)
        (hz : (⟨.leftOnly k, hs, z⟩ : (cutFamily (pointDiagram K)).Simplex n) ∉
          Set.range ((attachingMap i₀ i₁).app (op ⦋n⦌))) : z ∉ Set.range (i₀.app (op ⦋k⦌)) := by
      rintro ⟨a, rfl⟩
      apply hz
      obtain ⟨b, hb⟩ := (coprodDesc_range i₀ i₁ _ _).2 (Or.inl ⟨a, rfl⟩)
      exact ⟨⟨.leftOnly k, hs, b⟩, congrArg (CutFamily.Simplex.mk _ hs) hb⟩
    exact congrArg (CutFamily.Simplex.mk _ hs)
      ((hfix x (ho x hx)).symm.trans ((hn _ _ (eq_of_heq he)).trans (hfix y (ho y hy))))
  | rightOnly l => exact congrArg (CutFamily.Simplex.mk _ hs) (Functor.punit_ext' _ _)
  | mixed k l =>
    obtain ⟨c, x⟩ := x
    obtain ⟨d, y⟩ := y
    obtain rfl := Functor.punit_ext' c d
    have hh := (MixedData.mk.inj (eq_of_heq he)).2
    exact congrArg (fun z ↦ CutFamily.Simplex.mk (D := cutFamily (pointDiagram K))
      _ hs ⟨c, z⟩) (eq_of_heq hh)

private theorem isPushout_attachment [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) :
    IsPushout (attachmentToMiddle i₀ i₁) (attachingMap i₀ i₁) (middle i₀ i₁).ι
      (targetMap i₀ i₁) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ ↦ by
    let : Mono (coprod.desc i₀ i₁) := mono_coprodDesc i₀ i₁ h
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono'
      (t := (attachmentToMiddle i₀ i₁).app (op ⦋n⦌))
      (l := (attachingMap i₀ i₁).app (op ⦋n⦌))
      (r := (middle i₀ i₁).ι.app (op ⦋n⦌))
      (b := (targetMap i₀ i₁).app (op ⦋n⦌)) ?_ ?_ (targetMap_injective_off_attachment i₀ i₁ h n)
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun x y e ↦ (mono_iff_injective _).1 inferInstance e.2, fun x y e ↦ ?_⟩
      obtain ⟨a, ha⟩ := pointMap_range_of_target_in_middle i₀ i₁ h n y
        (show (targetMap i₀ i₁).app _ y ∈ (middle i₀ i₁).obj _ by rw [← e]; exact x.property)
      exact ⟨a, Subtype.ext ((congrArg ((targetMap i₀ i₁).app _) ha).trans e.symm), ha⟩
    · ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain hx | hx := target_and_middle_cover i₀ i₁ n x
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr hx⟩

private theorem isRightAnodyne_nerveInclusion [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁)) :
    IsRightAnodyne (nerveInclusion (quotientDiagram i₀ i₁)) := by
  let : Mono (coprod.desc i₀ i₁) := mono_coprodDesc i₀ i₁ h
  have hmiddle : IsRightAnodyne (middle i₀ i₁).ι := by
    rw [isRightAnodyne_iff_rightAnodyneExtensions]
    change rightFibrations.llp (middle i₀ i₁).ι
    exact MorphismProperty.of_isPushout (isPushout_attachment i₀ i₁ h)
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_pointMap _))
  exact isRightAnodyne_comp (isRightAnodyne_nerveToMiddle i₀ i₁ h) hmiddle

/-! ### Comparison of colimits -/

open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary boundaryFirstVertex)

/-- An initial vertex can be detected by a trivial Kan fibration. -/
private theorem isInitial_iff_of_trivialKanFibration {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (f.app _ x) := by
  have hf' : (monomorphisms SSet.{u}).rlp f := by
    rw [SSet.rlp_monomorphisms]
    exact hf
  constructor
  · intro h
    let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
    let w : (Δ[0] : SSet.{u}) ⟶ Y := v ≫ f
    have : Mono w := (NatTrans.mono_iff_mono_app _).2 fun ⟨⟨n⟩⟩ ↦
      (mono_iff_injective _).2 fun a b _ ↦ SSet.stdSimplex.ext a b fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _
    have hl := hf' w (show Mono w from inferInstance)
    have sq : CommSq v w f (𝟙 Y) := ⟨(Category.comp_id _).symm⟩
    obtain ⟨lift⟩ := (hl.sq_hasLift sq).exists_lift
    have hv : lift.l.app _ (f.app _ x) = x := by
      let a : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
      have hv₀ : v.app (op ⦋0⦌) a = x := SSet.yonedaEquiv_const x
      have hh := ConcreteCategory.congr_hom (congr_app lift.fac_left (op ⦋0⦌)) a
      change lift.l.app _ (f.app _ (v.app (op ⦋0⦌) a)) = v.app (op ⦋0⦌) a at hh
      simpa only [hv₀] using hh
    refine isInitial_iff_boundary.2 fun n b hb ↦ ?_
    obtain ⟨k, hk⟩ := isInitial_iff_boundary.1 h n (b ≫ lift.l) (by
      simp only [NatTrans.comp_app, comp_apply, hb, hv])
    exact ⟨k ≫ f, by rw [← Category.assoc, hk, Category.assoc, lift.fac_right, Category.comp_id]⟩
  · intro h
    refine isInitial_iff_boundary.2 fun n b hb ↦ ?_
    obtain ⟨k, hk⟩ := isInitial_iff_boundary.1 h n (b ≫ f) (by
      simp only [NatTrans.comp_app, comp_apply, hb])
    have hl := (trivialKanFibrations_iff f).1 hf (n + 1)
    have sq : CommSq b (∂Δ[n + 1]).ι f k := ⟨hk.symm⟩
    obtain ⟨lift⟩ := (hl.sq_hasLift sq).exists_lift
    exact ⟨lift.l, lift.fac_left⟩

/-- The cocone comparison for a coherent extension, provided the parallel-pair inclusion is
right anodyne. The arrows of the parallel diagram are the restrictions of the same extension. -/
private theorem colimitComparison_of_rightAnodyne {C : SSet.{u}} [C.Quasicategory]
    (p : coequalizer i₀ i₁ ⟶ C) (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (hc : ∀ j, IsColimitDiagram (coneMap (quotientDiagram i₀ i₁) j ≫ P))
    (hn : IsRightAnodyne (nerveInclusion (quotientDiagram i₀ i₁))) :
    ∃ (r : simplicialUndercategory P ⟶ simplicialUndercategory p)
      (s : simplicialUndercategory P ⟶
        simplicialUndercategory (nerveInclusion (quotientDiagram i₀ i₁) ≫ P)),
      r = simplicialUndercategoryChange P (prefixInclusion (quotientDiagram i₀ i₁)) (𝟙 C)
        (by rw [Category.comp_id, hP]) ∧
      s = simplicialUndercategoryChange P (nerveInclusion (quotientDiagram i₀ i₁)) (𝟙 C)
        (by rw [Category.comp_id]) ∧
      trivialKanFibrations r ∧ trivialKanFibrations s ∧
      ∀ c : (simplicialUndercategory P) _⦋0⦌,
        IsInfinityColimit p (r.app _ c) ↔
          IsInfinityColimit (nerveInclusion (quotientDiagram i₀ i₁) ≫ P) (s.app _ c) := by
  let r := simplicialUndercategoryChange (r := p) P (prefixInclusion (quotientDiagram i₀ i₁))
    (𝟙 C) (by rw [Category.comp_id, hP])
  let s := simplicialUndercategoryChange
    (r := nerveInclusion (quotientDiagram i₀ i₁) ≫ P) P
    (nerveInclusion (quotientDiagram i₀ i₁)) (𝟙 C) (by rw [Category.comp_id])
  have hr : trivialKanFibrations r :=
    trivialKanFibrations_decompositionRestrict (quotientDiagram i₀ i₁) p P hP hc
  have hs : trivialKanFibrations s :=
    trivialKanFibrations_simplicialUndercategoryRestrict _ hn P
  exact ⟨r, s, rfl, rfl, hr, hs, fun c ↦
    (isInitial_iff_of_trivialKanFibration hr c).symm.trans
      (isInitial_iff_of_trivialKanFibration hs c)⟩

/-- **HTT Proposition 4.4.3.1.** Let `i₀` and `i₁` embed a simplicial set `A` into `K`
with disjoint images. For a diagram `p` on their actual coequalizer, choose a colimit cone
`cK` on its pullback to `K` and a colimit cone `cA` on the common restriction to `A`.

The extension `P` retains the two chosen cones. Its restriction to the nerve of the walking
parallel pair gives the two induced arrows between their apices. Restriction of cocones on `P`
to either `p` or the parallel pair is a trivial Kan fibration. These restrictions share the
apex and carry exactly the same colimit cocones, so colimits of `p` identify with coequalizers
of the induced arrows. -/
theorem exists_coequalizer_comparison [Mono i₀] [Mono i₁]
    (h : Disjoint (Subcomplex.range i₀) (Subcomplex.range i₁))
    {C : SSet.{u}} [C.Quasicategory] (p : coequalizer i₀ i₁ ⟶ C)
    (cA : simplicialRightCone A ⟶ C) (cK : simplicialRightCone K ⟶ C)
    (hA : simplicialRightConeDiagram.app A ≫ cA = (i₀ ≫ coequalizer.π i₀ i₁) ≫ p)
    (hK : simplicialRightConeDiagram.app K ≫ cK = coequalizer.π i₀ i₁ ≫ p)
    (hcA : IsColimitDiagram cA) (hcK : IsColimitDiagram cK) :
    ∃ (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
      (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p),
      coneMap (quotientDiagram i₀ i₁) ⟨WalkingParallelPair.zero⟩ ≫ P = cA ∧
      coneMap (quotientDiagram i₀ i₁) ⟨WalkingParallelPair.one⟩ ≫ P = cK ∧
      let j := nerveInclusion (quotientDiagram i₀ i₁)
      let r := simplicialUndercategoryChange (r := p) P
        (prefixInclusion (quotientDiagram i₀ i₁)) (𝟙 C) (by rw [Category.comp_id, hP])
      let s := simplicialUndercategoryChange (r := j ≫ P) P j (𝟙 C) (by rw [Category.comp_id])
      trivialKanFibrations r ∧ trivialKanFibrations s ∧
        r ≫ simplicialUndercategoryProjection p =
          s ≫ simplicialUndercategoryProjection (j ≫ P) ∧
        ∀ c : (simplicialUndercategory P) _⦋0⦌,
          IsInfinityColimit p (r.app _ c) ↔ IsInfinityColimit (j ≫ P) (s.app _ c) := by
  let F := quotientDiagram i₀ i₁
  let c (j : ParallelPair.{u}) : simplicialRightCone (F.obj j).left ⟶ C :=
    match j with
    | ⟨WalkingParallelPair.zero⟩ => cA
    | ⟨WalkingParallelPair.one⟩ => cK
  have hc (j : ParallelPair.{u}) : IsColimitDiagram (c j) := by
    obtain ⟨j⟩ := j
    cases j
    · exact hcA
    · exact hcK
  have hw (j : ParallelPair.{u}) :
      simplicialRightConeDiagram.app (F.obj j).left ≫ c j = (F.obj j).hom ≫ p := by
    obtain ⟨j⟩ := j
    cases j
    · exact hA
    · exact hK
  obtain ⟨P, hP, hPc⟩ := (extension_and_trivialKanFibrations F p c hw hc).1
  obtain ⟨r, s, hr, hs, hTr, hTs, hcol⟩ :=
    colimitComparison_of_rightAnodyne i₀ i₁ p P hP
      (fun j ↦ hPc j ▸ hc j) (isRightAnodyne_nerveInclusion i₀ i₁ h)
  subst r s
  refine ⟨P, hP, hPc source, hPc target, hTr, hTs, ?_, hcol⟩
  rw [simplicialUndercategoryChange_projection, simplicialUndercategoryChange_projection]

/-- In any chosen extension, the two vertices of the induced parallel diagram are the apices
of the two piece cones. The two edges are the images of the distinct generators of the
walking parallel pair under this same restriction. -/
theorem parallel_pair_vertex {C : SSet.{u}}
    (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C) (j : AsSmall.{u} WalkingParallelPair) :
    (nerveInclusion (quotientDiagram i₀ i₁) ≫ P).app (op ⦋0⦌) (ComposableArrows.mk₀ j) =
      (coneMap (quotientDiagram i₀ i₁) j ≫ P).app (op ⦋0⦌)
        (simplicialRightConeVertex ((quotientDiagram i₀ i₁).obj j).left) := by
  change P.app _ (vertex (quotientDiagram i₀ i₁) j) =
    P.app _ ((coneMap (quotientDiagram i₀ i₁) j).app _ _)
  rw [coneMap_vertex]


/-! ### Homotopy classes of the induced arrows -/

section

variable {B : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over B)

private theorem reindex_vertex {n l : ℕ} (σ : ComposableArrows I n) (j : Fin (n + 1))
    (d : (Δ[0] : SSet.{u}) _⦋l⦌) :
    reindex σ (SSet.stdSimplex.asOrderHom
        ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).app _ d)) =
      (Functor.const _).obj (σ.obj j) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change σ.map (𝟙 _) = eqToHom rfl ≫ 𝟙 (σ.obj j) ≫ eqToHom rfl
    simp

private theorem concreteJoinMapRight_vertex_cellMap {n : ℕ} (σ : ComposableArrows I n)
    (j : Fin (n + 1)) :
    concreteJoinMapRight (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)) ≫ cellMap F σ =
      cellMap (pointDiagram (F.obj (σ.obj 0)).left) (ComposableArrows.mk₀ ⟨⟨⟩⟩) ≫
        (pointMap (chainMap F σ (Fin.zero_le j))).map ≫ (pointHom F (σ.obj j)).map := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  cases s with
  | leftOnly k =>
    exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs)
      (chainMap_hom_app (F := F) σ _ d).symm
  | rightOnly l =>
    exact congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs) (reindex_vertex σ j d)
  | mixed k l =>
    refine congrArg (CutFamily.Simplex.mk (D := cutFamily F) _ hs)
      (MixedData.ext_of_heq F (reindex_vertex σ j d.2) (heq_of_eq ?_))
    let L := (F.obj (σ.obj 0)).left
    change (chainMap F σ (Fin.zero_le j)).app _ d.1 =
      (chainMap F σ (Fin.zero_le j)).app _ ((chainMap (pointDiagram L)
        (ComposableArrows.mk₀ ⟨⟨⟩⟩) (le_refl 0)).app _ d.1)
    rw [chainMap_self]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cellMap_vertex {n : ℕ} (σ : ComposableArrows I n) (j : Fin (n + 1)) :
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)) ≫
      concreteJoinComparison (F.obj (σ.obj 0)).left Δ[n] ≫ cellMap F σ =
      simplicialJoinBifunctor.map (chainMap F σ (Fin.zero_le j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap F (σ.obj j) := by
  rw [← Category.assoc, concreteJoinComparison_naturality, Category.assoc,
    concreteJoinMapRight_vertex_cellMap, ← Category.assoc]
  let L := (F.obj (σ.obj 0)).left
  have hc : concreteJoinComparison L Δ[0] ≫
      cellMap (pointDiagram L) (ComposableArrows.mk₀ ⟨⟨⟩⟩) = coneComparison L :=
    (concreteJoinComparison_cellMap (pointDiagram L) ⟨⟨⟩⟩).trans (coneMap_pointDiagram L)
  rw [hc, ← Category.assoc, pointMap_coneComparison, Category.assoc]
  rfl

private theorem concreteJoinInr_cellMap {n : ℕ} (σ : ComposableArrows I n) :
    concreteJoinInr ≫ cellMap F σ = SSet.yonedaEquiv.symm σ ≫ nerveInclusion F := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply ConcreteCategory.hom_ext
  intro y
  change _ = (nerveInclusion F).app (op m) ((SSet.yonedaEquiv.symm σ).app (op m) y)
  rfl

end

section

variable {C : SSet.{u}}

private abbrev arrowChain (a : source.{u} ⟶ target.{u}) : ComposableArrows ParallelPair.{u} 1 :=
  ComposableArrows.mk₁ (X₀ := source) (X₁ := target) a

private abbrev commonPiece (p : coequalizer i₀ i₁ ⟶ C) : A ⟶ C := (i₀ ≫ coequalizer.π i₀ i₁) ≫ p

set_option backward.isDefEq.respectTransparency false in
private def sliceArrow (p : coequalizer i₀ i₁ ⟶ C)
    (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (α : source.{u} ⟶ target.{u}) :
    (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (commonPiece i₀ i₁ p) := by
  let F := quotientDiagram i₀ i₁
  let σ : ComposableArrows ParallelPair.{u} 1 := arrowChain α
  refine (simplicialUndercategoryHomEquiv (commonPiece i₀ i₁ p) Δ[1]).symm
    ⟨concreteJoinComparison A Δ[1] ≫ cellMap F σ ≫ P, ?_⟩
  change simplicialJoinInl (F.obj (σ.obj 0)).left Δ[1] ≫
    concreteJoinComparison (F.obj (σ.obj 0)).left Δ[1] ≫ cellMap F σ ≫ P = _
  rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison, ← Category.assoc,
    concreteJoinInl_cellMap, Category.assoc]
  exact congrArg (fun t ↦ (i₀ ≫ coequalizer.π i₀ i₁) ≫ t) hP

set_option backward.isDefEq.respectTransparency false in
private theorem sliceArrow_vertex (p : coequalizer i₀ i₁ ⟶ C)
    (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (α : source.{u} ⟶ target.{u}) (j : Fin 2) :
    (simplicialUndercategoryHomEquiv (commonPiece i₀ i₁ p) (Δ[0] : SSet.{u})
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫
        sliceArrow i₀ i₁ p P hP α)).val =
      simplicialJoinBifunctor.map (chainMap (quotientDiagram i₀ i₁) (arrowChain α)
        (Fin.zero_le j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (quotientDiagram i₀ i₁) ((arrowChain α).obj j) ≫ P := by
  rw [simplicialUndercategoryHomEquiv_naturality, sliceArrow, Equiv.apply_symm_apply,
    ← Category.assoc, ← Category.assoc]
  exact (congrArg (fun f ↦ f ≫ P) ((Category.assoc _ _ _).trans
    (cellMap_vertex (quotientDiagram i₀ i₁) (arrowChain α) j))).trans
      (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem sliceArrow_projection (p : coequalizer i₀ i₁ ⟶ C)
    (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (α : source.{u} ⟶ target.{u}) :
    sliceArrow i₀ i₁ p P hP α ≫ simplicialUndercategoryProjection (commonPiece i₀ i₁ p) =
      SSet.yonedaEquiv.symm (show (nerve ParallelPair.{u}) _⦋1⦌ from arrowChain α) ≫
        nerveInclusion (quotientDiagram i₀ i₁) ≫ P := by
  rw [simplicialUndercategoryProjection_homEquiv, sliceArrow, Equiv.apply_symm_apply,
    ← Category.assoc, ← Category.assoc, simplicialJoinInr_concreteJoinComparison]
  exact (congrArg (fun f ↦ f ≫ P)
    (concreteJoinInr_cellMap (quotientDiagram i₀ i₁) (arrowChain α))).trans
      (Category.assoc _ _ _)

private theorem delta_one :
    (SSet.stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
  apply congrArg SSet.stdSimplex.map
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  rfl

private theorem delta_zero :
    (SSet.stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  apply congrArg SSet.stdSimplex.map
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  rfl

private theorem sliceArrow_source (p : coequalizer i₀ i₁ ⟶ C)
    (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (α : source.{u} ⟶ target.{u}) (cA : simplicialRightCone A ⟶ C)
    (hA : simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ cA = commonPiece i₀ i₁ p)
    (hc : coneMap (quotientDiagram i₀ i₁) source ≫ P = cA) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ sliceArrow i₀ i₁ p P hP α =
      (simplicialUndercategoryHomEquiv (commonPiece i₀ i₁ p) Δ[0]).symm ⟨cA, hA⟩ := by
  apply (simplicialUndercategoryHomEquiv (commonPiece i₀ i₁ p) Δ[0]).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [delta_one, sliceArrow_vertex]
  rw [chainMap_self]
  have hmap : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      𝟙 (simplicialJoin A Δ[0]) := simplicialJoinBifunctor.map_id (A, Δ[0])
  change simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    coneMap (quotientDiagram i₀ i₁) source ≫ P = cA
  exact (congrArg (fun f ↦ f ≫ (coneMap (quotientDiagram i₀ i₁) source ≫ P :
      simplicialJoin A Δ[0] ⟶ C)) hmap).trans ((Category.id_comp _).trans hc)

private theorem sliceArrow_target (p : coequalizer i₀ i₁ ⟶ C)
    (P : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (α : source.{u} ⟶ target.{u}) (cK : simplicialRightCone K ⟶ C)
    (hc : coneMap (quotientDiagram i₀ i₁) target ≫ P = cK) :
    (simplicialUndercategoryHomEquiv (commonPiece i₀ i₁ p) Δ[0]
      (SSet.stdSimplex.δ (0 : Fin 2) ≫ sliceArrow i₀ i₁ p P hP α)).val =
      simplicialJoinBifunctor.map (((quotientDiagram i₀ i₁).map α).left ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫ cK := by
  rw [delta_zero, sliceArrow_vertex]
  change _ ≫ coneMap (quotientDiagram i₀ i₁) target ≫ P = _
  rw [hc]
  rfl

end

/-- The representative of either labelled arrow is independent of the coherent extension in
the homotopy category. Both representatives are taken from the actual parallel diagrams. -/
theorem induced_arrow_homotopy_invariant {C : SSet.{u}} [C.Quasicategory]
    (p : coequalizer i₀ i₁ ⟶ C) (cA : simplicialRightCone A ⟶ C) (cK : simplicialRightCone K ⟶ C)
    (hA : simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ cA = (i₀ ≫ coequalizer.π i₀ i₁) ≫ p)
    (hcol : IsColimitDiagram cA) (α : WalkingParallelPairHom .zero .one)
    (P P' : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
    (hP : prefixInclusion (quotientDiagram i₀ i₁) ≫ P = p)
    (hP' : prefixInclusion (quotientDiagram i₀ i₁) ≫ P' = p)
    (hPA : coneMap (quotientDiagram i₀ i₁) ⟨WalkingParallelPair.zero⟩ ≫ P = cA)
    (hPA' : coneMap (quotientDiagram i₀ i₁) ⟨WalkingParallelPair.zero⟩ ≫ P' = cA)
    (hPK : coneMap (quotientDiagram i₀ i₁) ⟨WalkingParallelPair.one⟩ ≫ P = cK)
    (hPK' : coneMap (quotientDiagram i₀ i₁) ⟨WalkingParallelPair.one⟩ ≫ P' = cK) :
    ∃ (x y : C _⦋0⦌) (e e' : C.Edge x y),
      e.edge = (nerveInclusion (quotientDiagram i₀ i₁) ≫ P).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := ⟨WalkingParallelPair.zero⟩)
          (X₁ := ⟨WalkingParallelPair.one⟩) ⟨α⟩) ∧
      e'.edge = (nerveInclusion (quotientDiagram i₀ i₁) ≫ P').app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := ⟨WalkingParallelPair.zero⟩)
          (X₁ := ⟨WalkingParallelPair.one⟩) ⟨α⟩) ∧
      SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e' := by
  let α : source.{u} ⟶ target.{u} := ⟨α⟩
  let r := commonPiece i₀ i₁ p
  let U := simplicialUndercategory r
  let u := sliceArrow i₀ i₁ p P hP α
  let v := sliceArrow i₀ i₁ p P' hP' α
  let x := (simplicialUndercategoryVertexEquiv r).symm ⟨cA, hA⟩
  let y := U.δ 0 (SSet.yonedaEquiv u)
  have hu₀ : U.δ 1 (SSet.yonedaEquiv u) = x := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, sliceArrow_source i₀ i₁ p P hP α cA hA hPA]
    exact (simplicialUndercategoryVertexEquiv_symm_apply r _).symm
  have hv₀ : U.δ 1 (SSet.yonedaEquiv v) = x := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, sliceArrow_source i₀ i₁ p P' hP' α cA hA hPA']
    exact (simplicialUndercategoryVertexEquiv_symm_apply r _).symm
  have hv₁ : U.δ 0 (SSet.yonedaEquiv v) = y := by
    have he : SSet.stdSimplex.δ (0 : Fin 2) ≫ v = SSet.stdSimplex.δ (0 : Fin 2) ≫ u := by
      apply (simplicialUndercategoryHomEquiv r Δ[0]).injective
      apply Subtype.ext
      exact (sliceArrow_target i₀ i₁ p P' hP' α cK hPK').trans
        (sliceArrow_target i₀ i₁ p P hP α cK hPK).symm
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp v 0).symm.trans
      ((congrArg SSet.yonedaEquiv he).trans (SSet.stdSimplex.yonedaEquiv_δ_comp u 0))
  let e : U.Edge x y := SSet.Edge.mk (SSet.yonedaEquiv u) hu₀ rfl
  let e' : U.Edge x y := SSet.Edge.mk (SSet.yonedaEquiv v) hv₀ hv₁
  have hx : IsInfinityColimit r x := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    simpa only [x, Equiv.apply_symm_apply] using hcol
  let : U.Quasicategory := quasicategory_simplicialUndercategory r
  obtain ⟨hi⟩ := ((isInfinityColimit_iff_isHInitial r x).1 hx).isInitial_homotopyCategory
  let π := simplicialUndercategoryProjection r
  let N := nerve ParallelPair.{u}
  let d : N _⦋1⦌ := arrowChain α
  let edgeMap := (SSet.yonedaEquiv (X := N) (n := ⦋1⦌)).symm d
  have hproj (Q : decompositionSSet (quotientDiagram i₀ i₁) ⟶ C)
      (hQ : prefixInclusion (quotientDiagram i₀ i₁) ≫ Q = p) :
      π.app (op ⦋1⦌) (SSet.yonedaEquiv (sliceArrow i₀ i₁ p Q hQ α)) =
        (nerveInclusion (quotientDiagram i₀ i₁) ≫ Q).app (op ⦋1⦌) d := by
    let k := nerveInclusion (quotientDiagram i₀ i₁) ≫ Q
    calc
      _ = SSet.yonedaEquiv (sliceArrow i₀ i₁ p Q hQ α ≫ π) :=
        (SSet.yonedaEquiv_comp _ _).symm
      _ = SSet.yonedaEquiv (edgeMap ≫ k) :=
        congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ C ↦ SSet.yonedaEquiv f)
          (sliceArrow_projection i₀ i₁ p Q hQ α)
      _ = k.app (op ⦋1⦌) d := (SSet.yonedaEquiv_comp _ _).trans
        (congrArg (k.app (op ⦋1⦌)) (Equiv.apply_symm_apply _ d))
  refine ⟨_, _, e.map π, e'.map π, hproj P hP, hproj P' hP', ?_⟩
  exact congrArg ((SSet.mapHomotopyCategory π).map)
    (hi.hom_ext (SSet.HomotopyCategory.homMk e) (SSet.HomotopyCategory.homMk e'))


end CoequalizerColimitDecomposition
end
end HigherToposTheory
