module

import Mathlib.CategoryTheory.Limits.Types.Pushouts
import HigherToposTheory.Chapter2.RelativeCones
public import HigherToposTheory.Chapter2.CoherentFirstFiberComparison
public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter4.ConcreteJoin
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import LeanFormalizations.Quasicategories.Cofinality
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace

/-!
# A quasicategorical model of a relative right cone

For a right fibration `p : X ⟶ C`, a mixed simplex in this model consists of
an old simplex `Δ[k] ⟶ C` and a family `Δ[k] × Δ[l] ⟶ X` over that simplex.
The two pure pieces are `C` and the cone point. The original relative right
cone maps to this model by taking families constant in the cone-point block.
The cut and its restriction operators come from `DiagramDecomposition.CutFamily`.

In a mixed horn, the prescribed families assemble over the pushout product
of a horn in one block and a boundary in the other. A right horn in the old
block lifts by right anodyneness. A horn in the cone-point block lifts in the
Kan fibration between section spaces of the old simplex and its boundary.

Pulling back the slice at the cone point along the inclusion of `C`
recovers `p` by a strict pullback. A simplex of the slice over a specified
old simplex is precisely a family with a one-point cone block. The right
mapping space from an old vertex to the cone point recovers the strict
fiber of `p` at that vertex. Composing with the comparison to this model
detects the first-fiber map used in
[HTT Proposition 4.4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=318).
The strict slice presentation is also used in the arbitrary-base argument for
[HTT Corollary 2.2.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=104).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SimplexCategory MonoidalCategory HomotopicalAlgebra
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)
open AugmentedSimplexCategory (tensorObjOf tensorHomOf inl' inr' inl'_eval inr'_eval)
open SSet (stdSimplex)

set_option backward.isDefEq.respectTransparency false
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
  (enrichedFunctorCategory homMap realizedHomMap)
attribute [local instance] enrichedFunctorCategory
open HigherToposTheory.DiagramDecomposition (CutFamily joinFamily concreteJoinComparison JoinData
  joinAct)
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator PulledCut castOrdinal)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

universe u

variable {X C : SSet.{u}}

/-! ## The rectangular cone and its projection -/

@[ext] private structure ConeBox (p : X ⟶ C) (k l : ℕ) where
  base : (Δ[k] : SSet.{u}) ⟶ C
  family : (Δ[k] : SSet.{u}) ⊗ Δ[l] ⟶ X
  over_base : family ≫ p = fst _ _ ≫ base

private def ConeBox.restrict {p : X ⟶ C} {k l k' l' : ℕ} (b : ConeBox p k l)
    (a : ⦋k'⦌ ⟶ ⦋k⦌) (a' : ⦋l'⦌ ⟶ ⦋l⦌) : ConeBox p k' l' where
  base := SSet.stdSimplex.map a ≫ b.base
  family := (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map a') ≫ b.family
  over_base := by rw [Category.assoc, b.over_base, CartesianMonoidalCategory.tensorHom_fst_assoc]

private theorem ConeBox.restrict_id {p : X ⟶ C} {k l : ℕ} (b : ConeBox p k l) :
    b.restrict (𝟙 _) (𝟙 _) = b := by
  cases b
  simp [ConeBox.restrict]

private theorem ConeBox.restrict_comp {p : X ⟶ C} {k l k' l' k'' l'' : ℕ} (b : ConeBox p k l)
    (a : ⦋k'⦌ ⟶ ⦋k⦌) (a' : ⦋l'⦌ ⟶ ⦋l⦌) (c : ⦋k''⦌ ⟶ ⦋k'⦌) (c' : ⦋l''⦌ ⟶ ⦋l'⦌) :
    (b.restrict a a').restrict c c' = b.restrict (c ≫ a) (c' ≫ a') := by
  cases b
  simp [ConeBox.restrict, Category.assoc]

private abbrev coneBoxData (p : X ⟶ C) (s : Shape) : Type u :=
  match s with
  | .leftOnly k => C _⦋k⦌
  | .rightOnly l => (Δ[0] : SSet.{u}) _⦋l⦌
  | .mixed k l => ConeBox p k l

private def coneBoxAct {p : X ⟶ C} {n o : Shape} (f : BlockOperator n o)
    (b : coneBoxData p o) : coneBoxData p n :=
  match n, o with
  | .leftOnly _, .leftOnly _ => C.map (mkHom f.front).op b
  | .rightOnly _, .rightOnly _ => (Δ[0] : SSet.{u}).map (mkHom f.back).op b
  | .leftOnly _, .mixed _ _ => SSet.yonedaEquiv (SSet.stdSimplex.map (mkHom f.front) ≫ b.base)
  | .rightOnly _, .mixed _ _ => SSet.stdSimplex.const 0 0 _
  | .mixed _ _, .mixed _ _ => b.restrict (mkHom f.front) (mkHom f.back)
  | .leftOnly _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .mixed _ _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .rightOnly _, .leftOnly _ => Fin.elim0 (f.back 0)
  | .mixed _ _, .leftOnly _ => Fin.elim0 (f.back 0)

private theorem boxPointEq {n : ℕ} (a b : (Δ[0] : SSet.{u}) _⦋n⦌) : a = b := by
  apply SSet.stdSimplex.ext
  intro j
  exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm

private abbrev coneBoxFamily (p : X ⟶ C) : CutFamily.{u} where
  Data := coneBoxData p
  act := coneBoxAct
  act_id {s} b := by
    cases s with
    | leftOnly n => exact Functor.map_id_apply C (op ⦋n⦌) b
    | rightOnly n => exact Functor.map_id_apply (Δ[0] : SSet.{u}) (op ⦋n⦌) b
    | mixed k l => exact b.restrict_id
  act_comp {a b c} f g x := by
    cases a <;> cases b <;> cases c
    all_goals
      first
      | exact Fin.elim0 (f.front 0)
      | exact Fin.elim0 (f.back 0)
      | exact Fin.elim0 (g.front 0)
      | exact Fin.elim0 (g.back 0)
      | exact (Functor.map_comp_apply _ _ _ _).symm
      | exact ConeBox.restrict_comp _ _ _ _ _
      | (simp only [coneBoxAct, ConeBox.restrict, SSet.yonedaEquiv_naturality];
          rw [← Category.assoc, ← SSet.stdSimplex.map_comp]; rfl)
      | exact boxPointEq _ _

private abbrev coneBoxSSet (p : X ⟶ C) : SSet.{u} := (coneBoxFamily p).toSSet

private def coneBoxBase (p : X ⟶ C) : C ⟶ coneBoxSSet p where
  app n := TypeCat.ofHom fun x ↦
    (⟨.leftOnly n.unop.len, rfl, x⟩ : (coneBoxFamily p).Simplex n.unop.len)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (CutFamily.Simplex.restrict_leftOnly (D := coneBoxFamily p) x f.unop.toOrderHom).symm

private def coneBoxTip (p : X ⟶ C) : (Δ[0] : SSet.{u}) ⟶ coneBoxSSet p where
  app n := TypeCat.ofHom fun x ↦
    (⟨.rightOnly n.unop.len, Nat.zero_add _, x⟩ : (coneBoxFamily p).Simplex n.unop.len)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (CutFamily.Simplex.restrict_rightOnly (D := coneBoxFamily p) x f.unop.toOrderHom).symm

private def coneBoxConstantData (p : X ⟶ C) (s : Shape) :
    JoinData X (Δ[0] : SSet.{u}) s → coneBoxData p s :=
  match s with
  | .leftOnly k => fun x ↦ p.app (op ⦋k⦌) x
  | .rightOnly _ => id
  | .mixed _ _ => fun x ↦
    ⟨SSet.yonedaEquiv.symm x.1 ≫ p, fst _ _ ≫ SSet.yonedaEquiv.symm x.1, Category.assoc _ _ _⟩

private def coneBoxConstantHom (p : X ⟶ C) :
    (joinFamily X (Δ[0] : SSet.{u})).Hom (coneBoxFamily p) where
  app := coneBoxConstantData p
  comm {a b} f x := by
    cases a <;> cases b
    all_goals try rfl
    all_goals try exact Fin.elim0 (f.front 0)
    all_goals try exact Fin.elim0 (f.back 0)
    case leftOnly.leftOnly => exact NatTrans.naturality_apply p _ _
    case rightOnly.mixed => exact boxPointEq _ _
    case mixed.mixed =>
      apply ConeBox.ext
      · simp only [coneBoxConstantData, joinFamily, joinAct, coneBoxAct,
          ConeBox.restrict, ← SSet.yonedaEquiv_symm_naturality_left, Category.assoc]
      · simp only [coneBoxConstantData, joinFamily, joinAct, coneBoxAct,
          ConeBox.restrict, ← SSet.yonedaEquiv_symm_naturality_left,
          CartesianMonoidalCategory.tensorHom_fst_assoc]

private def coneBoxJoin (p : X ⟶ C) :
    simplicialJoin X (Δ[0] : SSet.{u}) ⟶ coneBoxSSet p :=
  concreteJoinComparison X Δ[0] ≫ (coneBoxConstantHom p).toSSetHom

private theorem coneBoxJoin_inl (p : X ⟶ C) :
    simplicialJoinInl X Δ[0] ≫ coneBoxJoin p = p ≫ coneBoxBase p := by
  rw [coneBoxJoin, ← Category.assoc, DiagramDecomposition.simplicialJoinInl_concreteJoinComparison]
  rfl

private theorem coneBoxJoin_inr (p : X ⟶ C) :
    simplicialJoinInr X Δ[0] ≫ coneBoxJoin p = coneBoxTip p := by
  rw [coneBoxJoin, ← Category.assoc, DiagramDecomposition.simplicialJoinInr_concreteJoinComparison]
  rfl

private def relativeRightConeToBox (p : X ⟶ C) :
    simplicialRelativeRightCone p ⟶ coneBoxSSet p :=
  pushout.desc (coneBoxJoin p) (coneBoxBase p) (coneBoxJoin_inl p)

private theorem coneBoxJoin_degree {p : X ⟶ C} {d : SimplexCategoryᵒᵖ}
    (z : (simplicialJoin X (Δ[0] : SSet.{u})).obj d) :
    (coneBoxJoin p).app d z =
      (coneBoxConstantHom p).toSSetHom.app d ((concreteJoinComparison X Δ[0]).app d z) :=
  rfl

private theorem concreteJoinInl_degree {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    (concreteJoinComparison X Δ[0]).app d ((simplicialJoinInl X Δ[0]).app d x) =
      ⟨.leftOnly d.unop.len, rfl, x⟩ := by
  exact ConcreteCategory.congr_hom (congr_app
    (DiagramDecomposition.simplicialJoinInl_concreteJoinComparison (L := X)
      (Y := (Δ[0] : SSet.{u}))) d) x

private theorem coneBoxJoin_isPullbackBase (p : X ⟶ C) :
    IsPullback p (simplicialJoinInl X Δ[0]) (coneBoxBase p) (coneBoxJoin p) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  let e := (concreteJoinComparison X (Δ[0] : SSet.{u})).app d
  have he : Function.Injective e := (CategoryTheory.isIso_iff_bijective e).1 inferInstance |>.1
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨congr_app (coneBoxJoin_inl p).symm d, ?_, ?_⟩
  · intro x y h
    exact eq_of_heq (CutFamily.Simplex.mk.inj
      ((concreteJoinInl_degree x).symm.trans
        ((congrArg e h.2).trans (concreteJoinInl_degree y)))).2
  · intro a b h
    have hs : (e b).shape = .leftOnly d.unop.len := by
      exact congrArg (fun z : (coneBoxFamily p).Simplex d.unop.len ↦ z.shape) h.symm
    generalize hval : e b = v at hs
    obtain ⟨shape, hz, z⟩ := v
    change shape = _ at hs
    subst shape
    have hb : (simplicialJoinInl X Δ[0]).app d z = b :=
      he ((concreteJoinInl_degree z).trans hval.symm)
    refine ⟨z, ?_, hb⟩
    have hv := h
    rw [← hb, coneBoxJoin_degree, concreteJoinInl_degree] at hv
    exact eq_of_heq (CutFamily.Simplex.mk.inj hv.symm).2

private theorem coneBoxJoin_injective_outside_base (p : X ⟶ C)
    (d : SimplexCategoryᵒᵖ) (a b : (simplicialJoin X (Δ[0] : SSet.{u})).obj d)
    (ha : a ∉ Set.range ((simplicialJoinInl X Δ[0]).app d))
    (_hb : b ∉ Set.range ((simplicialJoinInl X Δ[0]).app d))
    (h : (coneBoxJoin p).app d a = (coneBoxJoin p).app d b) : a = b := by
  let e := (concreteJoinComparison X (Δ[0] : SSet.{u})).app d
  have he : Function.Injective e := (CategoryTheory.isIso_iff_bijective e).1 inferInstance |>.1
  have hcut : (e a).shape = (e b).shape :=
    congrArg (fun z : (coneBoxFamily p).Simplex d.unop.len ↦ z.shape) h
  apply he
  rw [coneBoxJoin_degree, coneBoxJoin_degree] at h
  generalize hex : e a = a' at hcut h ⊢
  generalize hey : e b = b' at hcut h ⊢
  obtain ⟨x, hx, xData⟩ := a'
  obtain ⟨y, hy, yData⟩ := b'
  change x = y at hcut
  subst y
  cases x with
  | leftOnly n =>
    obtain rfl : n = d.unop.len := Nat.succ.inj hx
    exact (ha ⟨xData, he ((concreteJoinInl_degree xData).trans hex.symm)⟩).elim
  | rightOnly n =>
    have hd := eq_of_heq (CutFamily.Simplex.mk.inj h).2
    exact congrArg (CutFamily.Simplex.mk _ _) hd
  | mixed k l =>
    have hd := eq_of_heq (CutFamily.Simplex.mk.inj h).2
    have hf := congrArg ConeBox.family hd
    let j := lift (𝟙 (Δ[k] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (l + 1))))
    have hu : j ≫ fst _ _ = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
    have hw := congrArg (j ≫ ·) hf
    change j ≫ fst _ _ ≫ SSet.yonedaEquiv.symm xData.1 =
      j ≫ fst _ _ ≫ SSet.yonedaEquiv.symm yData.1 at hw
    rw [← Category.assoc, ← Category.assoc, hu, Category.id_comp, Category.id_comp] at hw
    exact congrArg (CutFamily.Simplex.mk _ _)
      (Prod.ext (SSet.yonedaEquiv.symm.injective hw) (boxPointEq _ _))

private theorem mono_relativeRightConeToBox (p : X ⟶ C) : Mono (relativeRightConeToBox p) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let P := IsPushout.of_hasPushout (simplicialJoinInl X (Δ[0] : SSet.{u})) p
  have hP := P.flip.map E
  have hQ := (coneBoxJoin_isPullbackBase p).map E
  let : Mono (E.map (coneBoxBase p)) := by
    change Mono ((coneBoxBase p).app d)
    exact (CategoryTheory.mono_iff_injective _).2
      (fun a b h ↦ eq_of_heq (CutFamily.Simplex.mk.inj h).2)
  exact Types.mono_of_isPushout_of_isPullback hP hQ
    (congr_app (pushout.inr_desc (coneBoxJoin p) (coneBoxBase p) (coneBoxJoin_inl p)) d)
    (congr_app (pushout.inl_desc (coneBoxJoin p) (coneBoxBase p) (coneBoxJoin_inl p)) d)
    (coneBoxJoin_injective_outside_base p d)

private def coneBoxProjectData (p : X ⟶ C) (s : Shape) :
    coneBoxData p s → JoinData C (Δ[0] : SSet.{u}) s :=
  match s with
  | .leftOnly _ => id
  | .rightOnly _ => id
  | .mixed _ _ => fun x ↦ (SSet.yonedaEquiv x.base, SSet.stdSimplex.const 0 0 _)

private def coneBoxProjectHom (p : X ⟶ C) :
    (coneBoxFamily p).Hom (joinFamily C (Δ[0] : SSet.{u})) where
  app := coneBoxProjectData p
  comm {a b} f x := by
    cases a <;> cases b
    all_goals try rfl
    all_goals try exact Fin.elim0 (f.front 0)
    all_goals try exact Fin.elim0 (f.back 0)
    case leftOnly.mixed => exact (SSet.yonedaEquiv_naturality _ _).symm
    case mixed.mixed => exact Prod.ext (SSet.yonedaEquiv_naturality _ _).symm (boxPointEq _ _)

private abbrev coneBoxProject (p : X ⟶ C) :
    coneBoxSSet p ⟶ DiagramDecomposition.concreteJoin C (Δ[0] : SSet.{u}) :=
  (coneBoxProjectHom p).toSSetHom

/-! ## Lifting families over products of simplices -/

private theorem exists_sectionBox_lift {A B V W : SSet.{u}} {p : X ⟶ C}
    (hp : rightFibrations p) (σ : B ⟶ C) (i : A ⟶ B) [Mono i] (j : V ⟶ W)
    (hj : SSet.anodyneExtensions j) (sq : (curriedTensor SSet.{u}).PushoutObjObj i j)
    (a : sq.pt ⟶ X) (h : a ≫ p = sq.ι ≫ fst B W ≫ σ) :
    ∃ b : B ⊗ W ⟶ X, sq.ι ≫ b = a ∧ b ≫ p = fst B W ≫ σ := by
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  let r := sectionSpaceRestriction i p σ
  let : (sectionSpace p (i ≫ σ)).KanComplex := kanComplex_sectionSpace_right hp _
  obtain ⟨_, _, _, hs⟩ := isPullback_sectionSpaceRestriction i p σ q
  have hr : rightFibrations r := rightFibrations.of_isPullback hs
    (rightFibrations_internalHomComparison hp q)
  let : Fibration r := fibration_of_rightFibrations_of_kanComplex r hr
  let left := sq.inr ≫ a
  let right := sq.inl ≫ a
  have hl : left ≫ p = fst A W ≫ i ≫ σ := by
    dsimp only [left]
    rw [Category.assoc, h, ← Category.assoc sq.inr, sq.inr_ι]
    exact CartesianMonoidalCategory.whiskerRight_fst_assoc i W σ
  have hR : right ≫ p = fst B V ≫ σ := by
    dsimp only [right]
    rw [Category.assoc, h, ← Category.assoc sq.inl, sq.inl_ι]
    exact CartesianMonoidalCategory.whiskerLeft_fst_assoc B j σ
  let l := (sectionSpaceHomEquiv p (i ≫ σ) W).symm ⟨left, hl⟩
  let k := (sectionSpaceHomEquiv p σ V).symm ⟨right, hR⟩
  have hkl : k ≫ r = j ≫ l := by
    apply (sectionSpaceHomEquiv p (i ≫ σ) V).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_parameter,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change i ▷ V ≫ sq.inl ≫ a = A ◁ j ≫ sq.inr ≫ a
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a) sq.isPushout.w
  let liftSquare : CommSq k j r l := ⟨hkl⟩
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hj
  obtain ⟨b⟩ := ((hj r ((SSet.modelCategoryQuillen.fibration_iff r).1 inferInstance)).sq_hasLift
    liftSquare).exists_lift
  let β := sectionSpaceHomEquiv p σ W b.l
  refine ⟨β.val, ?_, β.property⟩
  apply sq.isPushout.hom_ext
  · rw [← Category.assoc, sq.inl_ι]
    change B ◁ j ≫ β.val = right
    rw [← sectionSpaceHomEquiv_comp_parameter, b.fac_left, Equiv.apply_symm_apply]
  · rw [← Category.assoc, sq.inr_ι]
    change i ▷ W ≫ β.val = left
    rw [← sectionSpaceHomEquiv_comp_restriction, b.fac_right, Equiv.apply_symm_apply]

private abbrev gridSimplex {k l : ℕ} (d : SimplexCategoryᵒᵖ)
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[l]).obj d) :
    (Δ[k + l + 1] : SSet.{u}).obj (op (tensorObjOf d.unop d.unop)) :=
  stdSimplex.objEquiv.symm (tensorHomOf (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2))

private theorem gridSimplex_map {k l : ℕ} {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[l]).obj d) :
    gridSimplex d' (((Δ[k] : SSet.{u}) ⊗ Δ[l]).map f z) =
      (Δ[k + l + 1] : SSet.{u}).map (tensorHomOf f.unop f.unop).op (gridSimplex d z) := by
  obtain ⟨a, b⟩ := z
  change stdSimplex.objEquiv.symm (tensorHomOf (f.unop ≫ stdSimplex.objEquiv a)
    (f.unop ≫ stdSimplex.objEquiv b)) = _
  rw [stdSimplex.map_objEquiv_symm]
  exact congrArg stdSimplex.objEquiv.symm (tensorHomOf_comp _ _ _ _).symm

private def coneBoxGrid {k l : ℕ} (A : (Δ[k + l + 1] : SSet.{u}).Subcomplex) :
    ((Δ[k] : SSet.{u}) ⊗ Δ[l]).Subcomplex where
  obj d := {z | gridSimplex d z ∈ A.obj _}
  map f z hz := by
    change gridSimplex _ (((Δ[k] : SSet.{u}) ⊗ Δ[l]).map f z) ∈ A.obj _
    rw [gridSimplex_map]
    exact A.map _ hz

private theorem boxBlockTensor_val {k l k' l' : ℕ}
    (α : ⦋k'⦌ ⟶ ⦋k⦌) (β : ⦋l'⦌ ⟶ ⦋l⦌)
    (h' : (Shape.mixed k' l').total = k' + l' + 1 + 1)
    (i : Fin (Shape.mixed k' l').total) :
    ((⟨α.toOrderHom, β.toOrderHom⟩ : BlockOperator (.mixed k' l') (.mixed k l)).toOrderHom i).val =
      ((tensorHomOf α β).toOrderHom (Fin.cast h' i)).val := by
  let f : BlockOperator (.mixed k' l') (.mixed k l) := ⟨α.toOrderHom, β.toOrderHom⟩
  cases i using Fin.addCases with
  | left i =>
    have hi := congrArg (fun t : ⦋k'⦌ ⟶ ⦋k + l + 1⦌ ↦ (t.toOrderHom i).val)
      (inl_comp_tensorHomOf α β)
    change (f.toOrderHom (Fin.castAdd (l' + 1) i)).val = _
    rw [BlockOperator.toOrderHom_front]
    change ((α.toOrderHom i).val) = _
    have hi' : Fin.cast h' (Fin.castAdd (l' + 1) i) = (inl' ⦋k'⦌ ⦋l'⦌).toOrderHom i :=
      Fin.ext (by rw [inl'_eval])
    rw [hi']
    change _ = ((inl' ⦋k⦌ ⦋l⦌).toOrderHom (α.toOrderHom i)).val at hi
    rw [inl'_eval] at hi
    exact hi.symm
  | right i =>
    have hi := congrArg (fun t : ⦋l'⦌ ⟶ ⦋k + l + 1⦌ ↦ (t.toOrderHom i).val)
      (inr_comp_tensorHomOf α β)
    change (f.toOrderHom (Fin.natAdd (k' + 1) i)).val = _
    rw [BlockOperator.toOrderHom_back]
    change k + 1 + (β.toOrderHom i).val = _
    have hi' : Fin.cast h' (Fin.natAdd (k' + 1) i) = (inr' ⦋k'⦌ ⦋l'⦌).toOrderHom i :=
      Fin.ext (by rw [inr'_eval])
    rw [hi']
    change _ = ((inr' ⦋k⦌ ⦋l⦌).toOrderHom (β.toOrderHom i)).val at hi
    rw [inr'_eval] at hi
    exact hi.symm

private theorem restrict_mixed_tensorHom {D : CutFamily.{u}} {k l k' l' : ℕ}
    (x : D.Data (.mixed k l)) (α : ⦋k'⦌ ⟶ ⦋k⦌) (β : ⦋l'⦌ ⟶ ⦋l⦌)
    (h : (Shape.mixed k l).total = k + l + 1 + 1)
    (h' : (Shape.mixed k' l').total = k' + l' + 1 + 1) :
    (⟨.mixed k l, h, x⟩ : D.Simplex (k + l + 1)).restrict (tensorHomOf α β).toOrderHom =
      ⟨.mixed k' l', h', D.act (⟨α.toOrderHom, β.toOrderHom⟩ : BlockOperator (.mixed k' l') (.mixed k l)) x⟩ := by
  let f : BlockOperator (.mixed k' l') (.mixed k l) := ⟨α.toOrderHom, β.toOrderHom⟩
  apply CutFamily.Simplex.restrict_of_operator
    (⟨.mixed k l, h, x⟩ : D.Simplex (k + l + 1)) f h' (tensorHomOf α β).toOrderHom
  exact boxBlockTensor_val α β h'

private theorem gridSimplex_eval_inl {k l d : ℕ}
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[l]) _⦋d⦌) (i : Fin (d + 1)) :
    gridSimplex (op ⦋d⦌) z ((inl' ⦋d⦌ ⦋d⦌).toOrderHom i) =
      (inl' ⦋k⦌ ⦋l⦌).toOrderHom (z.1 i) := by
  exact congrArg (fun f : ⦋d⦌ ⟶ ⦋k + l + 1⦌ ↦ f.toOrderHom i)
    (inl_comp_tensorHomOf (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2))

private theorem gridSimplex_eval_inr {k l d : ℕ}
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[l]) _⦋d⦌) (i : Fin (d + 1)) :
    gridSimplex (op ⦋d⦌) z ((inr' ⦋d⦌ ⦋d⦌).toOrderHom i) =
      (inr' ⦋k⦌ ⦋l⦌).toOrderHom (z.2 i) := by
  exact congrArg (fun f : ⦋d⦌ ⟶ ⦋k + l + 1⦌ ↦ f.toOrderHom i)
    (inr_comp_tensorHomOf (stdSimplex.objEquiv z.1) (stdSimplex.objEquiv z.2))

private theorem gridBlocksDisjoint {k l : ℕ} (i : Fin (k + 1)) (j : Fin (l + 1)) :
    (inl' ⦋k⦌ ⦋l⦌).toOrderHom i ≠ (inr' ⦋k⦌ ⦋l⦌).toOrderHom j := by
  intro e
  have h := congrArg Fin.val e
  rw [inl'_eval, inr'_eval] at h
  change i.val = k + 1 + j.val at h
  have hi := i.isLt
  omega

private theorem gridSimplex_inl_mem_range {k l d : ℕ}
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[l]) _⦋d⦌) (i : Fin (k + 1)) :
    (inl' ⦋k⦌ ⦋l⦌).toOrderHom i ∈ Set.range (gridSimplex (op ⦋d⦌) z) ↔ i ∈ Set.range z.1 := by
  constructor
  · rintro ⟨j, hj⟩
    rcases block_cases ⦋d⦌ ⦋d⦌ j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [gridSimplex_eval_inl] at hj
      refine ⟨a, Fin.ext ?_⟩
      have := congrArg Fin.val hj
      simpa only [inl'_eval, Fin.val_cast, Fin.val_castAdd] using this
    · rw [gridSimplex_eval_inr] at hj
      exact (gridBlocksDisjoint i (z.2 b) hj.symm).elim
  · rintro ⟨a, rfl⟩
    exact ⟨_, gridSimplex_eval_inl z a⟩

private theorem gridSimplex_inr_mem_range {k l d : ℕ}
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[l]) _⦋d⦌) (i : Fin (l + 1)) :
    (inr' ⦋k⦌ ⦋l⦌).toOrderHom i ∈ Set.range (gridSimplex (op ⦋d⦌) z) ↔ i ∈ Set.range z.2 := by
  constructor
  · rintro ⟨j, hj⟩
    rcases block_cases ⦋d⦌ ⦋d⦌ j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [gridSimplex_eval_inl] at hj
      exact (gridBlocksDisjoint (z.1 a) i hj).elim
    · rw [gridSimplex_eval_inr] at hj
      refine ⟨b, Fin.ext ?_⟩
      have h := congrArg Fin.val hj
      simpa only [inr'_eval, Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] using h
  · rintro ⟨b, rfl⟩
    exact ⟨_, gridSimplex_eval_inr z b⟩

private theorem coneBoxGrid_horn_inl {k l : ℕ} (i : Fin (k + 1)) :
    coneBoxGrid (SSet.horn.{u} (k + l + 1) ((inl' ⦋k⦌ ⦋l⦌).toOrderHom i)) =
      (SSet.horn.{u} k i).unionProd (SSet.boundary l) := by
  ext d z
  obtain ⟨⟨d⟩⟩ := d
  change gridSimplex (op ⦋d⦌) z ∈
      (SSet.horn.{u} (k + l + 1) ((inl' ⦋k⦌ ⦋l⦌).toOrderHom i)).obj _ ↔
    z ∈ ((SSet.horn.{u} k i).unionProd (SSet.boundary l)).obj _
  refine (SSet.mem_horn_iff_notMem_range _ _).trans
    (Iff.trans ?_ ((SSet.Subcomplex.mem_unionProd_iff (SSet.horn k i) (SSet.boundary l) z).trans
      or_comm).symm)
  rw [SSet.mem_horn_iff_notMem_range, SSet.mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j, hj, hmiss⟩
    rcases block_cases ⦋k⦌ ⦋l⦌ j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, fun h ↦ hj (congrArg _ h), mt (gridSimplex_inl_mem_range z a).2 hmiss⟩
    · exact Or.inr ⟨b, mt (gridSimplex_inr_mem_range z b).2 hmiss⟩
  · rintro (⟨a, hne, hmiss⟩ | ⟨b, hmiss⟩)
    · refine ⟨(inl' ⦋k⦌ ⦋l⦌).toOrderHom a, ?_, mt (gridSimplex_inl_mem_range z a).1 hmiss⟩
      intro he
      apply hne
      exact Fin.ext (by simpa only [inl'_eval, Fin.val_cast, Fin.val_castAdd] using congrArg Fin.val he)
    · exact ⟨(inr' ⦋k⦌ ⦋l⦌).toOrderHom b, (gridBlocksDisjoint i b).symm,
        mt (gridSimplex_inr_mem_range z b).1 hmiss⟩

private theorem coneBoxGrid_horn_inr {k l : ℕ} (i : Fin (l + 1)) :
    coneBoxGrid (SSet.horn.{u} (k + l + 1) ((inr' ⦋k⦌ ⦋l⦌).toOrderHom i)) =
      (SSet.boundary.{u} k).unionProd (SSet.horn l i) := by
  ext d z
  obtain ⟨⟨d⟩⟩ := d
  change gridSimplex (op ⦋d⦌) z ∈
      (SSet.horn.{u} (k + l + 1) ((inr' ⦋k⦌ ⦋l⦌).toOrderHom i)).obj _ ↔
    z ∈ ((SSet.boundary.{u} k).unionProd (SSet.horn l i)).obj _
  refine (SSet.mem_horn_iff_notMem_range _ _).trans
    (Iff.trans ?_ ((SSet.Subcomplex.mem_unionProd_iff (SSet.boundary k) (SSet.horn l i) z).trans
      or_comm).symm)
  rw [SSet.mem_boundary_iff_notMem_range, SSet.mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j, hj, hmiss⟩
    rcases block_cases ⦋k⦌ ⦋l⦌ j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, mt (gridSimplex_inl_mem_range z a).2 hmiss⟩
    · exact Or.inr ⟨b, fun h ↦ hj (congrArg _ h), mt (gridSimplex_inr_mem_range z b).2 hmiss⟩
  · rintro (⟨a, hmiss⟩ | ⟨b, hne, hmiss⟩)
    · exact ⟨(inl' ⦋k⦌ ⦋l⦌).toOrderHom a, gridBlocksDisjoint a i,
        mt (gridSimplex_inl_mem_range z a).1 hmiss⟩
    · refine ⟨(inr' ⦋k⦌ ⦋l⦌).toOrderHom b, ?_, mt (gridSimplex_inr_mem_range z b).1 hmiss⟩
      intro he
      apply hne
      apply Fin.ext
      have h := congrArg Fin.val he
      simpa only [inr'_eval, Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] using h

private theorem mixed_total (k l : ℕ) : (Shape.mixed k l).total = k + l + 1 + 1 := by
  change (k + 1) + (l + 1) = k + l + 1 + 1
  omega

private def boxMixedSimplex {D : CutFamily.{u}} {k l : ℕ} (v : D.Data (.mixed k l)) :
    (Δ[k + l + 1] : SSet.{u}) ⟶ D.toSSet :=
  SSet.yonedaEquiv.symm (⟨.mixed k l, mixed_total k l, v⟩ : D.Simplex (k + l + 1))

private theorem boxMixedSimplex_yoneda {D : CutFamily.{u}} {k l : ℕ} (v : D.Data (.mixed k l)) :
    SSet.yonedaEquiv (boxMixedSimplex v) = ⟨.mixed k l, mixed_total k l, v⟩ :=
  Equiv.apply_symm_apply _ _

private theorem boxMixedSimplex_app {D : CutFamily.{u}} {k l m n : ℕ}
    (v : D.Data (.mixed k l)) (α : ⦋m⦌ ⟶ ⦋k⦌) (β : ⦋n⦌ ⟶ ⦋l⦌) :
    (boxMixedSimplex v).app (op ⦋m + n + 1⦌) (stdSimplex.objEquiv.symm (tensorHomOf α β)) =
      ⟨.mixed m n, mixed_total m n,
        D.act (⟨α.toOrderHom, β.toOrderHom⟩ : BlockOperator (.mixed m n) (.mixed k l)) v⟩ := by
  rw [← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
    boxMixedSimplex_yoneda]
  exact restrict_mixed_tensorHom v α β _ _

private def boxMixedTarget {k l : ℕ} (σ : (Δ[k] : SSet.{u}) ⟶ C) :
    (Δ[k + l + 1] : SSet.{u}) ⟶ DiagramDecomposition.concreteJoin C (Δ[0] : SSet.{u}) :=
  boxMixedSimplex (D := joinFamily C _) (k := k) (l := l)
    (SSet.yonedaEquiv σ, SSet.stdSimplex.const 0 0 _)

@[ext] private structure BoxProbe {k l : ℕ} (A : (Δ[k + l + 1] : SSet.{u}).Subcomplex) (m n : ℕ) where
  front : ⦋m⦌ ⟶ ⦋k⦌
  back : ⦋n⦌ ⟶ ⦋l⦌
  mem : stdSimplex.objEquiv.symm (tensorHomOf front back) ∈ A.obj (op ⦋m + n + 1⦌)

private abbrev BoxProbe.simplex {k l m n : ℕ} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    (v : BoxProbe A m n) : (A : SSet.{u}) _⦋m + n + 1⦌ :=
  ⟨_, v.mem⟩

private def BoxProbe.pre {k l m n m' n' : ℕ} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    (v : BoxProbe A m n) (α : ⦋m'⦌ ⟶ ⦋m⦌) (β : ⦋n'⦌ ⟶ ⦋n⦌) : BoxProbe A m' n' where
  front := α ≫ v.front
  back := β ≫ v.back
  mem := by
    rw [← tensorHomOf_comp]
    exact A.map (tensorHomOf α β).op v.mem

private theorem boxProbe_shape {p : X ⟶ C} {k l m n : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (v : BoxProbe A m n) :
    (f.app (op ⦋m + n + 1⦌) v.simplex).shape = .mixed m n := by
  have h := ConcreteCategory.congr_hom (congr_app w (op ⦋m + n + 1⦌)) v.simplex
  change (coneBoxProject p).app _ (f.app _ v.simplex) =
    (boxMixedTarget σ).app _ (stdSimplex.objEquiv.symm (tensorHomOf v.front v.back)) at h
  rw [boxMixedTarget, boxMixedSimplex_app] at h
  exact congrArg CutFamily.Simplex.shape h

private def boxProbeData {p : X ⟶ C} {k l m n : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (v : BoxProbe A m n) : ConeBox p m n :=
  cast (congrArg (coneBoxFamily p).Data (boxProbe_shape w v))
    (f.app (op ⦋m + n + 1⦌) v.simplex).data

private theorem boxProbe_eq_mixed {p : X ⟶ C} {k l m n : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (v : BoxProbe A m n) : f.app (op ⦋m + n + 1⦌) v.simplex =
      ⟨.mixed m n, mixed_total m n, boxProbeData w v⟩ := by
  let data := f.app (op ⦋m + n + 1⦌) v.simplex
  have h := boxProbe_shape w v
  change data.shape = .mixed m n at h
  unfold boxProbeData
  change data = ⟨.mixed m n, _, cast (congrArg (coneBoxFamily p).Data h) data.data⟩
  generalize data = y at h ⊢
  obtain ⟨s, hSize, x⟩ := y
  cases h
  rfl

private theorem boxProbeData_base {p : X ⟶ C} {k l m n : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (v : BoxProbe A m n) : (boxProbeData w v).base = stdSimplex.map v.front ≫ σ := by
  have h := ConcreteCategory.congr_hom (congr_app w (op ⦋m + n + 1⦌)) v.simplex
  change (coneBoxProject p).app _ (f.app _ v.simplex) =
    (boxMixedTarget σ).app _ (stdSimplex.objEquiv.symm (tensorHomOf v.front v.back)) at h
  rw [boxProbe_eq_mixed w v, boxMixedTarget, boxMixedSimplex_app] at h
  have hd := eq_of_heq (CutFamily.Simplex.mk.inj h).2
  apply SSet.yonedaEquiv.injective
  exact (congrArg Prod.fst hd).trans (SSet.yonedaEquiv_naturality _ _)

private theorem boxProbeData_pre {p : X ⟶ C} {k l m n m' n' : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (v : BoxProbe A m n) (α : ⦋m'⦌ ⟶ ⦋m⦌) (β : ⦋n'⦌ ⟶ ⦋n⦌) :
    boxProbeData w (v.pre α β) = (boxProbeData w v).restrict α β := by
  let j := (tensorHomOf α β).op
  have hj : (A : SSet.{u}).map j v.simplex = (v.pre α β).simplex := by
    apply Subtype.ext
    change (Δ[k + l + 1] : SSet.{u}).map j (stdSimplex.objEquiv.symm (tensorHomOf v.front v.back)) = _
    rw [stdSimplex.map_objEquiv_symm]
    exact congrArg stdSimplex.objEquiv.symm (tensorHomOf_comp α β v.front v.back)
  have h := NatTrans.naturality_apply f j v.simplex
  rw [hj, boxProbe_eq_mixed w v, boxProbe_eq_mixed w (v.pre α β)] at h
  change (⟨.mixed m' n', mixed_total m' n', boxProbeData w (v.pre α β)⟩ :
    (coneBoxFamily p).Simplex (m' + n' + 1)) =
    (⟨.mixed m n, mixed_total m n, boxProbeData w v⟩ : (coneBoxFamily p).Simplex (m + n + 1)).restrict
      (tensorHomOf α β).toOrderHom at h
  have hr := restrict_mixed_tensorHom (D := coneBoxFamily p) (boxProbeData w v) α β
    (mixed_total m n) (mixed_total m' n')
  exact eq_of_heq (CutFamily.Simplex.mk.inj (h.trans hr)).2

private def gridProbe {k l d : ℕ} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    (z : (coneBoxGrid A : SSet.{u}) _⦋d⦌) : BoxProbe A d d :=
  ⟨stdSimplex.objEquiv z.val.1, stdSimplex.objEquiv z.val.2, z.property⟩

private theorem gridProbe_pre {k l d e : ℕ} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    (z : (coneBoxGrid A : SSet.{u}) _⦋d⦌) (θ : ⦋e⦌ ⟶ ⦋d⦌) :
    gridProbe ((coneBoxGrid A : SSet.{u}).map θ.op z) = (gridProbe z).pre θ θ := by
  apply BoxProbe.ext <;> rfl

private abbrev boxIdPair (d : ℕ) : ((Δ[d] : SSet.{u}) ⊗ Δ[d]) _⦋d⦌ :=
  (stdSimplex.objEquiv.symm (𝟙 _), stdSimplex.objEquiv.symm (𝟙 _))

private def boxGridFamily {p : X ⟶ C} {k l : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ) :
    (coneBoxGrid A : SSet.{u}) ⟶ X where
  app d := TypeCat.ofHom fun z ↦ (boxProbeData w (gridProbe z)).family.app d (boxIdPair d.unop.len)
  naturality d e θ := by
    obtain ⟨⟨d⟩⟩ := d
    obtain ⟨⟨e⟩⟩ := e
    apply ConcreteCategory.hom_ext
    intro z
    change (boxProbeData w (gridProbe ((coneBoxGrid A : SSet.{u}).map θ z))).family.app _
          (boxIdPair e) = X.map θ ((boxProbeData w (gridProbe z)).family.app _ (boxIdPair d))
    rw [← show θ.unop.op = θ from rfl, gridProbe_pre, boxProbeData_pre]
    exact NatTrans.naturality_apply (boxProbeData w (gridProbe z)).family θ (boxIdPair d)

private theorem boxGridFamily_over_base {p : X ⟶ C} {k l : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ) :
    boxGridFamily w ≫ p = (coneBoxGrid A).ι ≫ fst _ _ ≫ σ := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  change ((boxProbeData w (gridProbe z)).family ≫ p).app _ (boxIdPair d) = σ.app _ z.val.1
  rw [(boxProbeData w (gridProbe z)).over_base, boxProbeData_base]
  change σ.app _ ((stdSimplex.map (gridProbe z).front).app _ (stdSimplex.objEquiv.symm (𝟙 _))) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]
  exact congrArg (σ.app _) (Equiv.symm_apply_apply _ _)

private theorem boxProbeData_of_grid_extension {p : X ⟶ C} {k l m n : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (v : BoxProbe A m n) (b : ConeBox p k l) (hb : b.base = σ)
    (he : (coneBoxGrid A).ι ≫ b.family = boxGridFamily w) :
    boxProbeData w v = b.restrict v.front v.back := by
  apply ConeBox.ext
  · rw [boxProbeData_base]
    exact congrArg (stdSimplex.map v.front ≫ ·) hb.symm
  · apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    let α := stdSimplex.objEquiv z.1
    let β := stdSimplex.objEquiv z.2
    let q := v.pre α β
    let z' : (coneBoxGrid A : SSet.{u}) _⦋d⦌ :=
      ⟨(stdSimplex.objEquiv.symm q.front, stdSimplex.objEquiv.symm q.back), by
        change stdSimplex.objEquiv.symm (tensorHomOf
          (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm q.front))
          (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm q.back))) ∈ A.obj _
        simp only [Equiv.apply_symm_apply]
        exact q.mem⟩
    have hz : gridProbe z' = q := by
      apply BoxProbe.ext <;> exact Equiv.apply_symm_apply _ _
    have ha := ConcreteCategory.congr_hom (congr_app he (op ⦋d⦌)) z'
    change b.family.app _ z'.val = (boxProbeData w (gridProbe z')).family.app _ (boxIdPair d) at ha
    rw [hz, show q = v.pre α β from rfl, boxProbeData_pre] at ha
    have h1 : (stdSimplex.map α ⊗ₘ stdSimplex.map β).app (op ⦋d⦌) (boxIdPair d) = z := by
      apply Prod.ext <;> change (stdSimplex.map _).app _ (stdSimplex.objEquiv.symm (𝟙 _)) = _
      all_goals rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]; exact Equiv.symm_apply_apply _ _
    have h2 : z'.val = (stdSimplex.map v.front ⊗ₘ stdSimplex.map v.back).app _ z := by
      apply Prod.ext <;> exact stdSimplex.objEquiv_symm_comp _ _
    change (b.family.app (op ⦋d⦌)) z'.val =
      ((boxProbeData w v).family.app (op ⦋d⦌)) ((stdSimplex.map α ⊗ₘ stdSimplex.map β).app _ (boxIdPair d)) at ha
    rw [h1, h2] at ha
    exact ha.symm

private def boxUnion {B D : SSet.{u}} (A : B.Subcomplex) (V : D.Subcomplex) :
    (curriedTensor SSet.{u}).PushoutObjObj A.ι V.ι where
  pt := A.unionProd V
  inl := SSet.Subcomplex.unionProd.ι₁ A V
  inr := SSet.Subcomplex.unionProd.ι₂ A V
  isPushout := SSet.Subcomplex.unionProd.isPushout A V
  ι := (A.unionProd V).ι
  inl_ι := rfl
  inr_ι := rfl

private theorem fill_coneBoxGrid_horn {p : X ⟶ C} (hp : rightFibrations p) {k l : ℕ}
    (i : Fin (k + l + 2)) (hi₀ : 0 < i) (hi₁ : i < Fin.last (k + l + 1))
    (σ : (Δ[k] : SSet.{u}) ⟶ C)
    (a : (coneBoxGrid (SSet.horn (k + l + 1) i) : SSet.{u}) ⟶ X)
    (w : a ≫ p = (coneBoxGrid (SSet.horn (k + l + 1) i)).ι ≫ fst _ _ ≫ σ) :
    ∃ b : (Δ[k] : SSet.{u}) ⊗ Δ[l] ⟶ X,
      (coneBoxGrid (SSet.horn (k + l + 1) i)).ι ≫ b = a ∧ b ≫ p = fst _ _ ≫ σ := by
  rcases block_cases ⦋k⦌ ⦋l⦌ i with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · have hu : 0 < u := by
      change 0 < ((inl' ⦋k⦌ ⦋l⦌).toOrderHom u).val at hi₀
      simpa only [inl'_eval, Fin.val_cast, Fin.val_castAdd, Fin.lt_def, Fin.val_zero] using hi₀
    cases k with
    | zero =>
      rw [Fin.eq_zero u] at hu
      exact (lt_irrefl _ hu).elim
    | succ k =>
      revert w a
      rw [coneBoxGrid_horn_inl]
      intro a w
      let sq := boxUnion (SSet.horn.{u} (k + 1) u) (SSet.boundary l)
      have ha : rightAnodyneExtensions (SSet.horn.{u} (k + 1) u).ι :=
        fun _ _ q hq ↦ hq _ (rightHornInclusions.intro u hu)
      have hs : rightAnodyneExtensions sq.ι := by
        let e : Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
        exact (rightFibrations.llp.arrow_mk_iso_iff e).2
          (rightAnodyneExtensions_cartesianPushoutProduct ha sq.flipTensor)
      let cs : CommSq a sq.ι p (fst _ _ ≫ σ) := ⟨w⟩
      obtain ⟨b⟩ := ((hs p hp).sq_hasLift cs).exists_lift
      exact ⟨b.l, b.fac_left, b.fac_right⟩
  · have hv : v.val < l := by
      have h := Fin.lt_def.mp hi₁
      rw [inr'_eval, Fin.val_cast, Fin.val_natAdd, Fin.val_last] at h
      change k + 1 + v.val < k + l + 1 at h
      omega
    cases l with
    | zero => omega
    | succ l =>
      revert w a
      rw [coneBoxGrid_horn_inr]
      intro a w
      exact exists_sectionBox_lift hp σ _ _ (SSet.anodyneExtensions.horn_ι v)
        (boxUnion (SSet.boundary k) (SSet.horn.{u} (l + 1) v)) a w

/-! ## Inner horn filling in the cone -/

private theorem coneBoxProject_app_eq_of_pure {p : X ⟶ C} {n : ℕ}
    (x y : (coneBoxFamily p).Simplex n)
    (h : (coneBoxProject p).app (op ⦋n⦌) x = (coneBoxProject p).app (op ⦋n⦌) y)
    (hy : y.shape = .leftOnly n ∨ y.shape = .rightOnly n) : x = y := by
  have hs : x.shape = y.shape := congrArg
    (fun z : (joinFamily C (Δ[0] : SSet.{u})).Simplex n ↦ z.shape) h
  obtain ⟨sx, hx, x⟩ := x
  obtain ⟨sy, hy', y⟩ := y
  change sx = sy at hs
  subst sx
  change sy = .leftOnly n ∨ sy = .rightOnly n at hy
  rcases hy with e | e <;> cases e
  all_goals
    have he := eq_of_heq (CutFamily.Simplex.mk.inj h).2
    exact congrArg (CutFamily.Simplex.mk _ _) he

private theorem coneBoxProject_mixed {p : X ⟶ C} {k l : ℕ} (b : ConeBox p k l) :
    boxMixedSimplex (D := coneBoxFamily p) b ≫ coneBoxProject p = boxMixedTarget b.base := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, boxMixedSimplex_yoneda, boxMixedTarget, boxMixedSimplex_yoneda]
  rfl

private theorem boxMixedSimplex_restrict {D : CutFamily.{u}} {k l d : ℕ}
    (b : D.Data (.mixed k l)) (z : (Δ[k+l+1] : SSet.{u}) _⦋d⦌) :
    (boxMixedSimplex b).app (op ⦋d⦌) z =
    (⟨.mixed k l, mixed_total k l, b⟩ : D.Simplex (k+l+1)).restrict
      (stdSimplex.objEquiv z).toOrderHom := by
  have h := SSet.yonedaEquiv_naturality (stdSimplex.objEquiv z) (boxMixedSimplex b)
  rw [boxMixedSimplex_yoneda, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
    Equiv.symm_apply_apply] at h
  exact h.symm

set_option maxHeartbeats 800000 in
private theorem extends_boxMixedSimplex_of_grid_extension {p : X ⟶ C} {k l : ℕ}
    {σ : (Δ[k] : SSet.{u}) ⟶ C} {A : (Δ[k+l+1] : SSet.{u}).Subcomplex}
    {f : (A : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ boxMixedTarget σ)
    (b : ConeBox p k l) (hb : b.base = σ)
    (he : (coneBoxGrid A).ι ≫ b.family = boxGridFamily w) :
    A.ι ≫ boxMixedSimplex (D := coneBoxFamily p) b = f := by
  have hProj : boxMixedSimplex (D := coneBoxFamily p) b ≫ coneBoxProject p = boxMixedTarget σ :=
    (coneBoxProject_mixed b).trans (congrArg boxMixedTarget hb)
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  change (boxMixedSimplex (D := coneBoxFamily p) b).app (op ⦋d⦌) z.val = f.app (op ⦋d⦌) z
  have hProjApp : (coneBoxProject p).app (op ⦋d⦌)
      ((boxMixedSimplex (D := coneBoxFamily p) b).app (op ⦋d⦌) z.val) =
      (coneBoxProject p).app (op ⦋d⦌) (f.app (op ⦋d⦌) z) :=
    (ConcreteCategory.congr_hom (congr_app hProj (op ⦋d⦌)) z.val).trans
      (ConcreteCategory.congr_hom (congr_app w (op ⦋d⦌)) z).symm
  let ζ := (stdSimplex.objEquiv z.val).toOrderHom
  let cut := PulledCut.canonical ((castOrdinal (mixed_total k l).symm).comp ζ) d.zero_lt_succ
  have hx : (boxMixedSimplex (D := coneBoxFamily p) b).app (op ⦋d⦌) z.val =
      ⟨cut.shape, cut.total, (coneBoxFamily p).act cut.operator b⟩ :=
    (boxMixedSimplex_restrict b z.val).trans
      (CutFamily.Simplex.restrict_eq (D := coneBoxFamily p) _ ζ cut)
  clear_value cut
  obtain ⟨s, hs, op, hReal⟩ := cut
  cases s with
  | leftOnly m =>
    obtain rfl : m = d := Nat.succ.inj hs
    refine (coneBoxProject_app_eq_of_pure _ _ hProjApp.symm ?_).symm
    exact Or.inl (congrArg CutFamily.Simplex.shape hx)
  | rightOnly n =>
    have hnd : n = d := Nat.succ.inj ((Nat.zero_add _).symm.trans hs)
    subst n
    refine (coneBoxProject_app_eq_of_pure _ _ hProjApp.symm ?_).symm
    exact Or.inr (congrArg CutFamily.Simplex.shape hx)
  | mixed m n =>
    have hnd : d = m + n + 1 := Nat.succ.inj (hs.symm.trans (mixed_total m n))
    subst d
    let α : ⦋m⦌ ⟶ ⦋k⦌ := mkHom op.front
    let β : ⦋n⦌ ⟶ ⦋l⦌ := mkHom op.back
    have hop : (⟨α.toOrderHom, β.toOrderHom⟩ : BlockOperator (.mixed m n) (.mixed k l)) = op := by
      cases op
      rfl
    have hv : tensorHomOf α β = stdSimplex.objEquiv z.val := by
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      let v := Fin.cast (mixed_total m n).symm j
      have hr := DFunLike.congr_fun hReal v
      have ht := boxBlockTensor_val α β (mixed_total m n) v
      rw [hop] at ht
      apply Fin.ext
      change _ = (ζ j).val
      have hj : Fin.cast (mixed_total m n) v = j := Fin.ext rfl
      rw [hj] at ht
      exact ht.symm.trans (congrArg Fin.val hr)
    let v : BoxProbe A m n := ⟨α, β, by rw [hv, Equiv.symm_apply_apply]; exact z.property⟩
    have hvz : v.simplex = z := by
      apply Subtype.ext
      exact (congrArg stdSimplex.objEquiv.symm hv).trans (Equiv.symm_apply_apply _ _)
    have hExt := boxProbe_eq_mixed w v
    rw [hvz, boxProbeData_of_grid_extension w v b hb he] at hExt
    exact hx.trans hExt.symm

private theorem extends_boxPure_of_same_projection {p : X ⟶ C} {N : ℕ}
    {A : (Δ[N] : SSet.{u}).Subcomplex} {f : (A : SSet.{u}) ⟶ coneBoxSSet p}
    {g : (Δ[N] : SSet.{u}) ⟶ coneBoxSSet p} (w : f ≫ coneBoxProject p = A.ι ≫ g ≫ coneBoxProject p)
    (hg : ∀ {d : ℕ} (z : (Δ[N] : SSet.{u}) _⦋d⦌),
      (g.app (op ⦋d⦌) z).shape = .leftOnly d ∨ (g.app (op ⦋d⦌) z).shape = .rightOnly d) :
    A.ι ≫ g = f := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  exact (coneBoxProject_app_eq_of_pure (f.app (op ⦋d⦌) z) (g.app (op ⦋d⦌) z.val)
    (ConcreteCategory.congr_hom (congr_app w (op ⦋d⦌)) z) (hg z.val)).symm

set_option maxHeartbeats 800000 in
private theorem exists_lift_coneBox_horn {p : X ⟶ C} (hp : rightFibrations p) {N : ℕ}
    (i : Fin (N + 1)) (hi₀ : 0 < i) (hi₁ : i < Fin.last N)
    (f : (SSet.horn.{u} N i : SSet.{u}) ⟶ coneBoxSSet p)
    (g : (Δ[N] : SSet.{u}) ⟶ DiagramDecomposition.concreteJoin C (Δ[0] : SSet.{u}))
    (w : f ≫ coneBoxProject p = (SSet.horn N i).ι ≫ g) :
    ∃ g' : (Δ[N] : SSet.{u}) ⟶ coneBoxSSet p, (SSet.horn N i).ι ≫ g' = f := by
  generalize h : SSet.yonedaEquiv g = y
  obtain ⟨s, hSize, x⟩ := y
  cases s with
  | leftOnly m =>
    obtain rfl : m = N := Nat.succ.inj hSize
    let g' : (Δ[m] : SSet.{u}) ⟶ coneBoxSSet p := SSet.yonedaEquiv.symm x ≫ coneBoxBase p
    have hpure : g' ≫ coneBoxProject p = g := by
      apply SSet.yonedaEquiv.injective
      rw [h, SSet.yonedaEquiv_comp]
      change (coneBoxProject p).app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ coneBoxBase p)) = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    refine ⟨g', extends_boxPure_of_same_projection (by rw [hpure]; exact w) ?_⟩
    intro d z
    exact Or.inl rfl
  | rightOnly m =>
    obtain rfl : m = N := Nat.succ.inj ((Nat.zero_add _).symm.trans hSize)
    let g' : (Δ[m] : SSet.{u}) ⟶ coneBoxSSet p := SSet.yonedaEquiv.symm x ≫ coneBoxTip p
    have hpure : g' ≫ coneBoxProject p = g := by
      apply SSet.yonedaEquiv.injective
      rw [h, SSet.yonedaEquiv_comp]
      change (coneBoxProject p).app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ coneBoxTip p)) = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    refine ⟨g', extends_boxPure_of_same_projection (by rw [hpure]; exact w) ?_⟩
    intro d z
    exact Or.inr rfl
  | mixed k l =>
    have : N = k + l + 1 := Nat.succ.inj (hSize.symm.trans (mixed_total k l))
    subst N
    let σ := SSet.yonedaEquiv.symm x.1
    have hm : g = boxMixedTarget σ := by
      apply SSet.yonedaEquiv.injective
      rw [h, boxMixedTarget, boxMixedSimplex_yoneda, Equiv.apply_symm_apply]
      exact congrArg (CutFamily.Simplex.mk (Shape.mixed k l) _) (Prod.ext rfl (boxPointEq _ _))
    rw [hm] at w
    obtain ⟨b, hb, hbase⟩ := fill_coneBoxGrid_horn hp i hi₀ hi₁ σ (boxGridFamily w) (boxGridFamily_over_base w)
    exact ⟨boxMixedSimplex (D := coneBoxFamily p) ⟨σ, b, hbase⟩,
      extends_boxMixedSimplex_of_grid_extension w ⟨σ, b, hbase⟩ rfl hb⟩

private theorem quasicategory_coneBox [C.Quasicategory] {p : X ⟶ C} (hp : rightFibrations p) :
    (coneBoxSSet p).Quasicategory where
  hornFilling' n i f hi₀ hi₁ := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (simplicialJoin C (Δ[0] : SSet.{u})).Quasicategory := quasicategory_simplicialJoin _ _
    let e := asIso (concreteJoinComparison C (Δ[0] : SSet.{u}))
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hi₀ hi₁ (f ≫ coneBoxProject p ≫ e.inv)
    have w : f ≫ coneBoxProject p = (SSet.horn (n + 2) i).ι ≫ (g ≫ e.hom) := by
      rw [← Category.assoc, ← hg]
      simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
    obtain ⟨g', h⟩ := exists_lift_coneBox_horn hp i hi₀ hi₁ f (g ≫ e.hom) w
    exact ⟨g', h.symm⟩

/-! ## Strict fibers as marked right mapping spaces -/

/-- The marked mixed simplex is determined by its faces in the two factors,
using the uniqueness calculation for the concrete join. -/
private theorem concreteJoinComparison_mixed {L Y : SSet.{u}} {m n : ℕ}
    (a : (Δ[m] : SSet.{u}) ⟶ L) (b : (Δ[n] : SSet.{u}) ⟶ Y) :
    (simplicialJoinStdIso m n).inv ≫ simplicialJoinBifunctor.map (a ×ₘ b) ≫
      concreteJoinComparison L Y =
    boxMixedSimplex (D := joinFamily L Y) (SSet.yonedaEquiv a, SSet.yonedaEquiv b) := by
  apply (DiagramDecomposition.uniqueMixedSimplices_concreteJoin a b).unique
  · constructor
    · rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        DiagramDecomposition.simplicialJoinInl_concreteJoinComparison]
    · rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        DiagramDecomposition.simplicialJoinInr_concreteJoinComparison]
  · constructor
    · apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, boxMixedSimplex_yoneda, SSet.yonedaEquiv_comp]
      change (⟨.mixed m n, mixed_total m n, (SSet.yonedaEquiv a, SSet.yonedaEquiv b)⟩ :
        (joinFamily L Y).Simplex (m+n+1)).restrict (inl' ⦋m⦌ ⦋n⦌).toOrderHom = _
      rw [CutFamily.Simplex.restrict_inl_mixed]
      change (⟨.leftOnly m, rfl, L.map (𝟙 (op ⦋m⦌)) (SSet.yonedaEquiv a)⟩ :
        (joinFamily L Y).Simplex m) = _
      rw [Functor.map_id_apply]
      rfl
    · apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, boxMixedSimplex_yoneda, SSet.yonedaEquiv_comp]
      change (⟨.mixed m n, mixed_total m n, (SSet.yonedaEquiv a, SSet.yonedaEquiv b)⟩ :
        (joinFamily L Y).Simplex (m+n+1)).restrict (inr' ⦋m⦌ ⦋n⦌).toOrderHom = _
      rw [CutFamily.Simplex.restrict_inr_mixed]
      change (⟨.rightOnly n, Nat.zero_add _, Y.map (𝟙 (op ⦋n⦌)) (SSet.yonedaEquiv b)⟩ :
        (joinFamily L Y).Simplex n) = _
      rw [Functor.map_id_apply]
      rfl

private theorem coneBoxJoin_mixed (p : X ⟶ C) {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ X) :
    (simplicialJoinStdIso m 0).inv ≫
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneBoxJoin p =
      boxMixedSimplex (D := coneBoxFamily p) (k := m) (l := 0)
        ⟨a ≫ p, fst _ _ ≫ a, Category.assoc _ _ _⟩ := by
  unfold coneBoxJoin
  rw [show (simplicialJoinStdIso m 0).inv ≫ (simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      concreteJoinComparison X Δ[0] ≫ (coneBoxConstantHom p).toSSetHom =
      ((simplicialJoinStdIso m 0).inv ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        concreteJoinComparison X Δ[0]) ≫ (coneBoxConstantHom p).toSSetHom from by simp only [Category.assoc],
    concreteJoinComparison_mixed]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  refine (congrArg ((coneBoxConstantHom p).toSSetHom.app (op ⦋m + 0 + 1⦌))
    (boxMixedSimplex_yoneda (D := joinFamily X (Δ[0] : SSet.{u}))
      (k := m) (l := 0) (SSet.yonedaEquiv a, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))).trans ?_
  refine Eq.trans ?_ (boxMixedSimplex_yoneda (D := coneBoxFamily p) (k := m) (l := 0)
    ⟨a ≫ p, fst _ _ ≫ a, Category.assoc _ _ _⟩).symm
  change (⟨.mixed m 0, mixed_total m 0,
    coneBoxConstantData p (.mixed m 0) (SSet.yonedaEquiv a, SSet.yonedaEquiv (𝟙 _))⟩ :
      (coneBoxFamily p).Simplex (m+0+1)) = _
  simp only [coneBoxConstantData, Equiv.symm_apply_apply]

private abbrev coneBoxBaseVertex (p : X ⟶ C) (s : C _⦋0⦌) : (coneBoxSSet p) _⦋0⦌ :=
  (coneBoxBase p).app (op ⦋0⦌) s

private abbrev coneBoxTipVertex (p : X ⟶ C) : (coneBoxSSet p) _⦋0⦌ :=
  SSet.yonedaEquiv (coneBoxTip p)

private abbrev coneBoxMarkedJoin (p : X ⟶ C) {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ C) :=
  { g : simplicialJoin (Δ[m] : SSet.{u}) Δ[0] ⟶ coneBoxSSet p //
      simplicialJoinInl Δ[m] Δ[0] ≫ g = a ≫ coneBoxBase p ∧
      simplicialJoinInr Δ[m] Δ[0] ≫ g = coneBoxTip p }

private def coneBoxMarkedStd (p : X ⟶ C) {m : ℕ} (a : (Δ[m] : SSet.{u}) ⟶ C)
    (g : coneBoxMarkedJoin p a) : (coneBoxFamily p).Simplex (m + 0 + 1) :=
  SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫ g.val)

private theorem coneBoxMarkedStd_inl {p : X ⟶ C} {m : ℕ} {a : (Δ[m] : SSet.{u}) ⟶ C}
    (g : coneBoxMarkedJoin p a) :
    (coneBoxMarkedStd p a g).restrict (inl' ⦋m⦌ ⦋0⦌).toOrderHom =
      ⟨.leftOnly m, rfl, SSet.yonedaEquiv a⟩ := by
  unfold coneBoxMarkedStd
  change (coneBoxSSet p).map (inl' ⦋m⦌ ⦋0⦌).op (SSet.yonedaEquiv _) = _
  rw [SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc, g.property.1, SSet.yonedaEquiv_comp]
  rfl

private theorem coneBoxMarkedStd_inr {p : X ⟶ C} {m : ℕ} {a : (Δ[m] : SSet.{u}) ⟶ C}
    (g : coneBoxMarkedJoin p a) :
    (coneBoxMarkedStd p a g).restrict (inr' ⦋m⦌ ⦋0⦌).toOrderHom =
      ⟨.rightOnly 0, rfl, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))⟩ := by
  unfold coneBoxMarkedStd
  change (coneBoxSSet p).map (inr' ⦋m⦌ ⦋0⦌).op (SSet.yonedaEquiv _) = _
  rw [SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc, g.property.2]
  rfl

set_option maxHeartbeats 800000 in
private theorem coneBoxMarkedStd_shape {p : X ⟶ C} {m : ℕ} {a : (Δ[m] : SSet.{u}) ⟶ C}
    (g : coneBoxMarkedJoin p a) : (coneBoxMarkedStd p a g).shape = .mixed m 0 := by
  apply CutFamily.Simplex.shape_eq_mixed (p := m) (q := 0) (coneBoxMarkedStd p a g)
  · exact congrArg CutFamily.Simplex.shape (coneBoxMarkedStd_inl g)
  · exact congrArg CutFamily.Simplex.shape (coneBoxMarkedStd_inr g)

private def coneBoxMarkedData {p : X ⟶ C} {m : ℕ} {a : (Δ[m] : SSet.{u}) ⟶ C}
    (g : coneBoxMarkedJoin p a) : ConeBox p m 0 :=
  cast (congrArg (coneBoxFamily p).Data (coneBoxMarkedStd_shape g)) (coneBoxMarkedStd p a g).data

private theorem coneBoxMarkedStd_eq {p : X ⟶ C} {m : ℕ} {a : (Δ[m] : SSet.{u}) ⟶ C}
    (g : coneBoxMarkedJoin p a) :
    coneBoxMarkedStd p a g = ⟨.mixed m 0, mixed_total m 0, coneBoxMarkedData g⟩ := by
  let z := coneBoxMarkedStd p a g
  have h : z.shape = .mixed m 0 := coneBoxMarkedStd_shape g
  change z = ⟨.mixed m 0, mixed_total m 0, cast (congrArg (coneBoxFamily p).Data h) z.data⟩
  generalize z = y at h ⊢
  obtain ⟨v, hv, d⟩ := y
  cases h
  rfl

private theorem coneBoxMarkedData_base {p : X ⟶ C} {m : ℕ} {a : (Δ[m] : SSet.{u}) ⟶ C}
    (g : coneBoxMarkedJoin p a) : (coneBoxMarkedData g).base = a := by
  have h := coneBoxMarkedStd_inl g
  rw [coneBoxMarkedStd_eq g, CutFamily.Simplex.restrict_inl_mixed] at h
  have he := eq_of_heq (CutFamily.Simplex.mk.inj h).2
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (stdSimplex.map (𝟙 _) ≫ (coneBoxMarkedData g).base) = _ at he
  have hi : stdSimplex.{u}.map (𝟙 ⦋m⦌) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  rwa [hi, Category.id_comp] at he

private abbrev originalBoxFiber (p : X ⟶ C) (s : C _⦋0⦌) :=
  pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)

private def boxRightMappingLift (p : X ⟶ C) (s : C _⦋0⦌) :
    originalBoxFiber p s ⟶ rightMappingSpace (coneBoxBaseVertex p s) (coneBoxTipVertex p) := by
  let F := originalBoxFiber p s
  let f := pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  refine (rightMappingSpaceHomEquiv F (coneBoxBaseVertex p s) (coneBoxTipVertex p)).symm
    ⟨simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneBoxJoin p, ?_, ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneBoxJoin_inl,
      ← Category.assoc f, pullback.condition, SSet.comp_const, SSet.const_comp]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, coneBoxJoin_inr]
    exact ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)).symm

private theorem boxRightMappingLift_probe {p : X ⟶ C} {s : C _⦋0⦌} {T : SSet.{u}}
    (a : T ⟶ originalBoxFiber p s) :
    (rightMappingSpaceHomEquiv T (coneBoxBaseVertex p s) (coneBoxTipVertex p)
      (a ≫ boxRightMappingLift p s)).val =
      simplicialJoinBifunctor.map ((a ≫ pullback.fst _ _) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneBoxJoin p := by
  rw [rightMappingSpaceHomEquiv_naturality, boxRightMappingLift, Equiv.apply_symm_apply,
    ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private def coneBoxConstMarkedJoinEquiv (p : X ⟶ C) (s : C _⦋0⦌) (m : ℕ) :
    { g : simplicialJoin (Δ[m] : SSet.{u}) Δ[0] ⟶ coneBoxSSet p //
        simplicialJoinInl Δ[m] Δ[0] ≫ g = SSet.const (coneBoxBaseVertex p s) ∧
        simplicialJoinInr Δ[m] Δ[0] ≫ g = SSet.const (coneBoxTipVertex p) } ≃
      coneBoxMarkedJoin p (SSet.const s : (Δ[m] : SSet.{u}) ⟶ C) := by
  have hb : SSet.const (coneBoxBaseVertex p s) = (SSet.const s : (Δ[m] : SSet.{u}) ⟶ C) ≫
      coneBoxBase p := (SSet.const_comp s (coneBoxBase p)).symm
  have ht : SSet.const (coneBoxTipVertex p) = coneBoxTip p := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact Equiv.subtypeEquivRight (fun g ↦ by rw [hb, ht])

private abbrev boxPostcomp {p : X ⟶ C} {s : C _⦋0⦌} {m : ℕ}
    (a : (Δ[m] : SSet.{u}) ⟶ originalBoxFiber p s) :
    coneBoxMarkedJoin p (SSet.const s : (Δ[m] : SSet.{u}) ⟶ C) :=
  coneBoxConstMarkedJoinEquiv p s m (rightMappingSpaceHomEquiv _ _ _ (a ≫ boxRightMappingLift p s))

private abbrev boxOfFiberProbe {p : X ⟶ C} {s : C _⦋0⦌} {m : ℕ}
    (a : (Δ[m] : SSet.{u}) ⟶ originalBoxFiber p s) : ConeBox p m 0 :=
  ⟨(a ≫ pullback.fst p (SSet.const s)) ≫ p, fst _ _ ≫ a ≫ pullback.fst p (SSet.const s),
    by simp only [Category.assoc]⟩

private theorem coneBoxMarkedStd_postcomp {p : X ⟶ C} {s : C _⦋0⦌} {m : ℕ}
    (a : (Δ[m] : SSet.{u}) ⟶ originalBoxFiber p s) :
    coneBoxMarkedStd p (SSet.const s) (boxPostcomp a) = ⟨.mixed m 0, mixed_total m 0, boxOfFiberProbe a⟩ := by
  change SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫
    (rightMappingSpaceHomEquiv _ _ _ (a ≫ boxRightMappingLift p s)).val) = _
  rw [boxRightMappingLift_probe, coneBoxJoin_mixed]
  exact boxMixedSimplex_yoneda (D := coneBoxFamily p) (boxOfFiberProbe a)

private theorem boxPostcomp_bijective (p : X ⟶ C) (s : C _⦋0⦌) (m : ℕ) :
    Function.Bijective (boxPostcomp (p := p) (s := s) (m := m)) := by
  let point : (Δ[m] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  let ι := lift (𝟙 (Δ[m] : SSet.{u})) point
  have hi : ι ≫ fst _ _ = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
  have hr : fst (Δ[m] : SSet.{u}) Δ[0] ≫ ι = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  constructor
  · intro a b h
    have hs := congrArg (coneBoxMarkedStd p (SSet.const s)) h
    rw [coneBoxMarkedStd_postcomp, coneBoxMarkedStd_postcomp] at hs
    have hFam := congrArg ConeBox.family (eq_of_heq (CutFamily.Simplex.mk.inj hs).2)
    apply pullback.hom_ext
    · have h' := congrArg (ι ≫ ·) hFam
      simpa only [boxOfFiberProbe, ← Category.assoc ι, hi, Category.id_comp] using h'
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro g
    let B := coneBoxMarkedData g
    let a := ι ≫ B.family
    have hbase : a ≫ p = point ≫ SSet.const s := by
      change (ι ≫ B.family) ≫ p = _
      rw [Category.assoc, B.over_base, ← Category.assoc, hi, Category.id_comp,
        coneBoxMarkedData_base, SSet.comp_const]
    let l := pullback.lift a point hbase
    refine ⟨l, ?_⟩
    apply Subtype.ext
    apply (cancel_epi (simplicialJoinStdIso m 0).inv).1
    apply SSet.yonedaEquiv.injective
    change coneBoxMarkedStd p (SSet.const s) (boxPostcomp l) = coneBoxMarkedStd p (SSet.const s) g
    rw [coneBoxMarkedStd_postcomp, coneBoxMarkedStd_eq]
    congr 1
    apply ConeBox.ext
    · change (l ≫ pullback.fst p (SSet.const s)) ≫ p = B.base
      rw [pullback.lift_fst, hbase, coneBoxMarkedData_base, SSet.comp_const]
    · change fst (Δ[m] : SSet.{u}) Δ[0] ≫ l ≫ pullback.fst p (SSet.const s) = B.family
      rw [pullback.lift_fst]
      change fst (Δ[m] : SSet.{u}) Δ[0] ≫ (ι ≫ B.family) = _
      rw [← Category.assoc, hr, Category.id_comp]

private theorem isIso_boxRightMappingLift (p : X ⟶ C) (s : C _⦋0⦌) :
    IsIso (boxRightMappingLift p s) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨⟨m⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let source := SSet.yonedaEquiv (X := originalBoxFiber p s) (n := ⦋m⦌)
  let prep := (SSet.yonedaEquiv (X := rightMappingSpace
    (coneBoxBaseVertex p s) (coneBoxTipVertex p)) (n := ⦋m⦌)).symm.trans
    (rightMappingSpaceHomEquiv (Δ[m] : SSet.{u}) _ _)
  let target := prep.trans (coneBoxConstMarkedJoinEquiv p s m)
  have h := target.symm.bijective.comp ((boxPostcomp_bijective p s m).comp source.symm.bijective)
  convert h using 1
  funext z
  change (boxRightMappingLift p s).app (op ⦋m⦌) z = target.symm (boxPostcomp (SSet.yonedaEquiv.symm z))
  apply target.injective
  rw [Equiv.apply_symm_apply]
  change coneBoxConstMarkedJoinEquiv p s m
    (rightMappingSpaceHomEquiv _ _ _ (SSet.yonedaEquiv.symm ((boxRightMappingLift p s).app (op ⦋m⦌) z))) =
      coneBoxConstMarkedJoinEquiv p s m (rightMappingSpaceHomEquiv _ _ _
        (SSet.yonedaEquiv.symm z ≫ boxRightMappingLift p s))
  rw [SSet.yonedaEquiv_symm_comp]

private theorem relativeRightConeToBox_label (p : X ⟶ C) (s : C _⦋0⦌) :
    (relativeRightConeToBox p).app (op ⦋0⦌) (simplicialRelativeRightConeLabel p s) =
      coneBoxBaseVertex p s := by
  exact ConcreteCategory.congr_hom (congr_app (pushout.inr_desc (coneBoxJoin p) (coneBoxBase p)
    (coneBoxJoin_inl p)) (op ⦋0⦌)) s

private theorem relativeRightConeToBox_apex (p : X ⟶ C) :
    (relativeRightConeToBox p).app (op ⦋0⦌) (simplicialRelativeRightConeApex p) =
      coneBoxTipVertex p := by
  rw [simplicialRelativeRightConeApex, ← SSet.yonedaEquiv_comp, Category.assoc,
    relativeRightConeToBox, pushout.inl_desc, coneBoxJoin_inr]

private theorem rightMappingSpaceHomEquiv_transport {M T : SSet.{u}}
    {a b a' b' : M _⦋0⦌} (ha : a = a') (hb : b = b') (f : T ⟶ rightMappingSpace a b) :
    (rightMappingSpaceHomEquiv T a' b' (f ≫ eqToHom (congrArg₂ rightMappingSpace ha hb))).val =
      (rightMappingSpaceHomEquiv T a b f).val := by
  subst a'
  subst b'
  simp

private theorem isIso_relativeRightConeFiberLift_toBox (p : X ⟶ C) (s : C _⦋0⦌) :
    IsIso (simplicialRelativeRightConeFiberLift p s ≫ rightMappingSpaceMap
      (relativeRightConeToBox p) (simplicialRelativeRightConeLabel p s) (simplicialRelativeRightConeApex p)) := by
  let f := simplicialRelativeRightConeFiberLift p s ≫ rightMappingSpaceMap
    (relativeRightConeToBox p) (simplicialRelativeRightConeLabel p s) (simplicialRelativeRightConeApex p)
  let hxy := congrArg₂ rightMappingSpace (relativeRightConeToBox_label p s) (relativeRightConeToBox_apex p)
  have h : f ≫ eqToHom hxy = boxRightMappingLift p s := by
    apply (rightMappingSpaceHomEquiv _ (coneBoxBaseVertex p s) (coneBoxTipVertex p)).injective
    apply Subtype.ext
    change (rightMappingSpaceHomEquiv _ _ _ (f ≫ eqToHom hxy)).val = _
    dsimp only [hxy, f]
    rw [rightMappingSpaceHomEquiv_transport (relativeRightConeToBox_label p s)
      (relativeRightConeToBox_apex p), rightMappingSpaceMap_homEquiv,
      simplicialRelativeRightConeFiberLift_join, boxRightMappingLift, Equiv.apply_symm_apply,
      Category.assoc, relativeRightConeToBox, pushout.inl_desc]
  have : IsIso (f ≫ eqToHom hxy) := h.symm ▸ isIso_boxRightMappingLift p s
  exact IsIso.of_isIso_comp_right f (eqToHom hxy)

/-- The rectangular relative right cone of the original simplicial map. -/
def rectangularRightCone (p : X ⟶ C) : SSet.{u} :=
  coneBoxSSet p

/-- The original attached cone maps to the rectangular cone by taking families
that are constant in the cone-point block. -/
def relativeRightConeToRectangular (p : X ⟶ C) :
    simplicialRelativeRightCone p ⟶ rectangularRightCone p :=
  relativeRightConeToBox p

/-- Constant families embed the original attached cone as a simplicial subset
of the rectangular cone, even when the original map identifying its base is not monic. -/
theorem mono_relativeRightConeToRectangular (p : X ⟶ C) :
    Mono (relativeRightConeToRectangular p) :=
  mono_relativeRightConeToBox p

/-- A lift of a simplex is determined by its value at the last vertex. This is
the uniqueness condition in the last-vertex lifting property of a discrete right fibration. -/
@[expose] def LastVertexLiftsAreUnique (p : X ⟶ C) : Prop :=
  ∀ (n : ℕ) (a b : (Δ[n] : SSet.{u}) ⟶ X), a ≫ p = b ≫ p →
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫ a =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ b → a = b

private theorem rectangleFamily_eq_constant_of_lastVertexLiftsAreUnique (p : X ⟶ C)
    (hp : LastVertexLiftsAreUnique p) {k l : ℕ} (z : ConeBox p k l) :
    fst _ _ ≫ lift (𝟙 (Δ[k] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ z.family =
      z.family := by
  let j : (Δ[k] : SSet.{u}) ⟶ Δ[k] ⊗ Δ[l] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  change fst _ _ ≫ j ≫ z.family = z.family
  have hj : j ≫ fst _ _ = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro w
  let g : (Δ[n] : SSet.{u}) ⟶ Δ[k] ⊗ Δ[l] := SSet.yonedaEquiv.symm w
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let x := v ≫ g ≫ fst _ _
  let y := SSet.yonedaEquiv (v ≫ g ≫ snd _ _)
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[l] := SSet.yonedaEquiv.symm
    (stdSimplex.edge l 0 (stdSimplex.obj₀Equiv y) (Fin.zero_le _))
  let h : (Δ[1] : SSet.{u}) ⟶ Δ[k] ⊗ Δ[l] := lift (SSet.const (SSet.yonedaEquiv x)) e
  have point_eq_const {W : SSet.{u}} (d : (Δ[0] : SSet.{u}) ⟶ W) :
      (SSet.const (SSet.yonedaEquiv d) : (Δ[0] : SSet.{u}) ⟶ W) = d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have he₀ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have he₁ : stdSimplex.δ (0 : Fin 2) ≫ e = v ≫ g ≫ snd _ _ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  have hh₀ : stdSimplex.δ (1 : Fin 2) ≫ h = v ≫ g ≫ fst _ _ ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [h, Category.assoc, CartesianMonoidalCategory.lift_fst, hj, Category.comp_id,
        SSet.comp_const] using point_eq_const x
    · simp only [h, j, Category.assoc, CartesianMonoidalCategory.lift_snd, he₀, SSet.comp_const]
  have hh₁ : stdSimplex.δ (0 : Fin 2) ≫ h = v ≫ g := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [h, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const] using point_eq_const x
    · simp only [h, Category.assoc, CartesianMonoidalCategory.lift_snd, he₁]
  let a : (Δ[1] : SSet.{u}) ⟶ X := h ≫ z.family
  let b : (Δ[1] : SSet.{u}) ⟶ X := SSet.const (SSet.yonedaEquiv (v ≫ g ≫ z.family))
  have hb : stdSimplex.δ (0 : Fin 2) ≫ b = v ≫ g ≫ z.family := by
    dsimp only [b]
    rw [SSet.comp_const]
    exact point_eq_const _
  have hab : a = b := by
    apply hp 1 a b
    · dsimp only [a, b]
      rw [Category.assoc, z.over_base, ← Category.assoc h, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp, SSet.const_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      simp only [Category.assoc, z.over_base, x]
    · dsimp only [a]
      rw [show Fin.last 1 = (1 : Fin 2) from rfl]
      rw [← stdSimplex.δ_zero_eq_const, hb, ← Category.assoc, hh₁, Category.assoc]
  have hw : v ≫ g ≫ fst _ _ ≫ j ≫ z.family = v ≫ g ≫ z.family := by
    calc
      _ = stdSimplex.δ (1 : Fin 2) ≫ a := by
        dsimp only [a]
        rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)) h, hh₀]
        simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ b := by rw [hab]; simp only [b, SSet.comp_const]
      _ = _ := hb
  have hgw : g ≫ fst _ _ ≫ j ≫ z.family = g ≫ z.family := by
    apply hp n
    · simp only [Category.assoc, z.over_base, ← Category.assoc j, hj, Category.id_comp]
    · simpa only [Category.assoc] using hw
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.assoc, g] using
    congrArg SSet.yonedaEquiv hgw

/-- The attached and rectangular cones agree if lifts of a simplex are determined by
their last vertex. Every rectangular family is then constant in its cone-point direction. -/
theorem isIso_relativeRightConeToRectangular_of_lastVertexLiftsAreUnique (p : X ⟶ C)
    (hp : LastVertexLiftsAreUnique p) :
    IsIso (relativeRightConeToRectangular p) := by
  let : Mono (relativeRightConeToRectangular p) := mono_relativeRightConeToRectangular p
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  refine ⟨(CategoryTheory.mono_iff_injective _).1 inferInstance, ?_⟩
  rintro ⟨v, hv, z⟩
  let L := simplicialJoinInl X (Δ[0] : SSet.{u})
  let e := (concreteJoinComparison X (Δ[0] : SSet.{u})).app d
  have he : Function.Surjective e :=
    (CategoryTheory.isIso_iff_bijective e).1 inferInstance |>.2
  have base_eq : pushout.inr L p ≫ relativeRightConeToBox p = coneBoxBase p :=
    pushout.inr_desc _ _ _
  have join_eq : pushout.inl L p ≫ relativeRightConeToBox p = coneBoxJoin p :=
    pushout.inl_desc _ _ _
  change ∃ w, (relativeRightConeToBox p).app d w = ⟨v, hv, z⟩
  cases v with
  | leftOnly n =>
    obtain rfl : n = d.unop.len := Nat.succ.inj hv
    exact ⟨(pushout.inr L p).app d z, ConcreteCategory.congr_hom (congr_app base_eq d) z⟩
  | rightOnly n =>
    obtain ⟨w, hw⟩ := he ⟨.rightOnly n, hv, z⟩
    refine ⟨(pushout.inl L p).app d w, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join_eq, coneBoxJoin_degree, hw]
    rfl
  | mixed k l =>
    let j : (Δ[k] : SSet.{u}) ⟶ Δ[k] ⊗ Δ[l] :=
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    let a := j ≫ z.family
    have hj : j ≫ fst _ _ = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
    have ha : a ≫ p = z.base := by
      change (j ≫ z.family) ≫ p = _
      rw [Category.assoc, z.over_base, ← Category.assoc, hj, Category.id_comp]
    have hf : fst _ _ ≫ a = z.family := by
      exact rectangleFamily_eq_constant_of_lastVertexLiftsAreUnique p hp z
    obtain ⟨w, hw⟩ := he ⟨.mixed k l, hv, SSet.yonedaEquiv a, SSet.stdSimplex.const 0 0 (op ⦋l⦌)⟩
    refine ⟨(pushout.inl L p).app d w, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join_eq, coneBoxJoin_degree, hw]
    apply congrArg (CutFamily.Simplex.mk _ _)
    apply ConeBox.ext
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv a) ≫ p = z.base
      rw [Equiv.symm_apply_apply, ha]
    · change fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv a) = z.family
      rw [Equiv.symm_apply_apply, hf]

/-- The monomorphic case of the attached-to-rectangular cone isomorphism. -/
theorem isIso_relativeRightConeToRectangular_of_mono (p : X ⟶ C) [Mono p] :
    IsIso (relativeRightConeToRectangular p) :=
  isIso_relativeRightConeToRectangular_of_lastVertexLiftsAreUnique p
    (fun _ _ _ h _ ↦ (cancel_mono p).1 h)

/-- The map on the coherent Hom from the original label to the original apex,
induced by the constant-family map to the rectangular cone. -/
def relativeRightConeToRectangularHomMap (p : X ⟶ C) (s : C _⦋0⦌) :=
  realizedHomMap coherentRealization coherentRealizationObjectsIso (relativeRightConeToRectangular p)
    (x := simplicialRelativeRightConeLabel p s) (y := simplicialRelativeRightConeApex p) rfl rfl

/-- An isomorphism of the original attached and rectangular cones induces an
isomorphism on the original marked coherent Hom. -/
theorem isIso_relativeRightConeToRectangularHomMap (p : X ⟶ C)
    [IsIso (relativeRightConeToRectangular p)]
    (s : C _⦋0⦌) : IsIso (relativeRightConeToRectangularHomMap p s) := by
  exact CoherentWeight.isIso_homMap_iso (coherentRealization.mapIso
    (asIso (relativeRightConeToRectangular p)))
    (RightMappingComparison.vertex_map _ _ _ (simplicialRelativeRightConeLabel p s))
    (RightMappingComparison.vertex_map _ _ _ (simplicialRelativeRightConeApex p))

/-- A monomorphic input gives an isomorphism on the original marked coherent Hom. -/
theorem isIso_relativeRightConeToRectangularHomMap_of_mono (p : X ⟶ C) [Mono p]
    (s : C _⦋0⦌) : IsIso (relativeRightConeToRectangularHomMap p s) := by
  let : IsIso (relativeRightConeToRectangular p) := isIso_relativeRightConeToRectangular_of_mono p
  exact isIso_relativeRightConeToRectangularHomMap p s

/-- Over a quasicategory, the original first-fiber map followed by the identity-cone
isomorphism and the actual rectangular-cone Hom map is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_comp_rectangular
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (s : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj C)) s ≫
        homMap (coherentRelativeConeIdentityIso p).hom
          (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p) ≫
        relativeRightConeToRectangularHomMap p s) := by
  let : (coneBoxSSet p).Quasicategory := quasicategory_coneBox hp
  let x := simplicialRelativeRightConeLabel p s
  let y := simplicialRelativeRightConeApex p
  let f := relativeRightConeToBox p
  let q := realizedHomMap coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl
  let I := 𝟙 (coherentRealization.obj C)
  let j := homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p)
  have he : coherentFirstFiberComparison p I s ≫ j ≫ q =
      HigherToposTheory.rightMappingRealization.map
        (simplicialRelativeRightConeFiberLift p s ≫ rightMappingSpaceMap f x y) ≫
      rightMappingComparison (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
    rw [← Category.assoc, coherentFirstFiberComparison_identity, Category.assoc,
      ← rightMappingComparison_naturality f x y, Functor.map_comp, Category.assoc]
  have h₁ := isIso_relativeRightConeFiberLift_toBox p s
  change simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p I s ≫ j ≫ q)
  rw [he, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp]
  let : IsIso (toKanHomotopyCategory.map (rightMappingComparison
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_rightMappingComparison
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
  infer_instance

/-- For a right fibration over a quasicategory, the first-fiber map splits in the
Kan homotopy category, using the map into the actual rectangular cone. -/
theorem isSplitMono_coherentFirstFiberComparison_of_quasicategory [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (s : C _⦋0⦌) :
    IsSplitMono
      (toKanHomotopyCategory.map (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj C)) s)) := by
  let f := coherentFirstFiberComparison p (𝟙 (coherentRealization.obj C)) s
  let g := homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p) ≫
    relativeRightConeToRectangularHomMap p s
  let : IsIso (toKanHomotopyCategory.map (f ≫ g)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_comp_rectangular p hp s)
  refine IsSplitMono.mk' ⟨toKanHomotopyCategory.map g ≫ inv (toKanHomotopyCategory.map (f ≫ g)), ?_⟩
  change toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g ≫
    inv (toKanHomotopyCategory.map (f ≫ g)) = 𝟙 _
  rw [← Functor.map_comp_assoc, IsIso.hom_inv_id]

/-- For a right fibration over a quasicategory, the first-fiber map into the
coherent straightening is monic in the Kan homotopy category. -/
theorem mono_coherentFirstFiberComparison_of_rightFibrations [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (s : C _⦋0⦌) :
    Mono (toKanHomotopyCategory.map (coherentFirstFiberComparison p (𝟙 (coherentRealization.obj C)) s)) := by
  let := isSplitMono_coherentFirstFiberComparison_of_quasicategory p hp s
  infer_instance

private def coneBoxSliceAdjoint (p : X ⟶ C) :
    (simplicialJoinUnderRight Δ[0]).obj X ⟶ Under.mk (coneBoxTip p) :=
  Under.homMk (coneBoxJoin p) (coneBoxJoin_inr p)

private def coneBoxSliceMap (p : X ⟶ C) : X ⟶ leftJoinExtensions (coneBoxTip p) :=
  (simplicialJoinUnderRightAdjunction Δ[0]).homEquiv _ _ (coneBoxSliceAdjoint p)

private theorem coneBoxSliceMap_projection (p : X ⟶ C) :
    coneBoxSliceMap p ≫ leftJoinExtensionsProjection (coneBoxTip p) = p ≫ coneBoxBase p :=
  (simplicialJoinUnderRight_homEquiv_projection (coneBoxSliceAdjoint p)).trans (coneBoxJoin_inl p)

private theorem coneBoxSliceMap_app (p : X ⟶ C) {m : ℕ} (x : X _⦋m⦌) :
    ((coneBoxSliceMap p).app (op ⦋m⦌) x).right =
      simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneBoxJoin p :=
  simplicialJoinUnderRight_homEquiv_app_right (coneBoxSliceAdjoint p) _ x

private theorem coneBoxSliceMap_mixed (p : X ⟶ C) {m : ℕ} (x : X _⦋m⦌) :
    SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫
      ((coneBoxSliceMap p).app (op ⦋m⦌) x).right) =
      (⟨.mixed m 0, mixed_total m 0,
        ⟨SSet.yonedaEquiv.symm x ≫ p, fst _ _ ≫ SSet.yonedaEquiv.symm x,
          Category.assoc _ _ _⟩⟩ : (coneBoxFamily p).Simplex (m + 0 + 1)) := by
  rw [coneBoxSliceMap_app, coneBoxJoin_mixed]
  exact boxMixedSimplex_yoneda _

private theorem coneBoxSliceMap_isPullback (p : X ⟶ C) :
    IsPullback (coneBoxSliceMap p) p (leftJoinExtensionsProjection (coneBoxTip p)) (coneBoxBase p) := by
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨⟨m⟩⟩
  let d := op ⦋m⦌
  let pt : (Δ[m] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  let r := lift (𝟙 (Δ[m] : SSet.{u})) pt
  have hr : r ≫ fst _ _ = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
  have hr' : fst (Δ[m] : SSet.{u}) Δ[0] ≫ r = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine (Types.isPullback_iff _ _ _ _).2 ⟨congr_app (coneBoxSliceMap_projection p) d, ?_, ?_⟩
  · intro x y h
    have he := congrArg (fun g ↦ SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫ g.right)) h.1
    change SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫ ((coneBoxSliceMap p).app d x).right) = _ at he
    rw [coneBoxSliceMap_mixed, coneBoxSliceMap_mixed] at he
    have hf := congrArg ConeBox.family (eq_of_heq (CutFamily.Simplex.mk.inj he).2)
    have hxy := congrArg (r ≫ ·) hf
    simp only [← Category.assoc, hr, Category.id_comp] at hxy
    exact SSet.yonedaEquiv.symm.injective hxy
  · intro z c h
    let a := SSet.yonedaEquiv.symm c
    have hl : simplicialJoinInl Δ[m] Δ[0] ≫ z.right = a ≫ coneBoxBase p := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp (f := a), show SSet.yonedaEquiv a = c from Equiv.apply_symm_apply _ _]
      exact h
    let g : coneBoxMarkedJoin p a := ⟨z.right, hl, Under.w z⟩
    let b := coneBoxMarkedData g
    let x := r ≫ b.family
    have hx : x ≫ p = a := by
      change (r ≫ b.family) ≫ p = _
      rw [Category.assoc, b.over_base, ← Category.assoc, hr, Category.id_comp]
      exact coneBoxMarkedData_base g
    refine ⟨SSet.yonedaEquiv x, ?_, by rw [← SSet.yonedaEquiv_comp, hx, Equiv.apply_symm_apply]⟩
    apply Under.UnderMorphism.ext
    apply (cancel_epi (simplicialJoinStdIso m 0).inv).1
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫
      ((coneBoxSliceMap p).app d (SSet.yonedaEquiv x)).right) = coneBoxMarkedStd p a g
    rw [coneBoxSliceMap_mixed, coneBoxMarkedStd_eq]
    congr 1
    apply ConeBox.ext
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv x) ≫ p = b.base
      rw [Equiv.symm_apply_apply]
      exact hx.trans (coneBoxMarkedData_base g).symm
    · rw [Equiv.symm_apply_apply]
      change fst (Δ[m] : SSet.{u}) Δ[0] ≫ (r ≫ b.family) = _
      rw [← Category.assoc, hr', Category.id_comp]

/-- A right fibration over a quasicategory is the exact pullback of a slice projection
along the inclusion into the quasicategory of rectangular cone diagrams. -/
theorem exists_rightFibration_pullback_slice [C.Quasicategory] (p : X ⟶ C)
    (hp : rightFibrations p) :
    ∃ (D : SSet.{u}) (b : C ⟶ D) (v : (Δ[0] : SSet.{u}) ⟶ D)
      (a : X ⟶ leftJoinExtensions v),
      D.Quasicategory ∧ IsPullback a p (leftJoinExtensionsProjection v) b :=
  ⟨_, coneBoxBase p, coneBoxTip p, coneBoxSliceMap p,
    quasicategory_coneBox hp, coneBoxSliceMap_isPullback p⟩

end
end HigherToposTheory
