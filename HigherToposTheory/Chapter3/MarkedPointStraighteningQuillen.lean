module

public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# The marked point straightening Quillen equivalence

[HTT Lemma 3.2.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=206)
(April 9, 2017, printed p. 188). Evaluation at the unique object of the
realized point identifies marked diagrams there with marked simplicial sets.
This transports the actual marked straightening adjunction to the absolute
marked model category, where the maximum projection identifies the left
derived functor with the identity.
-/

universe u

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private abbrev B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u})
local notation "b₀" => straighteningPointObject

set_option backward.isDefEq.respectTransparency false in
private theorem pointAction_eq_snd (P : SimplicialPresheaf B₀.{u}) :
    P.action b₀ b₀ = snd _ _ := by
  let i := (λ_ (P.value b₀)).inv ≫ eId SSet.{u} b₀ ▷ P.value b₀
  have hi : snd _ _ ≫ i = 𝟙 ((b₀ ⟶[SSet.{u}] b₀) ⊗ P.value b₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro a
      exact (pointHom_subsingleton b₀ b₀ d).elim _ _
    · simp [i]
  rw [← Category.id_comp (P.action b₀ b₀), ← hi, Category.assoc]
  exact (congrArg (snd _ _ ≫ ·) (P.action_id b₀)).trans (Category.comp_id _)

private def pointEvaluation : MarkedSimplicialPresheafDiagram B₀.{u} ⥤ MarkedSSet.{u} where
  obj F := F.value b₀
  map a := MarkedSimplicialPresheafDiagram.component a b₀
  map_id F := MarkedSSet.hom_ext (SimplicialPresheafDiagram.component_id F.diagram b₀)
  map_comp f g := MarkedSSet.hom_ext (SimplicialPresheafDiagram.component_comp f.hom g.hom b₀)

set_option backward.isDefEq.respectTransparency false in
/-- The constant marked diagram used by the actual right adjoint over the point. -/
@[expose] def markedPointConstantDiagram (M : MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram (coherentRealization.obj (straighteningBasePoint : SSet.{u})) where
  diagram := ⟨SimplicialPresheaf.const _ M.obj⟩
  marked _ := M.marked
  const_mem _ := M.const_mem
  action_mem {x y} g {e} he := by
    change (SimplicialPresheaf.const B₀.{u} M.obj).translateSimplex (x := x) (y := y) g e ∈ M.marked
    have h : (SimplicialPresheaf.const B₀.{u} M.obj).translateSimplex g e = e :=
      (SimplicialPresheaf.translateSimplex_eq _ g e).trans
        ((congrArg (lift g e ≫ ·) (SimplicialPresheaf.const_action _ _ x y)).trans (lift_snd _ _))
    exact h.symm ▸ he

set_option backward.isDefEq.respectTransparency false in
private def pointConstantMapData {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    {a : markedPointConstantDiagram M ⟶ markedPointConstantDiagram N //
      ∀ x : B₀.{u}, SimplicialPresheafDiagram.component a.hom x = f.hom} := by
  let P := (markedPointConstantDiagram M).diagram.presheaf
  let Q := (markedPointConstantDiagram N).diagram.presheaf
  let comp (x : B₀.{u}) : P.value x ⟶ Q.value x := f.hom
  have ha (x y : B₀.{u}) : P.action x y ≫ comp x =
      (x ⟶[SSet.{u}] y) ◁ comp y ≫ Q.action x y := by
    change (SimplicialPresheaf.const B₀.{u} M.obj).action x y ≫ f.hom =
      (x ⟶[SSet.{u}] y) ◁ f.hom ≫ (SimplicialPresheaf.const B₀.{u} N.obj).action x y
    rw [SimplicialPresheaf.const_action, SimplicialPresheaf.const_action]
    exact (whiskerLeft_snd (x ⟶[SSet.{u}] y) f.hom).symm
  refine ⟨⟨SimplicialPresheaf.Transformation.ofAction comp ha, ?_⟩,
    SimplicialPresheaf.Transformation.mapValue_ofAction comp ha⟩
  intro x e he
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction comp ha x
  exact (congrArg (fun k ↦ e ≫ k ∈ (markedPointConstantDiagram N).marked x) h).mpr (f.map_mem he)

/-- The constant diagram takes a marked map to that map at every object. -/
def markedPointConstantDiagramMap {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    markedPointConstantDiagram M ⟶ markedPointConstantDiagram N :=
  (pointConstantMapData f).val

private theorem pointConstantMap_component {M N : MarkedSSet.{u}} (f : M ⟶ N) (x : B₀.{u}) :
    SimplicialPresheafDiagram.component (markedPointConstantDiagramMap f).hom x = f.hom :=
  (pointConstantMapData f).property x

private def pointConstant : MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B₀.{u} where
  obj := markedPointConstantDiagram
  map := markedPointConstantDiagramMap
  map_id M := MarkedSimplicialPresheafDiagram.Hom.ext (by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change _ = SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_id]
    exact pointConstantMap_component (𝟙 M) x)
  map_comp f g := MarkedSimplicialPresheafDiagram.Hom.ext (by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact (pointConstantMap_component (f ≫ g) x).trans
      (((SimplicialPresheafDiagram.component_comp (markedPointConstantDiagramMap f).hom
        (markedPointConstantDiagramMap g).hom x).trans
          (congrArg₂ (· ≫ ·) (pointConstantMap_component f x)
            (pointConstantMap_component g x))).symm))

private def pointEvaluationMap {F : MarkedSimplicialPresheafDiagram B₀.{u}} {M : MarkedSSet.{u}}
    (f : F.value b₀ ⟶ M) (x : B₀.{u}) : F.value x ⟶ M :=
  eqToHom (congrArg F.value (pointObject_unique x)) ≫ f

set_option backward.isDefEq.respectTransparency false in
private def pointEvaluationAssembleData {F : MarkedSimplicialPresheafDiagram B₀.{u}}
    {M : MarkedSSet.{u}} (f : F.value b₀ ⟶ M) :
    {a : F ⟶ pointConstant.obj M //
      ∀ x : B₀.{u}, SimplicialPresheafDiagram.component a.hom x = (pointEvaluationMap f x).hom} := by
  let P := F.diagram.presheaf
  let Q := (pointConstant.obj M).diagram.presheaf
  let comp (x : B₀.{u}) : P.value x ⟶ Q.value x := (pointEvaluationMap f x).hom
  have ha (x y : B₀.{u}) : P.action x y ≫ comp x =
      (x ⟶[SSet.{u}] y) ◁ comp y ≫ Q.action x y := by
    have hx := pointObject_unique x
    have hy := pointObject_unique y
    subst x
    subst y
    change P.action b₀ b₀ ≫ (pointEvaluationMap f b₀).hom =
      (b₀ ⟶[SSet.{u}] b₀) ◁ (pointEvaluationMap f b₀).hom ≫
        (SimplicialPresheaf.const B₀.{u} M.obj).action b₀ b₀
    rw [pointAction_eq_snd, SimplicialPresheaf.const_action]
    exact (whiskerLeft_snd (b₀ ⟶[SSet.{u}] b₀) (pointEvaluationMap f b₀).hom).symm
  refine ⟨⟨SimplicialPresheaf.Transformation.ofAction comp ha, ?_⟩,
    SimplicialPresheaf.Transformation.mapValue_ofAction comp ha⟩
  intro x e he
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction comp ha x
  exact (congrArg (fun k ↦ e ≫ k ∈ (pointConstant.obj M).marked x) h).mpr
    ((pointEvaluationMap f x).map_mem he)

private def pointEvaluationAssemble {F : MarkedSimplicialPresheafDiagram B₀.{u}} {M : MarkedSSet.{u}}
    (f : F.value b₀ ⟶ M) : F ⟶ pointConstant.obj M :=
  (pointEvaluationAssembleData f).val

private theorem pointEvaluationAssemble_component {F : MarkedSimplicialPresheafDiagram B₀.{u}}
    {M : MarkedSSet.{u}} (f : F.value b₀ ⟶ M) (x : B₀.{u}) :
    SimplicialPresheafDiagram.component (pointEvaluationAssemble f).hom x =
      (pointEvaluationMap f x).hom :=
  (pointEvaluationAssembleData f).property x

set_option backward.isDefEq.respectTransparency false in
private def pointEvaluationEquiv (F : MarkedSimplicialPresheafDiagram B₀.{u}) (M : MarkedSSet.{u}) :
    (pointEvaluation.obj F ⟶ M) ≃ (F ⟶ pointConstant.obj M) where
  toFun := pointEvaluationAssemble
  invFun a := MarkedSimplicialPresheafDiagram.component a b₀
  left_inv f := by
    apply MarkedSSet.hom_ext
    trans (pointEvaluationMap f b₀).hom
    · exact pointEvaluationAssemble_component f b₀
    · simp [pointEvaluationMap]
  right_inv a := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    have hx := pointObject_unique x
    subst x
    trans (pointEvaluationMap (MarkedSimplicialPresheafDiagram.component a b₀) b₀).hom
    · exact pointEvaluationAssemble_component (MarkedSimplicialPresheafDiagram.component a b₀) b₀
    · simp [pointEvaluationMap]

private def pointEvaluationAdjunction : pointEvaluation.{u} ⊣ pointConstant.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := pointEvaluationEquiv
    homEquiv_naturality_left_symm := by
      intro F G M f g
      apply MarkedSSet.hom_ext
      exact SimplicialPresheafDiagram.component_comp f.hom g.hom b₀
    homEquiv_naturality_right := by
      intro F M N f g
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      refine (pointEvaluationAssemble_component (f ≫ g) x).trans ?_
      refine Eq.trans ?_ ((SimplicialPresheafDiagram.component_comp
        (pointEvaluationAssemble f).hom (markedPointConstantDiagramMap g).hom x).trans
          (congrArg₂ (· ≫ ·) (pointEvaluationAssemble_component f x)
            (pointConstantMap_component g x))).symm
      exact congrArg MarkedSSet.Hom.hom (Category.assoc
        (eqToHom (congrArg F.value (pointObject_unique x))) f g).symm }

private abbrev pointForget := Over.forget (MarkedSSet.sharp.obj (straighteningBasePoint : SSet.{u}))

private def markedOverPointAdjunction : MarkedSSet.overPointFunctor.{u} ⊣ pointForget :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ ↦ {
      toFun := fun f ↦ f.left
      invFun := fun f ↦ Over.homMk f (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
      left_inv := fun _ ↦ Over.OverMorphism.ext rfl
      right_inv := fun _ ↦ rfl }
    homEquiv_naturality_left_symm := fun _ ↦ fun _ ↦ Over.OverMorphism.ext rfl
    homEquiv_naturality_right := fun _ _ ↦ rfl }

private def pointStraighteningIso :
    MarkedSSet.overPointFunctor.{u} ⋙
        coherentMarkedStraighteningFunctor straighteningPointIdentity ⋙ pointEvaluation ≅
      markedPointStraighteningFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    apply MarkedSSet.hom_ext
    change pointUnderlyingMap f.hom ≫ 𝟙 _ = 𝟙 _ ≫ pointUnderlyingMap f.hom
    rw [Category.comp_id, Category.id_comp])

/-- The actual marked unstraightening of the constant marked diagram over the realized point. -/
def markedPointUnstraighteningFunctor : MarkedSSet.{u} ⥤ MarkedSSet.{u} :=
  pointConstant ⋙ coherentMarkedUnstraighteningFunctor straighteningPointIdentity ⋙ pointForget

/-- The adjunction of the two original marked point-base functors. -/
def markedPointStraighteningAdjunction :
    markedPointStraighteningFunctor.{u} ⊣ markedPointUnstraighteningFunctor :=
  (markedOverPointAdjunction.comp
    ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).comp
      pointEvaluationAdjunction)).ofNatIsoLeft pointStraighteningIso


/-- The original straightened value under the point-base functor. -/
theorem markedPointStraighteningFunctor_obj (M : MarkedSSet.{u}) :
    markedPointStraighteningFunctor.obj M = markedPointStraightening M := by rfl

/-- The functorial maximum projection has the original pointwise components. -/
theorem markedPointStraighteningComparisonNat_app (M : MarkedSSet.{u}) :
    markedPointStraighteningComparisonNat.app M =
      eqToHom (markedPointStraighteningFunctor_obj M) ≫ markedPointStraighteningComparison M := by
  change _ = 𝟙 _ ≫ _
  exact (Category.id_comp _).symm

/-- The original right adjoint has the marking and underlying simplicial set of the
actual coherent unstraightening of a constant marked diagram over the point. -/
theorem markedPointUnstraighteningFunctor_obj (M : MarkedSSet.{u}) :
    markedPointUnstraighteningFunctor.obj M =
      (coherentMarkedUnstraightening straighteningPointIdentity
        (markedPointConstantDiagram M)).left := by rfl

/-- The original marked point unstraightening on morphisms is the coherent map. -/
theorem markedPointUnstraighteningFunctor_map {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    markedPointUnstraighteningFunctor.map f ≫ eqToHom (markedPointUnstraighteningFunctor_obj N) =
      eqToHom (markedPointUnstraighteningFunctor_obj M) ≫
        (coherentMarkedUnstraighteningMap straighteningPointIdentity
          (markedPointConstantDiagramMap f)).left := by
  let g := (coherentMarkedUnstraighteningMap straighteningPointIdentity
    (markedPointConstantDiagramMap f)).left
  change g ≫ 𝟙 _ = 𝟙 _ ≫ g
  exact (Category.comp_id g).trans (Category.id_comp g).symm

private theorem markedPointStraightening_map_cofibration {M N : MarkedSSet.{u}} (f : M ⟶ N)
    (hf : MarkedSSet.cofibrations f) :
    MarkedSSet.cofibrations (markedPointStraighteningFunctor.map f) := by
  let : Mono f.hom := (MarkedSSet.cofibrations_iff _).1 hf
  let := preservesMonomorphisms_rightMappingRealization coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves
  apply (MarkedSSet.cofibrations_iff _).2
  let comparison := (pointQIso N.obj).hom
  have h : (markedPointStraighteningFunctor.map f).hom ≫ comparison =
      (pointQIso M.obj).hom ≫ rightMappingRealization.map f.hom :=
    pointQIso_naturality f.hom
  have : Mono ((markedPointStraighteningFunctor.map f).hom ≫ comparison) :=
    h ▸ inferInstanceAs (Mono ((pointQIso M.obj).hom ≫ rightMappingRealization.map f.hom))
  exact mono_of_mono _ comparison

section Model

variable [ModelCategory MarkedSSet.{u}]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)

include hW in
private theorem markedPointStraightening_comparison_weakEquivalence (M : MarkedSSet.{u}) :
    weakEquivalences _ (markedPointStraighteningComparisonNat.app M) := by
  rw [hW]
  exact markedPointStraighteningComparison_cartesianEquivalence M

include hC hW in
/-- The original marked point-base adjunction preserves both classes of cofibrations. -/
theorem isQuillenAdjunction_markedPointStraightening :
    IsQuillenAdjunction markedPointStraighteningAdjunction.{u} where
  map_cofibration {M N} f hf := by
    rw [hC] at hf ⊢
    exact markedPointStraightening_map_cofibration f hf
  map_trivialCofibration {M N} f hf := by
    rw [mem_trivialCofibrations_iff] at hf ⊢
    let : Cofibration f := hf.1
    let : WeakEquivalence f := hf.2
    have hc : cofibrations _ (markedPointStraighteningFunctor.map f) := by
      rw [hC]
      exact markedPointStraightening_map_cofibration f (hC ▸ mem_cofibrations f)
    refine ⟨(cofibration_iff _).2 hc, (weakEquivalence_iff _).2 ?_⟩
    let c := markedPointStraighteningComparisonNat
    have h := c.naturality f
    change markedPointStraighteningFunctor.map f ≫ c.app _ = c.app _ ≫ f at h
    rw [← (weakEquivalences _).postcomp_iff _ _
      (markedPointStraightening_comparison_weakEquivalence hW _), h]
    exact (weakEquivalences _).comp_mem _ _
      (markedPointStraightening_comparison_weakEquivalence hW _) (mem_weakEquivalences f)

/-- In the original absolute model, the actual left derived functor is the identity
via the maximum projection. -/
def markedPointStraightening_leftDerivedIso :
    (isQuillenAdjunction_markedPointStraightening hC hW).leftDerived ≅
      𝟭 (weakEquivalences MarkedSSet.{u}).Localization := by
  let W := weakEquivalences MarkedSSet.{u}
  let L := W.Q
  let c := Functor.whiskerRight markedPointStraighteningComparisonNat L
  have : IsIso c := (NatTrans.isIso_iff_isIso_app c).2 fun M ↦
    Localization.inverts L W _ (markedPointStraightening_comparison_weakEquivalence hW M)
  let i := L.rightUnitor ≪≫ L.leftUnitor.symm ≪≫ (asIso c).symm
  letI := Functor.isLeftDerivedFunctor_of_inverts W (𝟭 W.Localization) i
  exact Functor.leftDerivedUnique _ _ (isQuillenAdjunction_markedPointStraightening hC hW).leftComparison
    i.hom W

end Model

/-- HTT Lemma 3.2.3.1. On the actual absolute Cartesian model category of marked simplicial
sets, original point-base straightening and unstraightening form a Quillen equivalence. -/
theorem exists_quillenEquivalence_markedPointStraightening :
    ∃ M : ModelCategory MarkedSSet.{u}, letI := M
      cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences ∧
      fibrations MarkedSSet.{u} =
        (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp ∧
      ∃ h : IsQuillenAdjunction markedPointStraighteningAdjunction.{u},
        h.leftDerived.IsEquivalence := by
  obtain ⟨M, hc, hw, hf, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let := M
  exact ⟨M, hc, hw, hf, isQuillenAdjunction_markedPointStraightening hc hw,
    Functor.isEquivalence_of_iso (markedPointStraightening_leftDerivedIso hc hw).symm⟩

end

end HigherToposTheory
