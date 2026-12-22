module

public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Limits in `Cat∞` as Cartesian sections

[HTT Corollary 3.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 9, 2017, printed p. 216): for a diagram `p : K → Cat∞ᵒᵖ` and a
Cartesian fibration `X → K` classified by `p`, the limit of `p` in `Cat∞` is
equivalent to the quasicategory `Map♭_K(K♯, X♮)` of Cartesian sections.

The proof follows the printed one. Extend `p` to a colimit cone
`p̄ : K▷ → Cat∞ᵒᵖ` and let `Z → K▷` be the literal classifier pullback. By
HTT Proposition 3.3.3.1 the restriction of Cartesian sections from `K▷` to `K`
is a categorical equivalence. Restriction to the cone point is a trivial Kan
fibration because the cone point inclusion is right anodyne. The fiber of `Z`
over the cone point is the value of `p̄` there. Finally, the restricted
classifier pullback over `K` is Cartesian equivalent to `X`, and the flat
mapping functor `Map♭_K(K♯, -)` preserves Cartesian equivalences between
fibrant objects.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace MarkedSSet

variable {B : SSet.{v}}

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_flatMapOverFunctor_map (A : MarkedSSetOver B) {X Y : MarkedSSetOver B}
    (f : X ⟶ Y) (hf : (cofibrationsOver B).rlp f) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp ((flatMapOverFunctor A).map f) := by
  intro K M i hi
  have hi' : cofibrationsOver B ((flatTensorOver A).map i) := by
    change cofibrations ((flatTensorOver A).map i).left
    apply (cofibrations_iff _).2
    rw [flatTensorOver_map_hom]
    let : Mono i := hi
    exact (tensorRight A.left.obj).map_mono i
  exact ((flatTensorParameterAdjunction A).hasLiftingProperty_iff i f).1 (hf _ hi')

open HomotopicalAlgebra in
/-- The flat mapping functor `Map♭_B(A, -)` carries Cartesian equivalences between
fibrant objects to categorical equivalences. -/
theorem categoricalEquivalences_markedMapOverPostcomp (A : MarkedSSetOver B)
    {X Y : MarkedSSetOver B} (hx : markedAnodyne.rlp X.hom) (hy : markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    categoricalEquivalences (markedMapOverPostcomp A f).hom := by
  change categoricalEquivalences ((flatMapOverFunctor A).map f)
  let R := flatMapOverFunctor A
  obtain ⟨M, _, hC, hW, hF, _⟩ := exists_cartesianModelCategory B
  let := M
  let : IsFibrant X := (isFibrant_cartesian_iff hF X).2 hx
  let : IsFibrant Y := (isFibrant_cartesian_iff hF Y).2 hy
  let : WeakEquivalence f := (weakEquivalence_iff f).2 (by rw [hW]; exact hf)
  let fac := Classical.choice (inferInstance : Nonempty (FibrantBrownFactorization f))
  have htriv : ∀ {P Q : MarkedSSetOver B} (k : P ⟶ Q), Fibration k → WeakEquivalence k →
      categoricalEquivalences (R.map k) := by
    intro P Q k hkF hkW
    have hk : trivialFibrations (MarkedSSetOver B) k := (mem_trivialFibrations_iff _).2 ⟨hkF, hkW⟩
    rw [← cofibrations_rlp, hC] at hk
    exact categoricalEquivalence_of_rlp_monomorphisms (rlp_flatMapOverFunctor_map A k hk)
  have hr : categoricalEquivalences (R.map fac.r) := htriv _ inferInstance inferInstance
  have hp : categoricalEquivalences (R.map fac.p) := htriv _ inferInstance inferInstance
  have hir : R.map fac.i ≫ R.map fac.r = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, fac.i_r, CategoryTheory.Functor.map_id]
  have hi := categoricalEquivalences.of_postcomp (R.map fac.i) (R.map fac.r) hr
    (hir.symm ▸ categoricalEquivalences.id_mem _)
  rw [← fac.fac, CategoryTheory.Functor.map_comp]
  exact categoricalEquivalences.comp_mem _ _ hi hp

/-- Over the point, the parameter slice maps out of the maximally marked point are
the marked maps out of the parameter. -/
private def pointParameterSliceEquiv (W : MarkedSSetOver (Δ[0] : SSet.{v})) (P : MarkedSSet.{v}) :
    (diagramParameter (sharpDiagram (𝟙 (Δ[0] : SSet.{v}))) P ⟶ W) ≃ (P ⟶ W.left) where
  toFun f := lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ f.left
  invFun g := Over.homMk (snd _ _ ≫ g) (isTerminalSharpPoint.hom_ext _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    change snd _ _ ≫ lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ f.left = f.left
    have h : snd (sharp.obj (Δ[0] : SSet.{v})) P ≫ lift (isTerminalSharpPoint.from P) (𝟙 P) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (isTerminalSharpPoint.hom_ext _ _)
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp])
    exact (reassoc_of% h) f.left
  right_inv g := by
    change lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ snd _ _ ≫ g = g
    rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- Sections over the point of a marked object over the point form that marked object. -/
def markedMapOverPointIso (W : MarkedSSetOver (Δ[0] : SSet.{v})) :
    markedMapOver (sharpDiagram (𝟙 (Δ[0] : SSet.{v}))) W ≅ W.left :=
  isoOfNaturalHomEquiv
    (fun P ↦ (markedMapSliceHomEquiv _ W P).trans (pointParameterSliceEquiv W P))
    (fun {P Q} k f ↦ by
      simp only [Equiv.trans_apply]
      rw [markedMapSliceHomEquiv_parameter]
      change lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ (𝟙 _ ⊗ₘ k) ≫ _ =
        k ≫ lift (isTerminalSharpPoint.from Q) (𝟙 Q) ≫ _
      rw [← Category.assoc, ← Category.assoc]
      congr 1)

end MarkedSSet

/-- The literal classifier pullback is classified by its diagram. -/
theorem cartesianFibrationClassifiedBy_cartesianClassifierPullback {S : SSet.{u + 1}}
    (p : S ⟶ catInfinity.{u}.op) :
    CartesianFibrationClassifiedBy (cartesianClassifierPullback p) p :=
  Relation.EqvGen.refl _

private theorem evaluatedLabel_eq {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :
    evaluatedLabel p s = op (catInfinity.vertexEquiv (opObjEquiv (p.app (op ⦋0⦌) s))) := by
  have h := coherentTranspose_vertex (ambientClassifierLabel p) s
  rw [Equiv.apply_symm_apply] at h
  rw [← catInfinity.oppositeIso_vertex, Equiv.symm_apply_apply]
  exact ((Equiv.eq_symm_apply _).1 h).symm

/-- The restriction of the literal classifier pullback over a right cone to
the original simplicial set is the classifier pullback of the restricted diagram. -/
def cartesianClassifierPullbackRestrictionIso {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ catInfinity.{u}.op) :
    (Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).obj
        (cartesianClassifierPullback q) ≅
      cartesianClassifierPullback (simplicialRightConeDiagram.app K ≫ q) :=
  ((Over.pullbackComp (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))
      (MarkedSSet.sharp.map (q ≫ catInfinity.oppositeIso.hom))).app
        ambientMarkedUniversalProjection).symm ≪≫
    eqToIso (congrArg (fun m ↦ (Over.pullback m).obj ambientMarkedUniversalProjection)
      (by rw [← Functor.map_comp, Category.assoc]))

/-- HTT Corollary 3.3.3.2. Let `p : K → Cat∞ᵒᵖ` be a diagram and `X → K` a
naturally marked Cartesian fibration classified by `p`. For any limit of `p` in
`Cat∞`, given as a colimit cone `p̄ : K▷ → Cat∞ᵒᵖ` extending `p`, the value of
`p̄` at the cone point is categorically equivalent to the quasicategory
`Map♭_K(K♯, X♮)` of Cartesian sections. In particular the two are isomorphic in
the homotopy category `hCat∞`. -/
theorem exists_categoricalEquivalence_limit_cartesianSections
    {K : SSet.{u + 1}} (p : K ⟶ catInfinity.{u}.op) (X : MarkedSSetOver K)
    (hX : MarkedSSet.markedAnodyne.rlp X.hom) (hp : CartesianFibrationClassifiedBy X p)
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hpbar : simplicialRightConeDiagram.app K ≫ pbar = p)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K)))) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K)) X : SSet.{u + 1}),
      categoricalEquivalences f := by
  subst hpbar
  let ι := simplicialRightConeDiagram.app K
  let v := simplicialRightConeVertex K
  let b : (Δ[0] : SSet.{u + 1}) ⟶ simplicialRightCone K := SSet.const v
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  -- HTT Proposition 3.3.3.1: restriction of sections from `K▷` to `K`.
  have hθ : categoricalEquivalences (MarkedSSet.markedSectionRestriction ι Z).hom :=
    (isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar Z hZ
      (Relation.EqvGen.refl _)).1 hlim
  -- Restriction to the cone point is a trivial Kan fibration.
  have hb : b = simplicialRightConePoint.app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have hbA : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map b) := by
    rw [hb]
    exact MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint K))
  let j : MarkedSSet.sharpDiagram b ⟶ MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)) :=
    Over.homMk (MarkedSSet.sharp.map b) (by
      change MarkedSSet.sharp.map b ≫ MarkedSSet.sharp.map (𝟙 _) = MarkedSSet.sharp.map b
      rw [MarkedSSet.sharp.map_id, Category.comp_id])
  have hev := MarkedSSet.trivialKanFibrations_flatMapOverPrecomp j hbA hZ
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hev
  obtain ⟨sec, _, hsec, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hev
  have hsecE : categoricalEquivalences sec :=
    categoricalEquivalences.of_postcomp sec _ (categoricalEquivalence_of_rlp_monomorphisms hev)
      (hsec.symm ▸ categoricalEquivalences.id_mem _)
  -- The fiber over the cone point is the value of the diagram there.
  let W := (Over.pullback (MarkedSSet.sharp.map b)).obj Z
  let eW : W ≅ evaluationVertexFiber pbar v :=
    (Over.pullback (MarkedSSet.sharp.map b)).mapIso (cartesianClassifierPullbackIso pbar)
  let e₀ : catInfinity.lift (catInfinity.vertexEquiv (opObjEquiv (pbar.app (op ⦋0⦌) v))) ≅
      (ambientMarkedValue (evaluatedLabel pbar v)).obj :=
    eqToIso (congrArg (fun x ↦ (ambientMarkedValue x).obj) (evaluatedLabel_eq pbar v)).symm
  -- The restricted classifier pullback is Cartesian equivalent to `X`.
  let T := cartesianClassifierTransport (ι ≫ pbar) X hX hp
  have hT := MarkedSSet.categoricalEquivalences_markedMapOverPostcomp
    (MarkedSSet.sharpDiagram (𝟙 K)) (cartesianClassifierPullback_rlp _) hX T
    (isCartesianEquivalence_cartesianClassifierTransport (ι ≫ pbar) X hX hp)
  let F := MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 K))
  let i₁ := MarkedSSet.forget.mapIso ((Over.forget _).mapIso eW.symm)
  let i₂ := MarkedSSet.forget.mapIso (MarkedSSet.markedMapOverPointIso W).symm
  let i₃ := MarkedSSet.forget.mapIso (MarkedSSet.markedSectionPullbackIso b Z).symm
  let i₄ := F.mapIso (cartesianClassifierPullbackRestrictionIso pbar)
  refine ⟨e₀.hom ≫ valueToEvaluationVertexFiber pbar v ≫ i₁.hom ≫ i₂.hom ≫ i₃.hom ≫ sec ≫
      (MarkedSSet.markedSectionRestriction ι Z).hom ≫ i₄.hom ≫
        (MarkedSSet.markedMapOverPostcomp _ T).hom, ?_⟩
  have h₀ := categoricalEquivalences.of_isIso e₀.hom
  have h₁ := categoricalEquivalences.of_isIso i₁.hom
  have h₂ := categoricalEquivalences.of_isIso i₂.hom
  have h₃ := categoricalEquivalences.of_isIso i₃.hom
  have h₄ := categoricalEquivalences.of_isIso i₄.hom
  exact categoricalEquivalences.comp_mem _ _ h₀ (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalence_valueToEvaluationVertexFiber pbar v)
    (categoricalEquivalences.comp_mem _ _ h₁ (categoricalEquivalences.comp_mem _ _ h₂
      (categoricalEquivalences.comp_mem _ _ h₃ (categoricalEquivalences.comp_mem _ _ hsecE
        (categoricalEquivalences.comp_mem _ _ hθ (categoricalEquivalences.comp_mem _ _ h₄ hT)))))))

end

end HigherToposTheory
