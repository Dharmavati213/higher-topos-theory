module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import all HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Undercategories of small diagrams of compact objects

An input for [HTT Lemma 5.4.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=461)
(April 2017, printed p. 443), at any regular cardinal `κ`.

* `isKappaCompactLeftFibration_undercategory_of_compact`. For a `κ`-small diagram `p : K ⟶ C`
  of `κ`-compact objects, `C_{p/} ⟶ C` is a `κ`-compact left fibration in the sense of
  HTT Definition 5.3.4.5. The diagram `p` is a compact object of `Fun(K, C)`, and the fat model
  of `C_{p/}` is the pullback of the arrows out of `p` along the constant diagrams
  `C ⟶ Fun(K, C)`, which preserve `κ`-filtered colimits.

The diagrams, the shapes and the quasicategories lie in `SSet.{u}`, the filtered shapes are
`w`-small, and the cardinal has an independent universe.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-! ### The undercategory of a diagram as a pullback of the undercategory of a point -/

/-- Transpose a family of cylinders in `C` to a family of arrows in the functor quasicategory. -/
private def arrowTranspose {T : SSet.{u}} (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C) :
    T ⟶ (ihom Δ[1]).obj ((ihom K).obj C) :=
  curry (curry ((α_ K Δ[1] T).inv ≫ uncurry e))

private theorem comp_arrowTranspose {S T : SSet.{u}} (f : S ⟶ T)
    (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C) : f ≫ arrowTranspose e = arrowTranspose (f ≫ e) := by
  rw [arrowTranspose, arrowTranspose, ← curry_natural_left, ← curry_natural_left,
    uncurry_natural_left]
  simp

private def arrowUntranspose {T : SSet.{u}} (e : T ⟶ (ihom Δ[1]).obj ((ihom K).obj C)) :
    T ⟶ (ihom (K ⊗ Δ[1])).obj C :=
  curry ((α_ K Δ[1] T).hom ≫ uncurry (uncurry e))

private theorem arrowUntranspose_transpose {T : SSet.{u}} (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C) :
    arrowUntranspose (arrowTranspose e) = e := by
  simp [arrowUntranspose, arrowTranspose]

private theorem arrowTranspose_untranspose {T : SSet.{u}}
    (e : T ⟶ (ihom Δ[1]).obj ((ihom K).obj C)) : arrowTranspose (arrowUntranspose e) = e := by
  simp [arrowUntranspose, arrowTranspose]

private def arrowTransposeIso (K C : SSet.{u}) :
    (ihom (K ⊗ Δ[1])).obj C ≅ (ihom Δ[1]).obj ((ihom K).obj C) where
  hom := arrowTranspose (𝟙 _)
  inv := arrowUntranspose (𝟙 _)
  hom_inv_id := by
    have h : Function.Injective (arrowTranspose (K := K) (C := C) (T := (ihom (K ⊗ Δ[1])).obj C)) :=
      Function.LeftInverse.injective arrowUntranspose_transpose
    apply h
    rw [← comp_arrowTranspose, arrowTranspose_untranspose, Category.comp_id]
  inv_hom_id := by
    rw [comp_arrowTranspose, Category.comp_id, arrowTranspose_untranspose]

private theorem arrowTranspose_endpoint {T : SSet.{u}} (e : T ⟶ (ihom (K ⊗ Δ[1])).obj C)
    (i : Fin 2) : arrowTranspose e ≫ arrowEndpoint ((ihom K).obj C) i =
      e ≫ (pre (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))).app C := by
  apply uncurry_injective
  rw [arrowTranspose, curry_arrowEndpoint, uncurry_natural_left, uncurry_curry, uncurry_pre_app,
    ← Category.assoc]
  congr 1

private theorem constant_eq_const (p : K ⟶ C) :
    curry (fst K C ≫ p) = SSet.const (SSet.yonedaEquiv (diagramPoint p)) := by
  have h : SSet.const (SSet.yonedaEquiv (diagramPoint p)) =
      stdSimplex.isTerminalObj₀.from C ≫ diagramPoint p := by
    conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply (diagramPoint p),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
  simp

/-- The fat undercategory of a diagram is the pullback, along the constant diagrams, of the arrows
out of the corresponding vertex of the functor quasicategory. -/
private theorem exists_isPullback_fixedSourceArrows (p : K ⟶ C) :
    ∃ m : fatUndercategory p ⟶ fixedSourceArrows (SSet.yonedaEquiv (diagramPoint p)),
      IsPullback m (fatUndercategoryProjection p)
        (fixedSourceArrowsTarget (SSet.yonedaEquiv (diagramPoint p))) (curry (snd K C)) := by
  have hθ : (arrowTransposeIso K C).hom ≫ arrowEndpoints ((ihom K).obj C) =
      fatSliceEndpointRestrictions K C := by
    rw [arrowEndpoints, CartesianMonoidalCategory.comp_lift]
    change lift (arrowTranspose (𝟙 _) ≫ _) (arrowTranspose (𝟙 _) ≫ _) = _
    rw [arrowTranspose_endpoint, arrowTranspose_endpoint, Category.id_comp, Category.id_comp]
    rfl
  have hδ : curry (snd K C) ≫ lift (SSet.const (SSet.yonedaEquiv (diagramPoint p))) (𝟙 _) =
      fatUndercategoryEndpointValues p := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
      ← constant_eq_const]
    rfl
  have big : IsPullback (fatUndercategoryCylinder p ≫ (arrowTransposeIso K C).hom)
      (fatUndercategoryProjection p) (arrowEndpoints ((ihom K).obj C))
      (curry (snd K C) ≫ lift (SSet.const (SSet.yonedaEquiv (diagramPoint p))) (𝟙 _)) :=
    (isPullback_fatUndercategoryEndpoints p).flip.of_iso (Iso.refl _) (arrowTransposeIso K C)
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using hθ.symm)
      (by simpa using hδ.symm)
  exact ⟨_, IsPullback.of_right' big (isPullback_fixedSourceArrowsTarget _)⟩

/-! ### Compactness -/

private theorem constantDiagram_eval (x : K _⦋0⦌) :
    curry (snd K C) ≫ evalAtVertex x C = 𝟙 C := by
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- The constant diagrams form a `κ`-continuous functor. -/
theorem HasSmallKappaFilteredColimits.isSmallKappaContinuous_constantDiagram
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (K : SSet.{u}) :
    IsSmallKappaContinuous.{u, v, w} (curry (snd K C) : C ⟶ (ihom K).obj C) κ where
  domain := hC
  codomain := (hC.diagramCategory K).quasicategory
  preserves_colimit {L} _ _ c hc := by
    let : C.Quasicategory := hC.quasicategory
    have e (x : K _⦋0⦌) : (c ≫ curry (snd K C)) ≫ evalAtVertex x C = c := by
      rw [Category.assoc, constantDiagram_eval, Category.comp_id]
    have h (x : K _⦋0⦌) : IsColimitDiagram ((c ≫ curry (snd K C)) ≫ evalAtVertex x C) :=
      (e x).symm ▸ hc
    exact (isColimitDiagram_functorSimplicialSet_iff _
      (fun x ↦ ⟨_, (Category.assoc _ _ _).symm, h x⟩)).2 h

/-- The two undercategories of a diagram are equivalent left fibrations. -/
private theorem fatUndercategory_zigzag [C.Quasicategory] (p : K ⟶ C) :
    LeftFibrationCovariantZigzag (Over.mk (simplicialUndercategoryProjection p))
      (Over.mk (fatUndercategoryProjection p)) := by
  refine LeftFibrationCovariantZigzag.of_vertexFibres
    (Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p))
    fun x ↦ ?_
  have e : ((Over.pullback x).map (Over.homMk (U := Over.mk (simplicialUndercategoryProjection p))
      (V := Over.mk (fatUndercategoryProjection p)) (fatUndercategoryComparison p)
      (fatUndercategoryComparison_projection p))).left = fatUndercategoryFiberComparison p x := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (fatUndercategoryFiberComparison_fst p x).symm
    · exact (pullback.lift_snd _ _ _).trans (fatUndercategoryFiberComparison_snd p x).symm
  rw [e]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p x)

private theorem isKappaCompactLeftFibration_undercategory_iff_fat [C.Quasicategory]
    {κ : Cardinal.{v}} (p : K ⟶ C) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) ↔
      IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (fatUndercategoryProjection p)) :=
  (fatUndercategory_zigzag p).isKappaCompactLeftFibration_iff
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p))

private theorem IsKappaCompactLeftFibration.of_iso {κ : Cardinal.{v}} {P Q : Over C} (e : P ≅ Q)
    (hP : IsKappaCompactLeftFibration.{u, v, w} κ P) :
    IsKappaCompactLeftFibration.{u, v, w} κ Q := by
  have z := LeftFibrationCovariantZigzag.of_iso e.symm hP.2.1
  have hQ : leftFibrations Q.hom :=
    (leftFibrations.arrow_mk_iso_iff
      (Arrow.isoMk ((Over.forget C).mapIso e) (Iso.refl _) (by simp))).1 hP.2.1
  exact (z.isKappaCompactLeftFibration_iff hQ hP.2.1).2 hP

/-- The undercategory of a `κ`-small diagram of `κ`-compact objects is a `κ`-compact left
fibration. No colimit of the diagram is assumed to exist. -/
theorem isKappaCompactLeftFibration_undercategory_of_compact
    {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (p.app (op ⦋0⦌) k)) :
    IsKappaCompactLeftFibration.{u, v, w} κ (Over.mk (simplicialUndercategoryProjection p)) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom K).obj C).Quasicategory := (hC.diagramCategory K).quasicategory
  have h₀ := isSmallKappaCompact_diagramPoint_of_vertexwise hC hK p hp
  rw [← diagramPoint_eq_functionSpaceDiagramPoint] at h₀
  have h₁ := (isKappaCompactLeftFibration_undercategory_iff_fat _).1
    ((isKappaCompactObject_iff_isKappaCompactLeftFibration _).1 h₀)
  let x : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C := SSet.const (SSet.yonedaEquiv (diagramPoint p))
  have h₂ : IsKappaCompactLeftFibration.{u, v, w} κ
      (Over.mk (fixedSourceArrowsTarget (SSet.yonedaEquiv x))) :=
    h₁.of_iso (Over.isoMk (fatUndercategoryPointIso x) (fatUndercategoryPointIso_hom_target x))
  have hx : SSet.yonedaEquiv x = SSet.yonedaEquiv (diagramPoint p) := by
    exact congrArg SSet.yonedaEquiv ((SSet.yonedaEquiv_symm_zero _).symm.trans
      (Equiv.symm_apply_apply _ _))
  rw [hx] at h₂
  obtain ⟨m, hm⟩ := exists_isPullback_fixedSourceArrows p
  apply (isKappaCompactLeftFibration_undercategory_iff_fat p).2
  refine (h₂.baseChange (hC.isSmallKappaContinuous_constantDiagram K)).of_iso
    (Over.isoMk hm.isoPullback.symm ?_)
  simp

end

end HigherToposTheory
