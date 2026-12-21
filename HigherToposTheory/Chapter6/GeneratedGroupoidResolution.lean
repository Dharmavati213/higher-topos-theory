module

public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations

/-!
# Augmenting a groupoid localization unit

This is the passage from simplicial objects to their actual augmented
resolutions in [HTT Remark 6.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=576)
(April 2017, printed p. 558).
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.GroupoidResolution

open LeanFormalizations.Quasicategories
  (rightMappingSpaceVertexEquiv rightMappingSpaceHomEquiv_vertex_val)

private theorem vertex_lift {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, f.app (op ⦋0⦌) x = y := by
  have h : (monomorphisms SSet.{u}).rlp f := by
    rw [SSet.rlp_monomorphisms]
    exact hf
  let i := initial.to (Δ[0] : SSet.{u})
  let b := SSet.yonedaEquiv.symm y
  let sq : CommSq (initial.to X) i f b := ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := ((h i (monomorphisms.infer_property i)).sq_hasLift sq).exists_lift
  exact ⟨SSet.yonedaEquiv l.l, by
    rw [← SSet.yonedaEquiv_comp, l.fac_right, Equiv.apply_symm_apply]⟩

private theorem exists_edge_lift {X Y : SSet.{u}} {F : X ⟶ Y} {x y : X _⦋0⦌}
    (h : trivialKanFibrations (HigherToposTheory.rightMappingSpaceMap F x y))
    (e : Y.Edge (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) :
    ∃ d : X.Edge x y, d.map F = e := by
  let R := LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y
  have hR : trivialKanFibrations R :=
    (trivialKanFibrations.arrow_mk_iso_iff (rightMappingSpaceMapArrowIso F x y)).1 h
  let v := (rightMappingSpaceVertexEquiv _ _).symm e
  obtain ⟨w, hw⟩ := vertex_lift hR v
  let d := rightMappingSpaceVertexEquiv x y w
  refine ⟨d, SSet.Edge.ext ?_⟩
  have hw' := congrArg (fun z =>
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u})
      _ _ (SSet.yonedaEquiv.symm z)).val) hw
  rw [← SSet.yonedaEquiv_symm_comp,
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
    rightMappingSpaceHomEquiv_vertex_val, rightMappingSpaceHomEquiv_vertex_val,
    Equiv.apply_symm_apply] at hw'
  rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv.apply_symm_apply d.edge,
    ← SSet.yonedaEquiv_comp]
  rw [← SSet.yonedaEquiv.apply_symm_apply e.edge]
  exact congrArg SSet.yonedaEquiv
    ((cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
      (by simpa only [Category.assoc] using hw'))

private theorem forgetMap_vertex {C : SSet.{u}} (U : AugmentedSimplicialObjectIn C) :
    (forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U) =
      functionSpaceVertexEquiv _ C U.forget := by
  change ((pre simplicialObjectAugmentationInclusion).app C).app (op ⦋0⦌) _ = _
  rw [functionSpaceVertexEquiv_pre, AugmentedSimplicialObjectIn.forget_eq]

private theorem endpointDiagram_edge {C : SSet.{u}} {U V : AugmentedSimplicialObjectIn C}
    (e : (augmentedSimplicialObjectCategory C).Edge
      (functionSpaceVertexEquiv _ C U) (functionSpaceVertexEquiv _ C V)) :
    endpointDiagram (SSet.yonedaEquiv.symm e.edge) 1 = U ∧
      endpointDiagram (SSet.yonedaEquiv.symm e.edge) 0 = V := by
  constructor
  · rw [endpointDiagram, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      e.src_eq, Equiv.symm_apply_apply]
  · rw [endpointDiagram, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      e.tgt_eq, Equiv.symm_apply_apply]

/-- An ordinary simplicial-object localization unit lifts to a unit between
the original colimit augmentations. The lift restricts to the given unit
literally. Its universal property uses the same mapping-space test as
`ExhibitsGroupoidResolution`. -/
theorem exists_exhibitsGroupoidResolution_of_unit {C : SSet.{u}} [C.Quasicategory]
    {U : AugmentedSimplicialObjectIn C} (hU : IsResolution U)
    {V : SimplicialObjectIn C} (hV : IsGroupoidObject V)
    (hRealizations : HasSimplicialRealizations C)
    (e : (simplicialObjectCategory C).Edge
      (functionSpaceVertexEquiv _ C U.forget) (functionSpaceVertexEquiv _ C V))
    (he : ∀ W : SimplicialObjectIn C, IsGroupoidObject W →
      IsIso (precomposition (SSet.yonedaEquiv.symm e.edge) (functionSpaceVertexEquiv _ C W))) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C,
      endpointDiagram f 1 = U ∧ f ≫ forgetMap C = SSet.yonedaEquiv.symm e.edge ∧
        ExhibitsGroupoidResolution f := by
  obtain ⟨V', hV'⟩ := hRealizations V
  let e' : (simplicialObjectCategory C).Edge
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U))
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V')) :=
    SSet.Edge.mk e.edge (e.src_eq.trans (forgetMap_vertex U).symm)
      (e.tgt_eq.trans ((forgetMap_vertex V').trans
        (congrArg (functionSpaceVertexEquiv _ C) hV'.1)).symm)
  obtain ⟨d, hd⟩ := exists_edge_lift (trivialKanFibrations_forgetMap U V' hU) e'
  let f := SSet.yonedaEquiv.symm d.edge
  have hr : f ≫ forgetMap C = SSet.yonedaEquiv.symm e.edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg SSet.Edge.edge hd
  obtain ⟨h₁, h₀⟩ := endpointDiagram_edge d
  have hSource : IsResolution (endpointDiagram f 1) := h₁.symm ▸ hU
  have hTarget : IsGroupoidResolution (endpointDiagram f 0) := by
    rw [h₀]
    exact ⟨hV'.2, hV'.1.symm ▸ hV⟩
  refine ⟨f, h₁, hr, hSource, hTarget, fun W hW => ?_⟩
  apply (isIso_precomposition_iff_forgetMap f (fun i => ?_) W).2
  · rw [hr]
    exact he W.forget hW.2
  · fin_cases i
    · exact hTarget.1
    · exact hSource

/-- Two actual colimit augmentations of the same simplicial object are
equivalent as diagrams on the original augmented simplex index. -/
theorem areHomotopic_of_isResolution {C : SSet.{u}} [C.Quasicategory]
    {U V : AugmentedSimplicialObjectIn C} (hU : IsResolution U) (hV : IsResolution V)
    (h : U.forget = V.forget) : AreHomotopic U V := by
  let x := functionSpaceVertexEquiv _ C U.forget
  let r : (Δ[1] : SSet.{u}) ⟶ simplicialObjectCategory C := SSet.const x
  have hv : (forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) = x :=
    (forgetMap_vertex V).trans (congrArg (functionSpaceVertexEquiv _ C) h.symm)
  let e : (simplicialObjectCategory C).Edge
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C U))
      ((forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) :=
    SSet.Edge.mk (SSet.yonedaEquiv r)
    (by dsimp only [r]; rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const,
      SSet.yonedaEquiv_const, forgetMap_vertex])
    (by dsimp only [r]; rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const,
      SSet.yonedaEquiv_const, hv])
  obtain ⟨d, hd⟩ := exists_edge_lift (trivialKanFibrations_forgetMap U V hU) e
  let f := SSet.yonedaEquiv.symm d.edge
  have hr : f ≫ forgetMap C = r := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg SSet.Edge.edge hd
  obtain ⟨h₁, h₀⟩ := endpointDiagram_edge d
  have hRes (i : Fin 2) : IsResolution (endpointDiagram f i) := by
    fin_cases i
    · exact h₀.symm ▸ hV
    · exact h₁.symm ▸ hU
  have hIso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f))) := by
    apply isIso_homMk_of_isIso_precomposition
    intro w
    obtain ⟨W, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective w
    rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
    apply (isIso_precomposition_iff_forgetMap f hRes W).2
    rw [hr]
    exact isIso_precomposition_const _ _
  apply (areHomotopic_iff_exists_equivalenceEdge U V).2
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨d.edge, d.src_eq, d.tgt_eq, by
    dsimp only [f] at hIso
    rw [SSet.yonedaEquiv.apply_symm_apply] at hIso
    exact hIso⟩

/-- Effectiveness applies to the specified colimit augmentation of a
groupoid object. -/
theorem IsGroupoidResolution.isCechNerve {C : SSet.{u}} [C.Quasicategory]
    {U : AugmentedSimplicialObjectIn C} (hU : IsGroupoidResolution U)
    (hEffective : IsEffectiveGroupoid U.forget) : IsCechNerve U := by
  obtain ⟨V, hV, hCech⟩ := hEffective
  exact hCech.of_areHomotopic (areHomotopic_of_isResolution hV.2 hU.1 hV.1)

end HigherToposTheory.GroupoidResolution
