module

public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HigherToposTheory.Chapter2.SimplicialSliceMappingCylinder

/-!
# Left extensions along a simplicial map

[HTT Definition 4.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=303)
(April 9, 2017, printed p. 285) describes a left extension by an edge in the
diagram simplicial set or by a map from the time-one mapping cylinder.
The adjunction for the internal hom turns the edge into a prism map, and the
pushout condition identifies its time-one restriction with the given target
diagram precomposed by the original map of shapes.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K K' D : SSet.{u}}

/-- The time-one mapping cylinder `Mᵒᵖ(δ)` used for left extensions. -/
abbrev LeftExtensionCylinder (δ : K ⟶ K') : SSet.{u} :=
  pushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) δ

namespace LeftExtensionCylinder

variable (δ : K ⟶ K')

/-- Include the source prism in the time-one cylinder. -/
abbrev prismIn : K ⊗ Δ[1] ⟶ LeftExtensionCylinder δ := pushout.inl _ δ

/-- Include the target shape at time one. -/
abbrev targetIn : K' ⟶ LeftExtensionCylinder δ := pushout.inr _ δ

/-- Include the source shape at time zero. -/
abbrev sourceIn : K ⟶ LeftExtensionCylinder δ := SSet.ι₀ ≫ prismIn δ

/-- The actual cylinder is the pushout at time one. -/
theorem isPushout : IsPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) δ (prismIn δ) (targetIn δ) :=
  IsPushout.of_hasPushout _ _

@[reassoc]
theorem timeOne_prismIn : SSet.ι₁ ≫ prismIn δ = δ ≫ targetIn δ :=
  pushout.condition

/-- The prism parameter induces the cylinder's map to the interval. -/
def projection : LeftExtensionCylinder δ ⟶ (Δ[1] : SSet.{u}) :=
  pushout.desc (snd K Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (by simp [SSet.comp_const])

@[reassoc (attr := simp)]
theorem prismIn_projection : prismIn δ ≫ projection δ = snd K Δ[1] :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem targetIn_projection :
    targetIn δ ≫ projection δ = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem sourceIn_projection :
    sourceIn δ ≫ projection δ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  simp

/-- Simplicial opposition carries the source prism to the prism of the opposite shape. -/
def oppositePrismIso (K : SSet.{u}) : (K ⊗ (Δ[1] : SSet.{u})).op ≅ K.op ⊗ Δ[1] := by
  letI : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor K Δ[1]) ≪≫
    tensorIso (Iso.refl _) (stdSimplex.opIso ⦋1⦌)

private theorem oppositePrism_timeOne :
    SSet.opFunctor.map (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (oppositePrismIso K).hom = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [oppositePrismIso, ← Functor.map_comp]
  · simp only [oppositePrismIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Category.assoc,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_snd_assoc, ← Functor.map_comp_assoc,
      SSet.ι₁_snd, SSet.ι₀_snd]
    ext n x
    exact stdSimplex.ext _ _ (fun _ ↦ rfl)

private theorem opposite_isPushout :
    IsPushout (SSet.ι₀ : K.op ⟶ K.op ⊗ Δ[1]) (SSet.opFunctor.map δ)
      ((oppositePrismIso K).inv ≫ SSet.opFunctor.map (prismIn δ))
      (SSet.opFunctor.map (targetIn δ)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  apply ((isPushout δ).map SSet.opFunctor).of_iso
    (Iso.refl _) (oppositePrismIso K) (Iso.refl _) (Iso.refl _)
  · simpa using oppositePrism_timeOne (K := K)
  · simp
  · simp
  · simp

/-- View the opposite arrow over its target to use the time-zero slice cylinder. -/
abbrev oppositeSliceArrow : Over.mk (SSet.opFunctor.map δ) ⟶ Over.mk (𝟙 K'.op) :=
  Over.homMk (SSet.opFunctor.map δ)

/-- The opposite of the time-one cylinder is the time-zero cylinder of the opposite arrow. -/
def opIso : (LeftExtensionCylinder δ).op ≅
    SimplicialSliceMappingCylinder.carrier (oppositeSliceArrow δ) :=
  (opposite_isPushout δ).isoIsPushout _ _
    (SimplicialSliceMappingCylinder.isPushout_obj (oppositeSliceArrow δ))

@[reassoc (attr := simp)]
theorem op_targetIn_opIso : SSet.opFunctor.map (targetIn δ) ≫ (opIso δ).hom =
    (SimplicialSliceMappingCylinder.targetIn (oppositeSliceArrow δ)).left :=
  IsPushout.inr_isoIsPushout_hom _ _ (opposite_isPushout δ)
    (SimplicialSliceMappingCylinder.isPushout_obj (oppositeSliceArrow δ))

@[reassoc (attr := simp)]
theorem op_prismIn_opIso : SSet.opFunctor.map (prismIn δ) ≫ (opIso δ).hom =
    (oppositePrismIso K).hom ≫
      (SimplicialSliceMappingCylinder.prismIn (oppositeSliceArrow δ)).left := by
  rw [← cancel_epi (oppositePrismIso K).inv, Iso.inv_hom_id_assoc]
  exact IsPushout.inl_isoIsPushout_hom _ _ (opposite_isPushout δ)
    (SimplicialSliceMappingCylinder.isPushout_obj (oppositeSliceArrow δ))

end LeftExtensionCylinder

/-- **HTT Definition 4.3.3.1.** A left extension has a target diagram and an
oriented edge from the original diagram to its restriction. The data and the
cylinder comparison are defined even when the target is an arbitrary simplicial set. -/
structure LeftExtension (δ : K ⟶ K') (f : K ⟶ D) where
  /-- The extending diagram on the target shape. -/
  target : K' ⟶ D
  /-- The actual edge in the diagram simplicial set. -/
  edge : ((ihom K).obj D).Edge (functionSpaceVertexEquiv K D f)
    (functionSpaceVertexEquiv K D (δ ≫ target))

namespace LeftExtension

variable {δ : K ⟶ K'} {f : K ⟶ D}

private theorem curry_edge_face (H : K ⊗ Δ[1] ⟶ D) (i : Fin 2) :
    ((ihom K).obj D).δ i (yonedaEquiv (curry H)) =
      functionSpaceVertexEquiv K D
        (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
  let F := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H
  have hδ : K ◁ stdSimplex.δ i = fst K Δ[0] ≫
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := by
    fin_cases i <;> apply CartesianMonoidalCategory.hom_ext <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h : stdSimplex.δ i ≫ curry H = functionSpaceDiagramPoint F := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hδ, Category.assoc]
    have hpoint := uncurry_functionSpaceDiagramPoint F (Δ[0] : SSet.{u})
    rwa [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpoint
  change ((ihom K).obj D).map (SimplexCategory.δ i).op (yonedaEquiv (curry H)) = _
  rw [SSet.yonedaEquiv_naturality]
  change yonedaEquiv (stdSimplex.δ i ≫ curry H) = _
  simpa only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, F] using
    congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) h

/-- Form the cylinder diagram from the actual prism of the extension edge. -/
def toCylinder (e : LeftExtension δ f) : LeftExtensionCylinder δ ⟶ D :=
  pushout.desc (uncurry (yonedaEquiv.symm e.edge.edge)) e.target (by
    apply (functionSpaceVertexEquiv K D).injective
    have h := curry_edge_face (uncurry (yonedaEquiv.symm e.edge.edge)) (0 : Fin 2)
    rw [curry_uncurry, Equiv.apply_symm_apply, e.edge.tgt_eq] at h
    exact h.symm)

@[reassoc (attr := simp)]
theorem prismIn_toCylinder (e : LeftExtension δ f) :
    LeftExtensionCylinder.prismIn δ ≫ e.toCylinder = uncurry (yonedaEquiv.symm e.edge.edge) := by
  rw [toCylinder, pushout.inl_desc]

@[reassoc (attr := simp)]
theorem targetIn_toCylinder (e : LeftExtension δ f) :
    LeftExtensionCylinder.targetIn δ ≫ e.toCylinder = e.target := by
  rw [toCylinder, pushout.inr_desc]

@[reassoc (attr := simp)]
theorem sourceIn_toCylinder (e : LeftExtension δ f) :
    LeftExtensionCylinder.sourceIn δ ≫ e.toCylinder = f := by
  rw [LeftExtensionCylinder.sourceIn, Category.assoc, prismIn_toCylinder]
  apply (functionSpaceVertexEquiv K D).injective
  have h := curry_edge_face (uncurry (yonedaEquiv.symm e.edge.edge)) (1 : Fin 2)
  rw [curry_uncurry, Equiv.apply_symm_apply, e.edge.src_eq] at h
  exact h.symm

/-- Read the target diagram and oriented edge off a cylinder diagram. -/
def ofCylinder (F : LeftExtensionCylinder δ ⟶ D) (hF : LeftExtensionCylinder.sourceIn δ ≫ F = f) :
    LeftExtension δ f where
  target := LeftExtensionCylinder.targetIn δ ≫ F
  edge := SSet.Edge.ofTruncated ⟨yonedaEquiv (curry (LeftExtensionCylinder.prismIn δ ≫ F)), by
    change ((ihom K).obj D).δ (1 : Fin 2)
      (yonedaEquiv (curry (LeftExtensionCylinder.prismIn δ ≫ F))) = _
    rw [curry_edge_face]
    exact congrArg (functionSpaceVertexEquiv K D) ((Category.assoc _ _ _).symm.trans hF), by
    change ((ihom K).obj D).δ (0 : Fin 2)
      (yonedaEquiv (curry (LeftExtensionCylinder.prismIn δ ≫ F))) = _
    rw [curry_edge_face]
    congr 1
    change SSet.ι₁ ≫ LeftExtensionCylinder.prismIn δ ≫ F = _
    rw [LeftExtensionCylinder.timeOne_prismIn_assoc]⟩

@[simp]
theorem ofCylinder_target (F : LeftExtensionCylinder δ ⟶ D)
    (hF : LeftExtensionCylinder.sourceIn δ ≫ F = f) :
    (ofCylinder F hF).target = LeftExtensionCylinder.targetIn δ ≫ F := by simp [ofCylinder]

theorem ofCylinder_edge (F : LeftExtensionCylinder δ ⟶ D)
    (hF : LeftExtensionCylinder.sourceIn δ ≫ F = f) :
    (ofCylinder F hF).edge.edge = yonedaEquiv (curry (LeftExtensionCylinder.prismIn δ ≫ F)) := by
  simp [ofCylinder]

private theorem ext_data {e e' : LeftExtension δ f} (ht : e.target = e'.target)
    (he : e.edge.edge = e'.edge.edge) : e = e' := by
  obtain ⟨g, a⟩ := e
  obtain ⟨g', a'⟩ := e'
  change g = g' at ht
  subst g'
  congr 1
  exact SSet.Edge.ext he

/-- The two presentations of a left extension agree, with a strict source
restriction and the same target diagram. -/
def cylinderEquiv : LeftExtension δ f ≃
    {F : LeftExtensionCylinder δ ⟶ D // LeftExtensionCylinder.sourceIn δ ≫ F = f} where
  toFun e := ⟨e.toCylinder, e.sourceIn_toCylinder⟩
  invFun F := ofCylinder F.val F.property
  left_inv e := by
    apply ext_data
    · rw [ofCylinder_target, targetIn_toCylinder]
    · rw [ofCylinder_edge, prismIn_toCylinder, curry_uncurry, Equiv.apply_symm_apply]
  right_inv F := by
    apply Subtype.ext
    apply (LeftExtensionCylinder.isPushout δ).hom_ext
    · rw [prismIn_toCylinder, ofCylinder_edge, Equiv.symm_apply_apply, uncurry_curry]
    · rw [targetIn_toCylinder, ofCylinder_target]

theorem cylinderEquiv_apply_val (e : LeftExtension δ f) : (cylinderEquiv e).val = e.toCylinder := by
  simp [cylinderEquiv]

theorem cylinderEquiv_symm_target
    (F : {F : LeftExtensionCylinder δ ⟶ D // LeftExtensionCylinder.sourceIn δ ≫ F = f}) :
    (cylinderEquiv.symm F).target = LeftExtensionCylinder.targetIn δ ≫ F.val := by
  simp [cylinderEquiv]

end LeftExtension

end

end HigherToposTheory
