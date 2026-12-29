module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryLocal
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (boundaryFirstVertex rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.BoundaryExamples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Interval := (Δ[1] : SSet.{1})
private abbrev ParameterBoundary := (∂Δ[1] : SSet.{1})
private abbrev Total := Triangle ⊗ SSet.coherentIso
private abbrev projection : Total ⟶ Triangle := fst _ _

private def ends : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private abbrev i := (fullSubcategory Triangle ends).ι
private abbrev j := (SSet.boundary 1).ι
private abbrev base := 𝟙 Triangle

private abbrev edge : Interval ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private def family : Interval ⊗ Triangle ⟶ Total :=
  lift (snd _ _) (fst _ _ ≫ edge)

private abbrev boundaryFamily : ParameterBoundary ⊗ Triangle ⟶ Total := j ▷ Triangle ≫ family
private abbrev includedFamily : Interval ⊗ (fullSubcategory Triangle ends : SSet.{1}) ⟶ Total :=
  Interval ◁ i ≫ family

private theorem family_base : family ≫ projection = snd _ _ :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem boundary_base : boundaryFamily ≫ projection = snd _ _ ≫ base := by
  rw [Category.assoc, family_base, CartesianMonoidalCategory.whiskerRight_snd, Category.comp_id]

private theorem included_base : includedFamily ≫ projection = snd _ _ ≫ i ≫ base := by
  rw [Category.assoc, family_base, CartesianMonoidalCategory.whiskerLeft_snd, Category.comp_id]

private theorem family_agrees : j ▷ _ ≫ includedFamily = ParameterBoundary ◁ i ≫ boundaryFamily := by
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]

private theorem projection_lifts : (monomorphisms SSet.{1}).rlp projection :=
  SSet.coherentIso.rlp_cylinder_fst Triangle

private instance : SSet.InnerFibration projection :=
  ⟨fun _ _ k hk ↦ projection_lifts k (SSet.innerHornInclusions_le_monomorphisms k hk)⟩

private instance : Total.Quasicategory := SSet.quasicategory_of_innerFibration projection

private theorem first_parameter_pointwise :
    IsPointwiseRelativeLeftKanExtension ends
      (boundaryFamilyFirstVertex 0 (j ▷ _ ≫ includedFamily))
      projection base (boundaryFamilyFirstVertex 0 boundaryFamily) := by
  constructor
  · have h := congrArg (boundaryFamilyFirstVertex 0) family_agrees
    refine Eq.trans ?_ h.symm
    have hpre : i ≫ lift (SSet.const (boundaryFirstVertex 0)) (𝟙 Triangle) =
        lift (SSet.const (boundaryFirstVertex 0)) (𝟙 _) ≫ ParameterBoundary ◁ i := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
          Category.id_comp, Category.comp_id]
    rw [boundaryFamilyFirstVertex_eq, boundaryFamilyFirstVertex_eq, ← Category.assoc, hpre,
      Category.assoc]
  · rw [boundaryFamilyFirstVertex_eq, Category.assoc, boundary_base, ← Category.assoc,
      CartesianMonoidalCategory.lift_snd,
      Category.id_comp]
  · intro x
    let : Mono (simplicialJoinInl (commaLink ends x) (Δ[0] : SSet.{1})) :=
      LeanFormalizations.Quasicategories.mono_rightConeInclusion _
    exact (isRelativeColimitDiagram_iff_rlp _ _).2
      (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms _ _ _ projection_lifts)

private abbrev source := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev target := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev middle := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)

private theorem edge_source : edge.app (op ⦋0⦌) source = SSet.coherentIso.x₀ := by
  change (SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge).app _
    (SSet.stdSimplex.obj₀Equiv.symm 0) = _
  rw [← SSet.yonedaEquiv_const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 0),
    ← SSet.yonedaEquiv_comp, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.yonedaEquiv_δ_comp]
  simpa only [Equiv.apply_symm_apply] using SSet.coherentIso.hom.src_eq

private theorem edge_target : edge.app (op ⦋0⦌) target = SSet.coherentIso.x₁ := by
  change (SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge).app _
    (SSet.stdSimplex.obj₀Equiv.symm 1) = _
  rw [← SSet.yonedaEquiv_const (X := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm 1),
    ← SSet.yonedaEquiv_comp, ← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.yonedaEquiv_δ_comp]
  simpa only [Equiv.apply_symm_apply] using SSet.coherentIso.hom.tgt_eq

private def onEndpoint (v : Interval _⦋0⦌) : Triangle ⟶ Interval ⊗ Triangle :=
  lift (SSet.const v) (𝟙 Triangle)

private theorem onEndpoint_from_boundary (v : Interval _⦋0⦌) :
    ∃ k : Triangle ⟶ ParameterBoundary ⊗ Triangle, k ≫ j ▷ Triangle = onEndpoint v := by
  have hv : v ∈ (SSet.boundary 1).obj (op ⦋0⦌) := by
    rw [SSet.boundary_obj_eq_univ 0 1 (by decide)]
    trivial
  refine ⟨lift (SSet.const ⟨v, hv⟩) (𝟙 Triangle), ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, onEndpoint,
      CartesianMonoidalCategory.lift_fst]
    rfl
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.lift_snd, onEndpoint, CartesianMonoidalCategory.lift_snd]

private theorem onEndpoint_family (v : Interval _⦋0⦌) :
    onEndpoint v ≫ family ≫ snd _ _ = SSet.const (edge.app (op ⦋0⦌) v) := by
  unfold family onEndpoint
  rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]

-- The included diagram omits the middle vertex of the triangle. The extended
-- family takes distinct values at every vertex, including the omitted one,
-- on the two ends of the parameter.
example :
    ∃ F : Interval ⊗ Triangle ⟶ Total,
      j ▷ Triangle ≫ F = boundaryFamily ∧ Interval ◁ i ≫ F = includedFamily ∧
      F ≫ projection = snd _ _ ≫ base ∧
      onEndpoint source ≫ F ≫ snd _ _ = SSet.const SSet.coherentIso.x₀ ∧
      onEndpoint target ≫ F ≫ snd _ _ = SSet.const SSet.coherentIso.x₁ ∧
      onEndpoint source ≫ F ≠ onEndpoint target ≫ F := by
  obtain ⟨F, hFb, hFi, hFp⟩ := exists_boundaryFamilyExtension
    ends 0 projection base (fun _ _ k hk ↦ projection_lifts k hk.1)
    boundaryFamily boundary_base includedFamily included_base family_agrees
    first_parameter_pointwise
  have hparam (v : Interval _⦋0⦌) :
      onEndpoint v ≫ F = onEndpoint v ≫ family := by
    obtain ⟨k, hk⟩ := onEndpoint_from_boundary v
    rw [← hk, Category.assoc, Category.assoc, hFb]
  have hsrc : onEndpoint source ≫ F ≫ snd _ _ = SSet.const SSet.coherentIso.x₀ := by
    rw [← Category.assoc, hparam, Category.assoc, onEndpoint_family, edge_source]
  have htgt : onEndpoint target ≫ F ≫ snd _ _ = SSet.const SSet.coherentIso.x₁ := by
    rw [← Category.assoc, hparam, Category.assoc, onEndpoint_family, edge_target]
  refine ⟨F, hFb, hFi, hFp, hsrc, htgt, ?_⟩
  intro h
  have hlabels : (SSet.const SSet.coherentIso.x₀ : Triangle ⟶ SSet.coherentIso) =
      SSet.const SSet.coherentIso.x₁ := by
    rw [← hsrc, ← htgt, ← Category.assoc, h, Category.assoc]
  have hvertices : SSet.coherentIso.x₀ = SSet.coherentIso.x₁ :=
    congrArg (fun f : Triangle ⟶ SSet.coherentIso ↦ f.app (op ⦋0⦌) middle) hlabels
  exact Bool.false_ne_true (congrArg (fun v : SSet.coherentIso.{1} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) hvertices)

end

end HigherToposTheory.PointwiseKanExtension.BoundaryExamples
