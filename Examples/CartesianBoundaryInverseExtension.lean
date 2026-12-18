module

import HigherToposTheory.Chapter3.CartesianBoundaryInverseExtension
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped Simplicial

namespace CartesianBoundaryInverseExtensionExamples

noncomputable section

private abbrev base := (Δ[1] : SSet.{0})
private abbrev walk := coherentIso.{0}
private abbrev source := base ⊗ walk
private abbrev projection : source ⟶ base := fst _ _
private abbrev q : base ⟶ base := 𝟙 _
private abbrev sourceBoundary := (boundary 1).preimage (projection ≫ q)
private abbrev targetBoundary := (boundary 1).preimage q
private abbrev edge : base ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem projection_right : IsRightFibration (projection ≫ q) := by
  change IsRightFibration (projection ≫ 𝟙 base)
  rw [Category.comp_id]
  intro n i hi
  exact coherentIso.rlp_cylinder_fst base _ (monomorphisms.infer_property _)

private theorem boundaryProjection_equivalence :
    categoricalEquivalences (targetBoundary.fromPreimage projection) := by
  have h := (Subcomplex.isPullback_fromPreimage targetBoundary projection).flip
  apply categoricalEquivalence_of_rlp_monomorphisms
  exact (monomorphisms SSet.{0}).rlp.of_isPullback h (coherentIso.rlp_cylinder_fst base)

private def rBoundary : (targetBoundary : SSet.{0}) ⟶ source :=
  lift targetBoundary.ι (SSet.const coherentIso.x₀)

private abbrev firstCoord : (sourceBoundary : SSet.{0}) ⟶ base := sourceBoundary.ι ≫ projection
private abbrev secondCoord : (sourceBoundary : SSet.{0}) ⟶ walk := sourceBoundary.ι ≫ snd _ _

private def parameter : (sourceBoundary : SSet.{0}) ⊗ base ⟶ walk ⊗ walk :=
  lift (fst _ _ ≫ secondCoord) (snd _ _ ≫ edge)

private def HBoundary : (sourceBoundary : SSet.{0}) ⊗ base ⟶ source :=
  lift (fst _ _ ≫ firstCoord) (parameter ≫ coherentIso.sourceContraction)

private theorem parameter_zero : SSet.ι₀ ≫ parameter =
    secondCoord ≫ lift (𝟙 walk) (SSet.const coherentIso.x₀) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [parameter, Category.assoc]
  · simp only [parameter, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₀_snd_assoc,
      SSet.comp_const]
    calc
      _ = stdSimplex.isTerminalObj₀.from (sourceBoundary : SSet.{0}) ≫
          (stdSimplex.δ (1 : Fin 2) ≫ edge) := by
        rw [← Category.assoc, stdSimplex.δ_one_eq_const, SSet.comp_const]
      _ = _ := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem parameter_one : SSet.ι₁ ≫ parameter =
    secondCoord ≫ lift (𝟙 walk) (SSet.const coherentIso.x₁) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [parameter, Category.assoc]
  · simp only [parameter, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₁_snd_assoc,
      SSet.comp_const]
    calc
      _ = stdSimplex.isTerminalObj₀.from (sourceBoundary : SSet.{0}) ≫
          (stdSimplex.δ (0 : Fin 2) ≫ edge) := by
        rw [← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      _ = _ := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem HBoundary_zero : SSet.ι₀ ≫ HBoundary = targetBoundary.fromPreimage projection ≫ rBoundary := by
  let f₀ : (sourceBoundary : SSet.{0}) ⟶ targetBoundary := targetBoundary.fromPreimage projection
  have hf₀ : f₀ ≫ targetBoundary.ι = firstCoord := Subcomplex.fromPreimage_ι _ _
  change SSet.ι₀ ≫ HBoundary = f₀ ≫ rBoundary
  apply CartesianMonoidalCategory.hom_ext
  · have hr : rBoundary ≫ projection = targetBoundary.ι := CartesianMonoidalCategory.lift_fst _ _
    have hH : HBoundary ≫ projection = fst _ _ ≫ firstCoord := CartesianMonoidalCategory.lift_fst _ _
    rw [Category.assoc, hH, SSet.ι₀_fst_assoc, Category.assoc, hr]
    exact hf₀.symm
  · have hr : rBoundary ≫ snd base walk = SSet.const coherentIso.x₀ :=
      CartesianMonoidalCategory.lift_snd _ _
    have hH : HBoundary ≫ snd base walk = parameter ≫ coherentIso.sourceContraction :=
      CartesianMonoidalCategory.lift_snd _ _
    rw [Category.assoc, hH, Category.assoc f₀, hr,
      ← Category.assoc, parameter_zero, Category.assoc, coherentIso.sourceContraction_equations.1,
      SSet.comp_const, SSet.comp_const]

private theorem HBoundary_one : SSet.ι₁ ≫ HBoundary = sourceBoundary.ι := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [HBoundary]
  · simp only [HBoundary, Category.assoc, CartesianMonoidalCategory.lift_snd]
    rw [← Category.assoc, parameter_one, Category.assoc, coherentIso.sourceContraction_equations.2.1,
      Category.comp_id]

-- In the fiber over the first boundary vertex, this homotopy moves the second coherent vertex.
example : SSet.ι₀ ≫ HBoundary ≠ SSet.ι₁ ≫ HBoundary := by
  let a : (sourceBoundary : SSet.{0}) _⦋0⦌ :=
    ⟨(stdSimplex.obj₀Equiv.symm 0, coherentIso.x₁), by
      change (projection ≫ q).app _ _ ∈ (boundary 1).obj (Opposite.op ⦋0⦌)
      rw [SSet.boundary_obj_eq_univ 0 1 (by decide)]
      exact Set.mem_univ _⟩
  rw [HBoundary_zero, HBoundary_one]
  intro h
  have hval := congrArg (fun k : (sourceBoundary : SSet.{0}) ⟶ source ↦
    WalkingIso.equivBool ((k.app (Opposite.op ⦋0⦌) a).2.obj 0)) h
  exact Bool.false_ne_true hval

-- The actual inverse and homotopy extend the prescribed maps over both boundary fibers.
example : ∃ (r : base ⟶ source) (H : source ⊗ base ⟶ source),
    r ≫ projection = 𝟙 base ∧ H ≫ projection = fst _ _ ≫ projection ∧
    SSet.ι₀ ≫ H = projection ≫ r ∧ SSet.ι₁ ≫ H = 𝟙 source ∧
    targetBoundary.ι ≫ r = rBoundary ∧ (sourceBoundary.ι ▷ base) ≫ H = HBoundary ∧
    ∀ x : source _⦋0⦌, IsCartesianEdge (projection ≫ q) (lift (SSet.const x) (𝟙 _) ≫ H) := by
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 projection_right)
  have h := exists_cartesianInverseExtension_of_boundary (by decide : 0 < 1) q projection hCart.1
    (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst base))
    boundaryProjection_equivalence rBoundary HBoundary
    (by simp [rBoundary, q])
    (by simp [HBoundary, firstCoord, q])
    HBoundary_zero HBoundary_one (fun _ ↦ hCart.2 _)
  simpa only [q, Category.comp_id] using h

end

end CartesianBoundaryInverseExtensionExamples
