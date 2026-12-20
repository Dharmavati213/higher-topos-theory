module

import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SmithAccessibleArrowClasses
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory MorphismProperty HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheoryExamples

private abbrev hornInclusion := (horn.{0} 1 (0 : Fin 2)).ι

/-- The boundary and horn generators give all three accessible classes in the
Kan–Quillen model structure. The first horn inclusion belongs to the weak
equivalences and fails the fibration test against itself. -/
example :
    letI := kanQuillenModelCategory.{0}
    ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
      IsKappaAccessibleSubcategory (fun f : Arrow SSet.{0} ↦ fibrations SSet f.hom) κ ∧
      IsKappaAccessibleSubcategory (fun f : Arrow SSet.{0} ↦ trivialFibrations SSet f.hom) κ ∧
      IsKappaAccessibleSubcategory (fun f : Arrow SSet.{0} ↦ weakEquivalences SSet f.hom) κ ∧
      WeakEquivalence hornInclusion ∧ ¬ Fibration hornInclusion := by
  let := kanQuillenModelCategory.{0}
  let : IsLocallyPresentable.{0} SSet.{0} :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩
  let : IsSmall.{0} modelCategoryQuillen.I.{0} := isSmall_ofHoms _
  have hI : cofibrations SSet.{0} = weakSaturation.{0} modelCategoryQuillen.I := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, boundary_rlp_llp_eq_monomorphisms]
    rfl
  have hJ : trivialCofibrations SSet.{0} = weakSaturation.{0} modelCategoryQuillen.J := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← fibrations_llp]
    rfl
  obtain ⟨κ, hκ, hF, hTF, hW⟩ :=
    smith_accessible_arrowClasses modelCategoryQuillen.I modelCategoryQuillen.J hI hJ
  have hHorn := modelCategoryQuillen.horn_ι_mem_J 1 (0 : Fin 2)
  refine ⟨κ, hκ, hF, hTF, hW, (weakEquivalence_iff _).2 ?_, ?_⟩
  · exact trivialCofibrations_sub_weakEquivalences _ _ (hJ.symm ▸ le_weakSaturation _ _ hHorn)
  · intro hf
    let : HasLiftingProperty hornInclusion hornInclusion :=
      (modelCategoryQuillen.fibration_iff _).1 hf _ hHorn
    let sq : CommSq (𝟙 _) hornInclusion hornInclusion (𝟙 _) := ⟨by simp⟩
    let e : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let x := sq.lift.app (Opposite.op ⦋1⦌) e
    have hx := congrArg (fun f ↦ f.app (Opposite.op ⦋1⦌) e) sq.fac_right
    change x.val = e at hx
    have he : e ∈ (horn 1 (0 : Fin 2)).obj (Opposite.op ⦋1⦌) := hx ▸ x.property
    exact objEquiv_symm_notMem_horn_of_isIso 0 (𝟙 ⦋1⦌) he

end HigherToposTheoryExamples
