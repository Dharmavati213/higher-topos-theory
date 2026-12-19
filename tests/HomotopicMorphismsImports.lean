module

import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
Narrow-import test for `HigherToposTheory.Chapter2.HomotopicMorphisms`.
Verifies that every public API for HTT Proposition 2.2.5.7 (equivalence of homotopic and
left-homotopic morphisms into an ∞-category) is accessible without importing the full Book root or
any internal modules.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

noncomputable section

section SignatureChecks

example {K C : SSet.{u}} [C.Quasicategory] (f g : K ⟶ C) :
    AreHomotopic f g ↔ AreLeftHomotopic f g :=
  areHomotopic_iff_areLeftHomotopic f g

example {K C : SSet.{u}} [C.Quasicategory] (f g : K ⟶ C) :
    AreHomotopic f g ↔
      π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv K C).symm f)) =
        π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv K C).symm g)) :=
  areHomotopic_iff_same_component_equivalenceCore f g

example {K C S : SSet.{u}} [C.Quasicategory] [S.KanComplex] (hS : IsWeaklyContractible S)
    {x y : S _⦋0⦌} (hxy : x ≠ y) (f g : K ⟶ C) :
    AreHomotopic f g ↔
      ∃ H : K ⊗ S ⟶ C,
        lift (𝟙 K) (SSet.const x) ≫ H = f ∧ lift (𝟙 K) (SSet.const y) ≫ H = g :=
  areHomotopic_iff_exists_contractibleKanCylinder_hom hS hxy f g

example {K C S : SSet.{u}} [C.Quasicategory] [S.KanComplex] (hS : IsWeaklyContractible S)
    {x y : S _⦋0⦌} (hxy : x ≠ y) (f g : K ⟶ C) :
    AreHomotopic f g ↔
      ∃ h : S ⟶ functorSimplicialSet K C,
        h.app (op ⦋0⦌) x = (functorSimplicialSetVertexEquiv K C).symm f ∧
        h.app (op ⦋0⦌) y = (functorSimplicialSetVertexEquiv K C).symm g :=
  areHomotopic_iff_exists_contractibleKan_hom hS hxy f g

example (K C : SSet.{u}) [C.Quasicategory] :
    Quotient (leftHomotopySetoid K C) ≃
      (hoFunctor ⋙ isomorphismClasses).obj (functorSimplicialSet K C) :=
  leftHomotopyClassesEquivIsoClasses K C

-- Reference check of all public declarations in `HomotopicMorphisms.lean`
example : True := by
  let _ := @functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv.{u}
  let _ := @AreHomotopic.{u}
  let _ := @areHomotopic_iff_functionSpaceIsoClass_eq.{u}
  let _ := @AreHomotopic.refl.{u}
  let _ := @AreHomotopic.symm.{u}
  let _ := @AreHomotopic.trans.{u}
  let _ := @AreHomotopic.comp_left.{u}
  let _ := @AreHomotopic.comp_right.{u}
  let _ := @areHomotopic_iff_exists_equivalenceEdge.{u}
  let _ := @vertex_mem_equivalenceCore.{u}
  let _ := @equivalenceCoreVertex.{u}
  let _ := @nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore.{u}
  let _ := @areHomotopic_iff_same_component_equivalenceCore.{u}
  let _ := @MappingCylinder.{u}
  let _ := @MappingCylinder.isCategoricalEquivalence_i₀.{u}
  let _ := @MappingCylinder.isCategoricalEquivalence_i₁.{u}
  let _ := @AreLeftHomotopic.{u}
  let _ := @areLeftHomotopic_iff_coprod_desc.{u}
  let _ := @trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex.{u}
  let _ := @trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible.{u}
  let _ := @mono_coprod_desc_const_endpoints.{u}
  let _ := @contractibleKanCylinder.{u}
  let _ := @coherentIso_kanComplex.{u}
  let _ := @coherentIso_isWeaklyContractible.{u}
  let _ := @coherentIso_x₀_ne_x₁.{u}
  let _ := @coherentIsoCylinder.{u}
  let _ := @areHomotopic_iff_areLeftHomotopic.{u}
  let _ := @areHomotopic_iff_exists_contractibleKanCylinder_hom.{u}
  let _ := @areHomotopic_iff_exists_contractibleKan_hom.{u}
  let _ := @equivalence_areLeftHomotopic.{u}
  let _ := @leftHomotopySetoid.{u}
  let _ := @AreLeftHomotopic.comp_left.{u}
  let _ := @AreLeftHomotopic.comp_right.{u}
  let _ := @leftHomotopyClassesEquivIsoClasses.{u}
  let _ := @leftHomotopyClassesEquivIsoClasses_mk.{u}
  let _ := @areLeftHomotopic_curry_iff.{u}
  let _ := @leftHomotopyClasses_curryEquiv.{u}
  let _ := @leftHomotopyClasses_curryEquiv_mk.{u}
  trivial

end SignatureChecks

end
