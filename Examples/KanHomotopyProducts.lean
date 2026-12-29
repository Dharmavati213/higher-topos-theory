module

import HigherToposTheory.Chapter5.KanHomotopyProducts
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace KanHomotopyProductsExamples

private def point : KanHomotopyCategory.{0} :=
  ⟨Δ[0], kanComplex_standardPoint⟩

private def walkingIso : KanHomotopyCategory.{0} := ⟨coherentIso, by
  apply (isFibrant_iff _).2
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)⟩

private def factors : Fin 2 → KanHomotopyCategory.{0} := fun _ ↦ walkingIso

private theorem vertexClasses_eq :
    classOf (X := point) (Y := walkingIso) (SSet.const coherentIso.x₀) =
    classOf (X := point) (Y := walkingIso) (SSet.const coherentIso.x₁) := by
  apply (classOf_eq_iff_homotopy _ _).2
  obtain ⟨H, h₀, h₁, -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    coherentIso.rlp_terminal_from (f := SSet.const coherentIso.x₀) (g := SSet.const coherentIso.x₁)
    (b := terminal.from point.obj) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  exact ⟨homotopyOfCoherentCylinder H h₀ h₁⟩

private noncomputable def diagonal (v : coherentIso.{0} _⦋0⦌) :
    point.obj ⟶ (kanHomotopyProduct factors).obj :=
  Pi.lift (f := fun i ↦ (factors i).obj) (fun _ ↦ SSet.const v)

-- The two diagonal vertices are homotopic in each walking-isomorphism factor.
-- The product universal property makes their maps to the actual product equal as classes.
example :
    classOf (X := point) (Y := kanHomotopyProduct factors) (diagonal coherentIso.x₀) =
    classOf (X := point) (Y := kanHomotopyProduct factors) (diagonal coherentIso.x₁) := by
  apply (isLimit_kanHomotopyProduct factors).hom_ext
  rintro ⟨i⟩
  let A : Fin 2 → SSet.{0} := fun j ↦ (factors j).obj
  change classOf (X := point) (Y := walkingIso) (diagonal coherentIso.x₀ ≫ Pi.π A i) =
    classOf (X := point) (Y := walkingIso) (diagonal coherentIso.x₁ ≫ Pi.π A i)
  have h₀ : diagonal coherentIso.x₀ ≫ Pi.π A i = SSet.const coherentIso.x₀ :=
    Pi.lift_comp_π (f := A) (fun _ ↦ SSet.const coherentIso.x₀) i
  have h₁ : diagonal coherentIso.x₁ ≫ Pi.π A i = SSet.const coherentIso.x₁ :=
    Pi.lift_comp_π (f := A) (fun _ ↦ SSet.const coherentIso.x₁) i
  let homClass := classOf (X := point) (Y := walkingIso)
  exact (congrArg homClass h₀).trans (vertexClasses_eq.trans (congrArg homClass h₁).symm)

-- The product over an empty type receives a unique class from every Kan complex.
noncomputable example (T : KanHomotopyCategory.{0}) :
    Unique (T ⟶ kanHomotopyProduct (fun i : PEmpty ↦ nomatch i)) := by
  let X : PEmpty → KanHomotopyCategory.{0} := fun i ↦ nomatch i
  let h := isLimit_kanHomotopyProduct X
  refine ⟨⟨h.lift (Fan.mk T (fun i ↦ nomatch i))⟩, fun m ↦ h.hom_ext ?_⟩
  rintro ⟨i⟩
  exact i.elim

end KanHomotopyProductsExamples
