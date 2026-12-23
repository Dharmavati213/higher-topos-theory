module

import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter3.MarkedPrisms
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import LeanFormalizations.Quasicategories.FinalObjects
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# The canonical comparison of two left adjoints of a composite

Let `I = Δ[1]` and `P = Δ[0]`. The collapse `I ⟶ P` is left adjoint to the last vertex
`P ⟶ I`, with the explicit unit `unit` which moves the vertex `0` along the edge `0 ⟶ 1`.
A second left adjoint of `last ≫ 𝟙 I` is the composite `𝟙 I ≫ collapse` of the identity
adjunction of `I` with the adjunction of the final vertex `1`
(`isQuasicategoryLeftAdjoint_const_of_isFinal`), whose units are only known to exist. The
composite unit `θ` is their composite in `ho Fun(I, I)`
(`AdjunctionUnitTransformation.IsUnit.exists_natTransHom_comp`). Transporting `θ` along
`last ≫ 𝟙 I = last`, the canonical comparison of the two left adjoints is the unique morphism
`φ : collapse ⟶ 𝟙 I ≫ collapse` of `ho Fun(I, P)` with `unit ≫ last ∘ φ = θ`, and it is an
isomorphism.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.AdjunctionUnitComparisonExamples

private abbrev I := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private instance : P.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 0
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private abbrev collapse : I ⟶ P := stdSimplex.isTerminalObj₀.from I
private abbrev last : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)

/-- The unit of the walking arrow's collapse sends the initial vertex along its forward edge. -/
private def unit : AdjunctionUnitTransformation collapse last where
  h := HornPrism.retraction MarkedSSet.maxFold
  h₀ := by
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change max (x j) 0 = x j
    exact max_eq_left (Fin.zero_le _)
  h₁ := by
    rw [SSet.comp_const]
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change max (x j) 1 = 1
    exact max_eq_right (Fin.le_last _)
  rel := ((SSet.Subcomplex.isInitialBot (X := I)).isInitialObj (tensorRight I)).hom_ext _ _

private def terminalOppositeMappingSpace {n : ℕ} (x y : (Δ[n] : SSet.{0}).op _⦋0⦌)
    (h : stdSimplex.obj₀Equiv ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) y)) :
    IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  let a := (stdSimplex.opIso.{0} ⦋n⦌).hom
  let sq : IsPullback a a (𝟙 _) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  let pb := isPullback_rightMappingSpaceMap sq x y
  have hIso : IsIso (rightMappingSpaceMapTo (𝟙 (Δ[n] : SSet.{0}))
      (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) x) sq.w.symm)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) y) sq.w.symm)) := by
    rw [rightMappingSpaceMapTo, rightMappingSpaceMap_id, Category.id_comp]
    infer_instance
  letI := pb.isIso_fst_of_isIso
  have ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y)) := by
    simpa only [a, Equiv.symm_apply_apply] using isTerminal_rightMappingSpace_stdSimplex.{0} h
  exact ht.ofIso (asIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap a x y)).symm

private theorem unit_isUnit : unit.IsUnit := by
  intro x y
  let a := unit.mappingSpaceComparison x y
  have hs : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm y : P.op _⦋0⦌) (opObjEquiv.symm ((collapse).app (op ⦋0⦌) x))) :=
    terminalOppositeMappingSpace _ _ (by exact le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  have ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm (last.app (op ⦋0⦌) y) : I.op _⦋0⦌) (opObjEquiv.symm x)) :=
    terminalOppositeMappingSpace _ _ (by
      change (0 : Fin 2) ≤ _
      exact Fin.zero_le _)
  have ha : IsIso a := by
    rw [show a = (hs.uniqueUpToIso ht).hom from ht.hom_ext _ _]
    infer_instance
  exact toKanHomotopyCategory.map_isIso a

/-- **The canonical comparison of two left adjoints of a composite.** The explicit unit of
`collapse ⊣ last` and the composite of a unit of the identity adjunction of `I` with a unit of
`collapse ⊣ last` give two units for the right adjoint `last`. The canonical comparison of their
left adjoints `collapse` and `𝟙 I ≫ collapse` is unique and invertible in `ho Fun(I, P)`. -/
example :
    ∃ (ε : AdjunctionUnitTransformation (𝟙 I) (𝟙 I))
      (η : AdjunctionUnitTransformation collapse last)
      (θ : AdjunctionUnitTransformation (𝟙 I ≫ collapse) (last ≫ 𝟙 I)),
      ε.IsUnit ∧ η.IsUnit ∧ θ.IsUnit ∧
      natTransHom ε ≫ natTransHom (η.whiskered (𝟙 I) (𝟙 I)) = natTransHom θ ∧
      ∃ φ : functorHomotopyObj collapse ⟶ functorHomotopyObj (𝟙 I ≫ collapse), IsIso φ ∧
        natTransHom unit ≫ natTransWhiskerRight last rfl rfl φ =
          natTransHom (θ.ofEqRight (Category.comp_id last)) ∧
        ∀ ψ : functorHomotopyObj collapse ⟶ functorHomotopyObj (𝟙 I ≫ collapse),
          natTransHom unit ≫ natTransWhiskerRight last rfl rfl ψ =
            natTransHom (θ.ofEqRight (Category.comp_id last)) → ψ = φ := by
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (𝟙 I) (𝟙 I)).1
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl I))
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation collapse last).1
    (isQuasicategoryLeftAdjoint_const_of_isFinal isFinal_stdSimplexOne_one)
  obtain ⟨θ, hθ, hcomp⟩ := hε.exists_natTransHom_comp hη
  have hθ' := hθ.ofEqRight (Category.comp_id last)
  obtain ⟨φ, hφ, huniq⟩ := unit_isUnit.existsUnique_comparison (θ.ofEqRight (Category.comp_id last))
  exact ⟨ε, η, θ, hε, hη, hθ, hcomp, φ, unit_isUnit.isIso_comparison hθ' hφ, hφ, huniq⟩

end HigherToposTheory.AdjunctionUnitComparisonExamples
