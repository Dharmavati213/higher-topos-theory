import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace LeftMappingSpaceFullFaithfulnessExamples

noncomputable section

private abbrev C := Codiscrete (ULift.{u} Bool)
private abbrev D := Codiscrete (Option (ULift.{u} Bool))

private def inclusion : nerve C.{u} ⟶ nerve D.{u} :=
  nerveMap (Codiscrete.functorOfFun some)

private theorem inclusion_fullyFaithful : SimplicialMap.IsFullyFaithful inclusion.{u} := by
  let p := stdSimplex.isTerminalObj₀.from (nerve D.{u})
  have hp : SimplicialMap.IsCategoricalEquivalence p :=
    (isCategoricalEquivalence_nerve_of_unique (Codiscrete.mk none)).1
  have hcomp : SimplicialMap.IsCategoricalEquivalence (inclusion.{u} ≫ p) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (inclusion.{u} ≫ p)
      (stdSimplex.isTerminalObj₀.from (nerve C.{u}))]
    exact (isCategoricalEquivalence_nerve_of_unique (Codiscrete.mk (ULift.up false))).1
  exact ((SimplicialMap.isGeometricEquivalence_iff _).1 (hp.of_postcomp hcomp)).1

-- The proper inclusion sends the mapping space between the two distinct Bool objects
-- to the mapping space between their images under some.
example : HasSimplicialHomotopyInverse (leftMappingSpacePostcomp inclusion.{u}
    (nerveEquiv.symm (Codiscrete.mk (ULift.up false)))
    (nerveEquiv.symm (Codiscrete.mk (ULift.up true)))) :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    inclusion).1 inclusion_fullyFaithful _ _

private abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
private abbrev one : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev zero : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

-- Both vertices have the same image. A homotopy inverse for this ordered pair
-- would send the target identity to an edge from 1 to 0 in the walking arrow.
example : ¬ HasSimplicialHomotopyInverse (leftMappingSpacePostcomp collapse.{u} one zero) := by
  rintro ⟨k, -, -⟩
  let a := collapse.{u}.app (op ⦋0⦌) one
  let b := collapse.{u}.app (op ⦋0⦌) zero
  have hab : a = b := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  let idPoint : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace a b :=
    (leftMappingSpaceHomEquiv Δ[0] a b).symm ⟨SSet.const a, SSet.comp_const _ _, by
      rw [SSet.comp_const, hab]⟩
  let extension := leftMappingSpaceHomEquiv Δ[0] one zero (idPoint ≫ k)
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let f := e.inv ≫ extension.val
  have source : stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const one := by
    dsimp only [f, e]
    rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
    exact extension.property.1
  have target : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const zero := by
    dsimp only [f, e]
    rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
    exact extension.property.2
  let edge : Edge one zero := ⟨yonedaEquiv f, by
    change (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv f) = one
    rw [← stdSimplex.yonedaEquiv_δ_comp, source, SSet.yonedaEquiv_const], by
    change (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv f) = zero
    rw [← stdSimplex.yonedaEquiv_δ_comp, target, SSet.yonedaEquiv_const]⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    (le_of_hom_homotopyCategory_stdSimplex (SSet.HomotopyCategory.homMk edge))

end

end LeftMappingSpaceFullFaithfulnessExamples
