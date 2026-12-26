module

import HigherToposTheory.Chapter6.NToposGiraudShift
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
import HigherToposTheory.Chapter6.TruncatedLocalityTransport
import HigherToposTheory.Chapter7.InfinityToposPoints
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The category of sets in HTT Proposition 6.4.3.6

The nerve of `Type 0` gives a concrete example in the ambient universe `1` with `n = 1`.
Presentability comes from the ordinary category of sets. Universality of small colimits and
disjointness of coproducts use the comparison with the 0-truncated spaces.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace SetNToposSheafEquivalenceExamples

private theorem nerveTypePresentable : IsPresentableQuasicategory.{0, 1} (nerve (Type 0)) :=
  (isPresentableQuasicategory_nerve_largeCategory_iff_isLocallyPresentable _).2 inferInstance

private theorem nerveTypeUniversalColimitsAndDisjointCoproducts :
    HasSmallUniversalColimits.{1, 0} (nerve (Type 0)) ∧
      DisjointCoproductPullback.HasDisjointCoproducts (nerve (Type 0)) := by
  obtain ⟨f, hf⟩ := exists_categoricalEquivalences_truncatedObjects_zero_spaces_nerve_type.{0}
  obtain ⟨e, hfe, hef⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have he := (categoricalEquivalences_iff_exists_inverse e).2 ⟨f, hef, hfe⟩
  obtain ⟨hUniv, -, hLocal⟩ := htt6415_two_imp_four isInfinityTopos_spaces.{0} 1 he
  exact ⟨hUniv, NToposGiraud.hasDisjointCoproducts_of_isLocalMorphismClass (n := 1) (by decide) hUniv hLocal⟩

private def swapBool : (Bool : Type 0) ⟶ Bool :=
  TypeCat.ofHom Bool.not

private theorem boolSwap_ne_id :
    HomotopyCategory.homMk (nerve.edgeMk swapBool) ≠
      𝟙 (HomotopyCategory.mk (nerveVertex (Bool : Type 0))) := by
  intro h
  let compare : (nerve (Type 0)).HomotopyCategory ⥤ Type 0 :=
    SSet.Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
      (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
      (fun x ↦ by simpa using! nerve.homEquiv_id x)
      (fun triangle ↦ nerve.homEquiv_comp triangle)
  have heq := congrArg compare.map h
  change swapBool = 𝟙 (Bool : Type 0) at heq
  exact Bool.noConfusion (ConcreteCategory.congr_hom heq false)

end SetNToposSheafEquivalenceExamples
