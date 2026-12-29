module

import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory LeanFormalizations.Quasicategories Limits SSet
open scoped Simplicial

namespace TruncationAssemblyAPIExamples

-- Collapsing the walking isomorphism to a point forgets which endpoint was
-- prescribed. The reflected extension recovers both original vertex values.
example : ∃ f : (Δ[1] : SSet.{0}) ⟶ coherentIso.{0},
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const coherentIso.x₀ ∧
    stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const coherentIso.x₁ := by
  let i := (boundary.{0} 1).ι
  let a := i ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge
  let q := terminal.from coherentIso.{0}
  let : (⊤_ SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hq : categoricalEquivalences q :=
    categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from
  obtain ⟨f, hf⟩ := (HigherToposTheory.exists_extension_iff_of_categoricalEquivalence i hq a).2
    ⟨terminal.from _, terminal.hom_ext _ _⟩
  refine ⟨f, ?_, ?_⟩
  · rw [← boundary.ι_ι, Category.assoc, hf]
    change boundary.ι (1 : Fin 2) ≫ i ≫ _ = _
    rw [boundary.ι_ι_assoc, Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [← boundary.ι_ι, Category.assoc, hf]
    change boundary.ι (0 : Fin 2) ≫ i ≫ _ = _
    rw [boundary.ι_ι_assoc, Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

end TruncationAssemblyAPIExamples
