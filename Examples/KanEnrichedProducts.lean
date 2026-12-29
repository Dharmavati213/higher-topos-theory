module

import HigherToposTheory.Chapter5.KanEnrichedProducts
import HigherToposTheory.Chapter4.QuillenTheoremA

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty SSet HigherToposTheory
open scoped Simplicial

namespace KanEnrichedProductsExamples

noncomputable section

private abbrev source : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj PUnit)
private abbrev factors (_ : Bool) : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)

private def select (i : Bool) : source ⟶ factors i :=
  ObjectProperty.homMk (SSet.const i)

private def component (i : Bool) : (𝟙_ SSet.{0}) ⟶ (source ⟶[SSet.{0}] factors i) :=
  eHomEquiv SSet.{0} (select i)

-- The two components of the lift select different points of the discrete Boolean space.
example : component false ≠ component true := by
  intro h
  have he := (eHomEquiv SSet.{0}).injective h
  have hb : false = true :=
    congrArg (fun f : source ⟶ factors false ↦ f.hom.app (op ⦋0⦌) PUnit.unit) he
  exact Bool.false_ne_true hb

example (i : Bool) :
    (Pi.lift component ≫ (KanCat.productHomIso source factors).inv) ≫
      eHomWhiskerLeft SSet.{0} source (KanCat.productProjection factors i) = component i :=
  KanCat.productHom_lift_projection source factors component i

private abbrev interval := coherentIso.{0}
private abbrev point := (Δ[0] : SSet.{0})
private def collapse : interval ⟶ point := stdSimplex.isTerminalObj₀.from _

private theorem intervalKan : interval.KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)

private theorem collapse_weak : simplicialGeometricWeakEquivalences collapse := by
  let := intervalKan
  exact (isWeaklyContractible_iff_shared _).2
    ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).2
      coherentIso.rlp_terminal_from)

-- Collapse each of the two actual coherent intervals to a point.
example : simplicialGeometricWeakEquivalences
    (Limits.Pi.map (fun _ : Bool ↦ collapse)) :=
  simplicialGeometricWeakEquivalences_piMap_of_kan
    (fun _ ↦ intervalKan) (fun _ ↦ LeanFormalizations.Quasicategories.kanComplex_standardPoint)
    (fun _ : Bool ↦ collapse) (fun _ ↦ collapse_weak)

end

end KanEnrichedProductsExamples
