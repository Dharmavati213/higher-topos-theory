module

import HigherToposTheory.Chapter3.MarkingEquivalenceEdges
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet Simplicial
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.MarkedSSet

noncomputable section

private abbrev J := coherentIso.{0}
private abbrev B : SSet.{0} := Δ[1]
private abbrev F := J ⊗ J
private abbrev b : (Δ[0] : SSet.{0}) ⟶ B := stdSimplex.δ 1

private instance : F.KanComplex := by
  have h : Fibration (terminal.from J) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ i hi ↦ coherentIso.rlp_terminal_from i
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))
  let : Fibration (fst J J) := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct J J)
        terminalIsTerminal).flip ((SSet.modelCategoryQuillen.fibration_iff _).1 h))
  exact isFibrant_of_fibration (fst J J)

private abbrev p : F ⊗ B ⟶ B := snd F B

private theorem projectionSquare :
    IsPullback (fst F B) p (stdSimplex.isTerminalObj₀.from F)
      (stdSimplex.isTerminalObj₀.from B) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct F B)
    stdSimplex.isTerminalObj₀

private theorem hp : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback projectionSquare (isCartesianFibration_toPoint F)

private abbrev forward : (Δ[1] : SSet.{0}) ⟶ J := yonedaEquiv.symm coherentIso.hom.edge
private abbrev X := MarkedSSetOver.mk (flat.obj J) (stdSimplex.isTerminalObj₀.from J ≫ b)
private abbrev Y := MarkedSSetOver.mk (natural p hp) p

private def family : sharp.obj J ⊗ flat.obj J ⟶ natural p hp where
  hom := lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F ≫ b)
  map_mem {g} _ := by
    let g' : (Δ[1] : SSet.{0}) ⟶ F := g
    change IsCartesianEdge p (g' ≫ lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F ≫ b))
    apply isCartesianEdge_of_isPullback projectionSquare
    rw [Category.assoc, lift_fst, Category.comp_id]
    apply (isCartesianEdge_iff_shared _ _).2
    have : InnerFibration (stdSimplex.isTerminalObj₀.from F) :=
      (isCartesianFibration_toPoint F).innerFibration
    apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
    apply (edge_mem_equivalenceCore_iff).1
    exact range_le_equivalenceCore_of_kanComplex (𝟙 F) _ ⟨yonedaEquiv g', rfl⟩

private def familyOver : J ⟶ (sharpMapOver X Y : SSet.{0}) :=
  (sharpMapOverEquiv J X Y).symm ⟨family, hom_ext (by
    change lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F ≫ b) ≫ p =
      snd J J ≫ stdSimplex.isTerminalObj₀.from J ≫ b
    rw [lift_snd, ← Category.assoc]
    congr 1)⟩

private def comparison := sharpMapOverIso_markEdgeOverVertex hp b forward
  ⟨coherentIso.invStructHom.ofEq ((Equiv.apply_symm_apply yonedaEquiv _).symm)⟩

-- The family retains both coordinates of the mixed edge in the fiber over the chosen vertex.
example : lift forward forward ≫ family.hom ≫ fst F B = lift forward forward := by
  let g : (Δ[1] : SSet.{0}) ⟶ F := lift forward forward
  change g ≫ lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F ≫ b) ≫ fst F B = g
  rw [lift_fst, Category.comp_id]

-- The family extends uniquely to the new marking on its source.
example : ∃! g, g ≫ comparison.hom = familyOver := by
  refine ⟨familyOver ≫ comparison.inv, by simp, ?_⟩
  intro g hg
  rw [← hg, Category.assoc, comparison.hom_inv_id, Category.comp_id]

end

end HigherToposTheory.MarkedSSet
