module

import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CovariantMappingSimplexExamples

open MarkedSSet
open LeanFormalizations.Quasicategories
  (IsCovariantMappingSimplexQuasiEquivalence cocartesianFibrations_of_isPullback
    cocartesianFibrations_of_isTerminal isCocartesianEdge_of_isPullback isCocartesianEdge_const)

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev p : I.{u} ⨯ I.{u} ⟶ I.{u} := prod.snd

private theorem projectionCocartesian : IsCocartesianFibration p.{u} :=
  (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_of_isPullback (IsPullback.of_hasBinaryProduct' I.{u} I.{u})
      (cocartesianFibrations_of_isTerminal (terminal.from I.{u}) terminalIsTerminal))

private def family : flat.obj I.{u} ⊗ sharp.obj I.{u} ⟶ naturalCocartesian p projectionCocartesian where
  hom := prod.lift (fst I I) (snd I I)
  map_mem {e} he := by
    obtain ⟨hf, _⟩ := he
    obtain ⟨x, hx⟩ := hf
    have h : SSet.const x = e ≫ fst I I := hx
    change IsCocartesianEdge p (e ≫ prod.lift (fst I I) (snd I I))
    apply (isCocartesianEdge_iff_shared _ _).2
    let e' : (Δ[1] : SSet.{u}) ⟶ I.{u} ⊗ I.{u} := e
    exact isCocartesianEdge_of_isPullback (IsPullback.of_hasBinaryProduct' I.{u} I.{u})
      (e' ≫ prod.lift (fst I I) (snd I I)) (by
        have h' : SSet.const x = e' ≫ fst I I := h
        rw [Category.assoc, prod.lift_fst, ← h']
        let : (⊤_ SSet.{u}).Quasicategory := by
          constructor
          intro n i f _ _
          exact ⟨terminal.from _, terminal.hom_ext _ _⟩
        let : InnerFibration (terminal.from I.{u}) :=
          (quasicategory_iff_innerFibration I.{u}).1 inferInstance
        exact isCocartesianEdge_const _ x)

private def vertical (x : I.{u} _⦋0⦌) : I.{u} ⟶ I.{u} ⊗ I.{u} :=
  lift (SSet.const x) (𝟙 I.{u})

private abbrev leftVertex : I.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev rightVertex : I.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

-- The family projects along the walking arrow and varies in its parameter.
-- Its two vertical tracks survive with the specified distinct fiber coordinates.
example :
    ∃ (D : Fin 2 ⥤ SSet.{u}) (a : I.{u} ⟶ D.obj 0)
      (f : markedCovariantMappingSimplex D ⟶ naturalCocartesian p projectionCocartesian),
      IsCovariantMappingSimplexQuasiEquivalence D p f.hom ∧
      let z : I.{u} ⊗ I.{u} ⟶ I.{u} ⨯ I.{u} :=
        ((flat.map a ▷ sharp.obj I) ≫ markedCovariantMappingSimplexInitialProductMap D ≫ f).hom
      vertical leftVertex ≫ z ≫ p = 𝟙 _ ∧
      vertical rightVertex ≫ z ≫ p = 𝟙 _ ∧
      vertical leftVertex ≫ z ≫ prod.fst = SSet.const leftVertex ∧
      vertical rightVertex ≫ z ≫ prod.fst = SSet.const rightVertex ∧
      vertical leftVertex ≫ z ≫ prod.fst ≠ vertical rightVertex ≫ z ≫ prod.fst := by
  have hs : family.{u} ≫ naturalCocartesianHom p projectionCocartesian = snd _ _ :=
    MarkedSSet.hom_ext (prod.lift_snd _ _)
  obtain ⟨D, a, f, _, hQ, ha, _, _⟩ :=
    exists_covariantMappingSimplexApproximation projectionCocartesian family hs
  refine ⟨D, a, f, hQ, ?_⟩
  intro z
  have hz : z = prod.lift (fst I.{u} I.{u}) (snd I.{u} I.{u}) := congrArg Hom.hom ha
  rw [hz, prod.lift_snd, prod.lift_fst]
  refine ⟨lift_snd _ _, lift_snd _ _, lift_fst _ _, lift_fst _ _, ?_⟩
  rw [vertical, lift_fst, vertical, lift_fst]
  intro h
  have h' : leftVertex.{u} = rightVertex.{u} :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) leftVertex.{u}
  exact (show (0 : Fin 2) ≠ 1 by decide) (stdSimplex.obj₀Equiv.symm.injective h')

end

end HigherToposTheory.CovariantMappingSimplexExamples
