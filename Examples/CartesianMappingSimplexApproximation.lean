module

import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianMappingSimplexExamples

open MarkedSSet

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev p : I.{u} ⨯ I.{u} ⟶ I.{u} := prod.snd

private theorem terminalCartesian : IsCartesianFibration (terminal.from I.{u}) := by
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  have he : stdSimplex.isTerminalObj₀.from I.{u} ≫ e.hom = terminal.from I.{u} :=
    terminalIsTerminal.hom_ext _ _
  rw [← he]
  exact isCartesianFibration_comp (MarkedSSet.isCartesianFibration_toPoint I.{u})
    (isCartesianFibration_of_isIso e.hom)

private theorem projectionCartesian : IsCartesianFibration p.{u} :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasBinaryProduct' I.{u} I.{u}) terminalCartesian

private def family : flat.obj I.{u} ⊗ sharp.obj I.{u} ⟶ natural p projectionCartesian where
  hom := prod.lift (fst I I) (snd I I)
  map_mem {e} he := by
    obtain ⟨x, hx⟩ := he.1
    let e' : (Δ[1] : SSet.{u}) ⟶ I.{u} ⊗ I.{u} := e
    change SSet.const x = e' ≫ fst I I at hx
    change IsCartesianEdge p (e' ≫ prod.lift (fst I I) (snd I I))
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasBinaryProduct' I.{u} I.{u})
    rw [Category.assoc, prod.lift_fst, ← hx]
    exact terminalCartesian.isCartesianEdge_const _

private def vertical (x : I.{u} _⦋0⦌) : I.{u} ⟶ I.{u} ⊗ I.{u} :=
  lift (SSet.const x) (𝟙 I.{u})

private abbrev leftVertex : I.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev rightVertex : I.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)

-- Both vertical tracks project along the whole base arrow. They retain
-- different first-coordinate vertices through the actual final product.
example :
    ∃ (D : (Fin 2)ᵒᵖ ⥤ SSet.{u}) (a : I.{u} ⟶ D.obj (op (Fin.last 1)))
      (f : markedCartesianMappingSimplex D ⟶ natural p projectionCartesian),
      IsCartesianMappingSimplexQuasiEquivalence D p f.hom ∧
      let z : I.{u} ⊗ I.{u} ⟶ I.{u} ⨯ I.{u} :=
        ((flat.map a ▷ sharp.obj I) ≫ markedCartesianMappingSimplexFinalProductMap D ≫ f).hom
      vertical leftVertex ≫ z ≫ p = 𝟙 _ ∧
      vertical rightVertex ≫ z ≫ p = 𝟙 _ ∧
      vertical leftVertex ≫ z ≫ prod.fst = SSet.const leftVertex ∧
      vertical rightVertex ≫ z ≫ prod.fst = SSet.const rightVertex ∧
      vertical leftVertex ≫ z ≫ prod.fst ≠ vertical rightVertex ≫ z ≫ prod.fst := by
  have hs : family.{u} ≫ naturalHom p projectionCartesian = snd _ _ :=
    MarkedSSet.hom_ext (prod.lift_snd _ _)
  obtain ⟨D, a, f, _, hQ, ha⟩ :=
    exists_cartesianMappingSimplexApproximation projectionCartesian family hs
  refine ⟨D, a, f, hQ, ?_⟩
  intro z
  have hz : z = prod.lift (fst I.{u} I.{u}) (snd I.{u} I.{u}) := congrArg Hom.hom ha
  rw [hz, prod.lift_snd, prod.lift_fst]
  refine ⟨lift_snd _ _, lift_snd _ _, lift_fst _ _, lift_fst _ _, ?_⟩
  rw [vertical, lift_fst, vertical, lift_fst]
  intro h
  have h' : leftVertex.{u} = rightVertex.{u} :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) leftVertex.{u}
  exact (show (0 : Fin 2) ≠ 1 by decide) (SSet.stdSimplex.obj₀Equiv.symm.injective h')

end

end HigherToposTheory.CartesianMappingSimplexExamples
