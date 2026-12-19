module

import HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms

open CategoryTheory Opposite SSet
open HigherToposTheory.CovariantMappingSimplexMixedHoms
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.CovariantMappingSimplexMixedHomExamples

open SimplicialComponents

noncomputable section

private abbrev diagram : Fin 2 ⥤ SSet.{0} := (Functor.const _).obj (Δ[1] : SSet.{0})
private abbrev x : (diagram.obj 0) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev y : (tail diagram) _⦋0⦌ :=
  (covariantMappingSimplexZeroIso ((tailCoface 0).toOrderHom.toFunctor ⋙ diagram)).inv.app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

-- The input is the lower vertex of the initial edge-fiber, and the target is
-- the upper vertex of the other edge-fiber. The mixed Hom crosses both directions.
example :
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge diagram x)
        ((covariantMappingSimplexMap diagram (tailCoface 0)).app (op ⦋0⦌) y)) := by
  let _ : IsIso (diagram.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
    change IsIso (𝟙 (Δ[1] : SSet.{0}))
    infer_instance
  exact markedInitialEdge_weakEquivalence_walkingArrow diagram x y

example : edgeVertex (markedInitialEdge diagram x) 1 ≠
    (covariantMappingSimplexMap diagram (tailCoface 0)).app (op ⦋0⦌) y := by
  rw [markedInitialEdge_target, y, covariantMappingSimplexZeroIso_inv_app]
  intro h
  have hh := (Sigma.mk.inj_iff.mp h).2
  have h10 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
    eq_of_heq hh
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h10)

end

end HigherToposTheory.CovariantMappingSimplexMixedHomExamples
