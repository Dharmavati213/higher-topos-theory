module

import HigherToposTheory.Chapter1.HigherHornTrivialKan
import LeanFormalizations.Quasicategories.Isofibrations

/-!
The automorphism of the walking isomorphism interchanges two distinct vertices.
The higher-horn criterion recovers its trivial Kan fibration property.
-/

open CategoryTheory Opposite SSet MorphismProperty HigherToposTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherHornTrivialKanExample

private def swapFunctor : WalkingIso.{0} ⥤ WalkingIso.{0} :=
  WalkingIso.fromIso WalkingIso.iso.symm

private def swap : coherentIso.{0} ⟶ coherentIso.{0} := nerveMap swapFunctor

private theorem swap_comp_swap : swap ≫ swap = 𝟙 _ := by
  have h : swapFunctor ⋙ swapFunctor = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    induction x <;> rfl
  change nerveFunctor.map (swapFunctor.toCatHom ≫ swapFunctor.toCatHom) = 𝟙 _
  have hh : swapFunctor.toCatHom ≫ swapFunctor.toCatHom = 𝟙 (Cat.of WalkingIso.{0}) :=
    Cat.Hom.ext h
  rw [hh, CategoryTheory.Functor.map_id]

private instance : IsIso swap := ⟨swap, swap_comp_swap, swap_comp_swap⟩

example : swap.app (op ⦋0⦌) coherentIso.x₀ = coherentIso.x₁ ∧
    coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧ trivialKanFibrations swap := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have := congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ x.obj 0) h
    exact Bool.noConfusion (congrArg WalkingIso.equivBool this)
  · let : coherentIso.{0}.KanComplex := (modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
    apply trivialKanFibrations_of_bijective_vertices_of_higher_horn_lifts swap
    · exact (CategoryTheory.isIso_iff_bijective _).1 inferInstance
    · intro n i
      exact (modelCategoryQuillen.J.rlp.of_isIso swap) _
        (modelCategoryQuillen.horn_ι_mem_J (n + 2) i)
    · exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance

end HigherHornTrivialKanExample
