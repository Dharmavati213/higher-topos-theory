module

import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter3.EnrichedModel.KanEnrichedWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
The image contains just one object of the walking isomorphism. The Hom
objects retain the two permutation labels of the one-object factor.
-/

open CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev Permutations := SingleObj (Equiv.Perm Bool)
private abbrev TwoCopies := WalkingIso.{0} × Permutations

private def inclusion : Permutations ⥤ TwoCopies :=
  ((Functor.const Permutations).obj WalkingIso.zero).prod' (𝟭 Permutations)

private abbrev source := discreteSimplicialCategory (Cat.of Permutations)
private abbrev target := discreteSimplicialCategory (Cat.of TwoCopies)

private abbrev indexFunctor : Cat.of Permutations ⟶ Cat.of TwoCopies :=
  Cat.Hom.ofFunctor inclusion

private abbrev F : source ⟶ target := discreteSimplicialMap indexFunctor

private abbrev star : Permutations := SingleObj.star (Equiv.Perm Bool)

example (x : source) : F.obj x ≠ (WalkingIso.one, x) := by
  intro h
  exact Bool.false_ne_true (congrArg (fun y : TwoCopies ↦ WalkingIso.equivBool y.1) h)

example : (F.map star star).app (op ⦋1⦌) (Equiv.swap false true) =
    (𝟙 WalkingIso.zero, Equiv.swap false true) := rfl

example : (F.map star star).app (op ⦋1⦌) (Equiv.swap false true) ≠
    (F.map star star).app (op ⦋1⦌) (𝟙 star) := by
  intro h
  exact (by decide : true ≠ false) (congrArg
    (fun a : inclusion.obj star ⟶ inclusion.obj star ↦ (show Equiv.Perm Bool from a.2) false) h)

private theorem homIso (x y : source) : IsIso (F.map x y) := by
  have appIso (n : SimplexCategoryᵒᵖ) : IsIso ((F.map x y).app n) := by
    apply (isIso_iff_bijective _).2
    exact ⟨fun _ _ h ↦ congrArg Prod.snd h,
      fun z ↦ ⟨z.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  let := appIso
  exact NatIso.isIso_of_isIso_app _

private def realizedEnd (x : TwoCopies) (a : x ⟶ x) :=
  realizedVertex (X := ((show target from x) ⟶[SSet.{0}] (show target from x))) a

private theorem reachesEachComponent : SimplicialFunctor.IsEssentiallySurjective F := by
  apply (SimplicialFunctor.isEssentiallySurjective_iff F).2
  intro y
  let e := Codiscrete.iso WalkingIso.zero (show TwoCopies from y).1
  let i : inclusion.obj (show TwoCopies from y).2 ≅ (show TwoCopies from y) :=
    ⟨(e.hom, 𝟙 _), (e.inv, 𝟙 _), Prod.ext e.hom_inv_id (Category.id_comp _),
      Prod.ext e.inv_hom_id (Category.id_comp _)⟩
  refine ⟨(show TwoCopies from y).2, i.hom, i.inv, ?_, ?_⟩
  · change Joined (realizedEnd _ (i.hom ≫ i.inv)) (realizedEnd _ (𝟙 _))
    rw [i.hom_inv_id]
  · change Joined (realizedEnd _ (i.inv ≫ i.hom)) (realizedEnd _ (𝟙 _))
    rw [i.inv_hom_id]

example : TopologicalCategory.IsGeometricEquivalence (cgRealizationEnrichedFunctor F) := by
  apply (EnrichedModel.enrichedWeakEquivalences_kan_iff_realization F).1
  apply (EnrichedModel.enrichedWeakEquivalences_kan_iff_geometric F).2
  apply (SimplicialFunctor.isGeometricEquivalence_iff F).2
  refine ⟨(SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory F).2 ?_, reachesEachComponent⟩
  intro x y
  let := homIso x y
  infer_instance

end

end HigherToposTheory.Examples
