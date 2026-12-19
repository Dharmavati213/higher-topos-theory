module

import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
import HigherToposTheory.Chapter5.FilteredTopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts

open CategoryTheory MonoidalCategory
open HigherToposTheory TopologicalCategory
open scoped Topology

namespace FilteredTopologicalCategoriesExamples

noncomputable section

private abbrev arrows : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Fin 2), isWeakHausdorff_of_t2 _⟩

private def supComposition : arrows ⊗ arrows ⟶ arrows :=
  cgHom ⟨fun p ↦ (p.1 : Fin 2) ⊔ p.2,
    (continuous_of_discreteTopology (f := fun p : Fin 2 × Fin 2 ↦ p.1 ⊔ p.2)).comp
      ((cgContinuousMap (CartesianMonoidalCategory.fst arrows arrows)).continuous.prodMk
        (cgContinuousMap (CartesianMonoidalCategory.snd arrows arrows)).continuous)⟩

private theorem cgHom_ext {X Y : CompactlyGeneratedWeakHausdorff.{0}} {f g : X ⟶ Y}
    (h : ∀ x, cgContinuousMap f x = cgContinuousMap g x) : f = g := by
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  exact h

private def supCategory (objects : Type) : TopologicalCategory.{0, 0} where
  Obj := objects
  enrichment := {
    Hom := fun _ _ ↦ arrows
    id := fun _ ↦ cgHom (ContinuousMap.const _ ⊥)
    comp := fun _ _ _ ↦ supComposition
    id_comp := fun _ _ ↦ cgHom_ext fun a ↦ bot_sup_eq a
    comp_id := fun _ _ ↦ cgHom_ext fun a ↦ sup_bot_eq a
    assoc := fun _ _ _ _ ↦ cgHom_ext fun p ↦ sup_assoc p.1 p.2.1 p.2.2 }

private def pair := supCategory (Fin 2)

private abbrev zeroObj : pair := (0 : Fin 2)
private abbrev oneObj : pair := (1 : Fin 2)

-- The two parallel arrows remain distinct under bottom postcomposition,
-- while top postcomposition sends every sphere map to a constant.
example : pair.IsFiltered ∧
    postcomposeHomSpace zeroObj (y := oneObj) (z := zeroObj) (⊥ : Fin 2) (⊥ : Fin 2) ≠
      postcomposeHomSpace zeroObj (y := oneObj) (z := zeroObj) (⊥ : Fin 2) (⊤ : Fin 2) := by
  refine ⟨⟨fun _ _ ↦ ⟨zeroObj, fun _ ↦ ⟨(⊥ : Fin 2)⟩⟩, ?_⟩, ?_⟩
  · intro x y n a
    refine ⟨zeroObj, (⊤ : Fin 2), (⊤ : Fin 2), ?_⟩
    have eq : (postcomposeHomSpace x (y := y) (z := zeroObj) (⊤ : Fin 2)).comp a =
        ContinuousMap.const _ (⊤ : Fin 2) := by
      ext t
      exact sup_top_eq (show Fin 2 from a t)
    rw [eq]
    exact ContinuousMap.Homotopic.refl _
  · change (⊥ : Fin 2) ⊔ ⊥ ≠ ⊤ ⊔ ⊥
    decide

example : ¬ (supCategory Empty).IsFiltered := by
  intro h
  exact h.nonempty.elim Empty.elim

end

end FilteredTopologicalCategoriesExamples
