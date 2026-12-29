module

import HigherToposTheory.Chapter5.FilteredTopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
There are two objects in universe 1, with discrete Boolean hom spaces in
universe 0 and conjunction as composition. Two parallel points between
distinct objects give different components. Filteredness supplies a common
postcomposition equalizing those components.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open scoped MonoidalCategory

namespace FilteredTopologicalHomotopyCategoryTests

noncomputable section

private abbrev CG := CompactlyGeneratedWeakHausdorff.{0}

private abbrev boolean : CG := ⟨CompactlyGenerated.of Bool, isWeakHausdorff_of_t2 Bool⟩

private def andHom : boolean ⊗ boolean ⟶ boolean := by
  refine cgHom ⟨fun p : Bool × Bool ↦ p.1 && p.2, ?_⟩
  exact continuous_le_dom (compactGeneration_refines _)
    (continuous_of_discreteTopology : Continuous (fun p : Bool × Bool ↦ p.1 && p.2))

private def T : TopologicalCategory.{0, 1} where
  Obj := ULift.{1} Bool
  enrichment :=
    { Hom := fun _ _ ↦ boolean
      id := fun _ ↦ cgHom (ContinuousMap.const _ true)
      comp := fun _ _ _ ↦ andHom
      id_comp := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact Bool.true_and f
      comp_id := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact Bool.and_true f
      assoc := by
        intro _ _ _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        exact Bool.and_assoc f.1 f.2.1 f.2.2 }

private abbrev start : T := ULift.up false
private abbrev finish : T := ULift.up true

private def f : homSpace (C := T) start finish := false
private def g : homSpace (C := T) start finish := true

private theorem filteredT : CategoryTheory.IsFiltered (HomotopyCategory T) :=
  (isFiltered_homotopyCategory_iff (C := T)).2 ⟨
    fun _ _ ↦ ⟨finish, ⟨fun _ ↦ true⟩⟩,
    fun x y a b ↦ ⟨finish, false, by
      let a' : Bool := a
      let b' : Bool := b
      change Joined (a' && false) (b' && false)
      simpa only [Bool.and_false] using (Joined.refl false)⟩⟩

example : start ≠ finish := fun h ↦ Bool.false_ne_true (congrArg ULift.down h)

example : classOf f ≠ classOf g ∧
    ∃ (z : HomotopyCategory T) (h : toHo finish ⟶ z), classOf f ≫ h = classOf g ≫ h := by
  constructor
  · intro h
    obtain ⟨p⟩ := (classOf_eq_iff f g).1 h
    let q : Path false true := p
    have hPath := (isPreconnected_range q.continuous).subsingleton
      (Set.mem_range_self 0) (Set.mem_range_self 1)
    exact Bool.false_ne_true (q.source.symm.trans (hPath.trans q.target))
  · let := filteredT
    exact IsFilteredOrEmpty.cocone_maps (classOf f) (classOf g)

end

end FilteredTopologicalHomotopyCategoryTests
