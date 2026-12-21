module

public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SubterminalPresheaves

import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Spaces and presheaves have homotopy dimension zero

[HTT Example 7.2.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=735).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A final object of `spaces` has a point. -/
theorem nonempty_vertex_of_isFinal_spaces {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    Nonempty ((spaces.vertexEquiv t).obj _⦋0⦌) := by
  obtain ⟨e, h₁, h₀⟩ := ht.exists_hom (spaces.ofKan onePointSpace)
  exact (nonempty_edge_onePointSpace_iff t).1 ⟨Edge.mk e h₁ h₀⟩

/-- The one-point space is a final object of `spaces`. -/
theorem exists_isFinal_spaces : ∃ t : spaces.{u} _⦋0⦌, IsFinal spaces.{u} t :=
  ⟨_, isFinal_onePointSpace⟩

/-- **HTT Example 7.2.1.3, first part.** The ∞-category of spaces has homotopy dimension at
most `0`: an effective epimorphism `Y ⟶ t` onto a final object has a nonempty source by HTT
Corollary 7.2.1.15, and a point of `Y` gives a map from the point. -/
theorem hasHomotopyDimensionLE_zero_spaces {t : spaces.{u} _⦋0⦌} (ht : IsFinal spaces.{u} t) :
    HasHomotopyDimensionLE spaces.{u} t 0 := by
  intro x f hf
  have hf' := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ f).1
    ((isNConnective_zero_iff f).1 hf)
  obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces ht
  obtain ⟨a, -⟩ := hf' (π₀.mk v)
  obtain ⟨w, -⟩ := π₀.mk_surjective a
  obtain ⟨e⟩ := (nonempty_edge_onePointSpace_iff x).2 ⟨w⟩
  obtain ⟨g, h₁, h₀⟩ := isFinal_onePointSpace.exists_hom t
  exact ⟨(Edge.mk g h₁ h₀).comp e⟩

/-- The ∞-category of spaces does not have homotopy dimension at most `−1`: the empty space
receives no map from a final object, which has a point. -/
theorem not_hasHomotopyDimensionLE_bot_spaces {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) : ¬ HasHomotopyDimensionLE spaces.{u} t ⊥ := by
  intro h
  obtain ⟨e⟩ := (hasHomotopyDimensionLE_bot_iff ht).1 h (spaces.ofKan presheaves.emptySpace)
  obtain ⟨v⟩ := presheaves.spaceNonempty_of_edge e (nonempty_vertex_of_isFinal_spaces ht)
  exact v.elim

end

end HigherToposTheory
