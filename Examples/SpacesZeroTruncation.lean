module

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter6.SpacesZeroTruncation

/-!
Examples for the `0`-truncation of a space (HTT Proposition 5.5.6.18 in the ∞-category of spaces,
an auxiliary result for HTT Remark 6.5.1.5).

The groupoid `TwoComponents` has two objects, no morphisms between them, and the group `ℤ/2` of
automorphisms of each object. Its nerve is a Kan complex with two path components, and it is not
discrete. The map to the discrete space `Bool` which sends a vertex to its object's label is a
`0`-truncation, so the discrete model `π₀ X` of the `0`-truncation is a set with two elements.
-/

open CategoryTheory HigherToposTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace SpacesZeroTruncationExamples

/-- A groupoid with two objects, labelled by `Bool`, each with automorphism group `ℤ/2`. -/
abbrev TwoComponents : Type := Discrete Bool × SingleObj (Multiplicative (ZMod 2))

instance : (nerve TwoComponents).KanComplex := kanComplex_nerve_of_isGroupoid _

/-- The nerve of `TwoComponents`, as a Kan complex. -/
abbrev twoComponents : KanCat.{0} := KanCat.of (nerve TwoComponents)

/-- The label of the component of a vertex. -/
def component : π₀ (nerve TwoComponents) → Bool :=
  π₀.lift (fun v ↦ (nerveEquiv v).1.as) fun _ _ e ↦ Discrete.eq_of_hom (nerve.homEquiv e).1

theorem component_mk (v : (nerve TwoComponents) _⦋0⦌) :
    component (π₀.mk v) = (nerveEquiv v).1.as :=
  rfl

/-- Vertices with the same label are joined by an edge. -/
theorem component_injective : Function.Injective component := by
  intro c d h
  induction c with | _ v
  induction d with | _ w
  rw [component_mk, component_mk] at h
  exact π₀.sound (nerve.homEquiv.symm
    (Discrete.eqToHom h, show (nerveEquiv v).2 ⟶ (nerveEquiv w).2 from
      (1 : Multiplicative (ZMod 2))))

theorem component_surjective : Function.Surjective component :=
  fun b ↦ ⟨π₀.mk (nerveEquiv.symm (⟨b⟩, SingleObj.star _)), rfl⟩

/-- The map from the nerve to the discrete space on `Bool`. -/
abbrev toBool : twoComponents ⟶ discreteKan Bool :=
  toDiscreteKan component

theorem bijective_mapπ₀_toBool : Function.Bijective (mapπ₀ toBool.hom) := by
  have h : mapπ₀ toBool.hom = (π₀DiscreteKanEquiv Bool).symm ∘ component := funext fun c ↦ by
    rw [Function.comp_apply, Equiv.eq_symm_apply]
    exact π₀DiscreteKanEquiv_toDiscreteKan component c
  rw [h]
  exact (Equiv.bijective _).comp ⟨component_injective, component_surjective⟩

/-- The map from the nerve of `TwoComponents` to the two-point space is a `0`-truncation. -/
theorem isLocalizationMorphism_toBool :
    IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom toBool).edge) :=
  (isLocalizationMorphism_spacesEdgeOfHom_iff _).2
    ⟨isHomotopyTruncated_zero_const Bool, bijective_mapπ₀_toBool⟩

/-- The discrete model of the `0`-truncation is equivalent to the two-point space, compatibly with
the maps from the nerve. -/
example : ∃ i : HomotopyCategory.mk (spaces.ofKan (discreteKan Bool)) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan (π₀ twoComponents.obj))),
    homMk (spacesEdgeOfHom toBool) ≫ i.hom = homMk (spacesComponentsEdge twoComponents) :=
  exists_iso_of_isLocalizationMorphism_zero_spaces isLocalizationMorphism_toBool

/-- The discrete model has exactly two points. -/
example : Nat.card (π₀ twoComponents.obj) = 2 := by
  rw [Nat.card_congr (Equiv.ofBijective component ⟨component_injective, component_surjective⟩)]
  simp

/-- The `0`-truncation is bijective on path components. -/
example : Function.Bijective
    (spacesπ₀.map (homMk (spacesEdgeOfHom toBool))) :=
  isLocalizationMorphism_toBool.bijective_spacesπ₀_map

end SpacesZeroTruncationExamples
