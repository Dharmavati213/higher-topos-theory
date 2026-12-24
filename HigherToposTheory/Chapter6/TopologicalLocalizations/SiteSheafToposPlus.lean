module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf

import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal

/-!
# HTT Proposition 6.2.2.7 from the remaining inputs of the printed proof

The printed proof of
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed pp. 582–583) shows that sheafification is left exact using the transfinite
plus construction. `TransfinitePlusSheaf` reduces this to stability of the transfinite plus
construction (`PlusStable J κ`) and the filler of HTT Remark 6.2.2.15 (`PlusFiller J`). This file
adds:

- `plusUnitAt_naturality`: the plus unit `u : 𝟙 ⟶ (·)†` of HTT Remark 6.2.2.13 is natural in the
  homotopy category of `P(C)`.
- `plusFiller_of_plusInvertsCoveringMonos`: the filler `x : j(C) ⟶ U†` of HTT Remark 6.2.2.15
  exists as soon as the plus construction carries each covering monomorphism `i : U ⟶ j(C)` to an
  equivalence `i† : U† ⟶ j(C)†` (`PlusInvertsCoveringMonos J`): take `x = (i†)⁻¹ ∘ u_{j(C)}`.
- `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable` and
  `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_plusInverts`:
  both conclusions of HTT Proposition 6.2.2.7 from these inputs.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

/-! ### The filler of HTT Remark 6.2.2.15 -/

variable (J) in
/-- **Naturality of the plus unit** `u : 𝟙 ⟶ (·)†` (HTT Remark 6.2.2.13) in the homotopy category
of `P(C)`: for an edge `e : a ⟶ b`, `u_b ∘ e ≃ e† ∘ u_a`. -/
theorem plusUnitAt_naturality {a b : (presheaves C) _⦋0⦌} (e : Edge a b) :
    ho e ≫ ho (CoveringSievePlus.plusUnitAt J b) =
      ho (CoveringSievePlus.plusUnitAt J a) ≫ ho (e.map (CoveringSievePlus.plus J)) := by
  let η := PlusDiagonalAux.edgeHomotopy (CoveringSievePlus.plusUnit J)
  have hη (x : (presheaves C) _⦋0⦌) : CoveringSievePlus.plusUnitAt J x =
      Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x :=
    PlusDiagonalAux.evalFunctionEdge_eq _ x
  have h₁ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy e)
  have h₂ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofSimplicialObjectHomotopy' η.toSimplicialObjectHomotopy e)
  rw [hη, hη]
  exact h₁.trans h₂.symm

variable (J) in
/-- The plus construction inverts the covering monomorphisms: for every covering monomorphism
`i : U ⟶ j(C)`, the edge `i† : U† ⟶ j(C)†` is an equivalence in `P(C)`. -/
@[expose] def PlusInvertsCoveringMonos : Prop :=
  ∀ i ∈ coveringMonos J, IsIso (ho ((coveringEdge i).map (CoveringSievePlus.plus J)))

/-- **HTT Remark 6.2.2.15, from the plus construction inverting covering monomorphisms.** If
`i† : U† ⟶ j(C)†` is an equivalence, then `x = (i†)⁻¹ ∘ u_{j(C)} : j(C) ⟶ U†` satisfies
`i† ∘ x ≃ u_{j(C)}` and `x ∘ i ≃ u_U`. -/
theorem plusFiller_of_plusInvertsCoveringMonos (h : PlusInvertsCoveringMonos J) :
    PlusFiller J := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro i hi
  have := h i hi
  obtain ⟨x, hx⟩ : ∃ x : Edge (edgeTarget i)
      ((CoveringSievePlus.plus J).app (op ⦋0⦌) (edgeSource i)),
      ho x = ho (CoveringSievePlus.plusUnitAt J (edgeTarget i)) ≫
        inv (ho ((coveringEdge i).map (CoveringSievePlus.plus J))) :=
    exists_edge_of_homotopyCategory_hom (ho (CoveringSievePlus.plusUnitAt J (edgeTarget i)) ≫
      inv (ho ((coveringEdge i).map (CoveringSievePlus.plus J))))
  refine ⟨x, ?_, ?_⟩
  · rw [hx, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rw [hx, ← Category.assoc, plusUnitAt_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]

/-! ### Assembly -/

/-- **HTT Proposition 6.2.2.7 (from the two remaining inputs of the printed proof).** If the
transfinite plus construction is stable at `κ` (`PlusStable J κ`) and the filler of HTT Remark
6.2.2.15 exists (`PlusFiller J`), then `Shv(C) ⊆ P(C)` is a topological localization and `Shv(C)`
is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable
    {κ : Cardinal.{u}} (hS : PlusStable J κ) (hF : PlusFiller J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact
    (isLeftExactSheafification_of_plusStable hS (plusDiagonal_of_plusFiller hF))

/-- **HTT Proposition 6.2.2.7 (from stability of the transfinite plus construction and the plus
construction inverting covering monomorphisms).** -/
theorem
    isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_plusInverts
    {κ : Cardinal.{u}} (hS : PlusStable J κ) (hI : PlusInvertsCoveringMonos J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable hS
    (plusFiller_of_plusInvertsCoveringMonos hI)

end

end HigherToposTheory
