module

import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.ULift

/-!
Examples for the homotopy theorems on nerves of small categories: natural
transformations as simplicial homotopies, adjunctions, the dual of Quillen's Theorem A
(the dual of HTT Corollary 4.1.3.3), and the fibre criterion for Grothendieck
constructions with its form for projections.

The structured arrow category at `1` of the inclusion of the bottom element of `Fin 2` is
empty. The inclusion is left adjoint to the collapse `Fin 2 ⥤ Fin 1`, and every
`CostructuredArrow` of it has a terminal object. Both the adjunction theorem and the dual of
Theorem A show that its nerve is a weak homotopy equivalence.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NerveHomotopyTheoremsTests
noncomputable section

/-! ### Natural transformations -/

/-- The bottom element `0` of `Fin 2`, as a functor from the point. -/
abbrev bottom : Fin 1 ⥤ Fin 2 :=
  (show Monotone (fun _ : Fin 1 ↦ (0 : Fin 2)) from fun _ _ _ ↦ le_rfl).functor

/-- The top element `1` of `Fin 2`, as a functor from the point. -/
abbrev top : Fin 1 ⥤ Fin 2 :=
  (show Monotone (fun _ : Fin 1 ↦ (1 : Fin 2)) from fun _ _ _ ↦ le_rfl).functor

/-- The natural transformation from the bottom to the top element. -/
def bottomToTop : bottom ⟶ top where
  app _ := homOfLE (Fin.zero_le _)

-- The functor `Fin 1 × [1] ⥤ Fin 2` of the transformation is `bottom` at time `0` and
-- `top` at time `1`.
example : (natTransCylinderFunctor bottomToTop).obj (0, ⟨0⟩) = 0 :=
  natTransCylinderFunctor_obj_zero bottomToTop 0
example : (natTransCylinderFunctor bottomToTop).obj (0, ⟨1⟩) = 1 :=
  natTransCylinderFunctor_obj_one bottomToTop 0

-- The simplicial homotopy from `N(bottom)` to `N(top)` and its endpoints.
example : SSet.Homotopy (nerveMap bottom) (nerveMap top) := nerveNatTransHomotopy bottomToTop

example : ι₀ ≫ (nerveNatTransHomotopy bottomToTop).h = nerveMap bottom :=
  ι₀_nerveNatTransCylinder bottomToTop

example : ι₁ ≫ (nerveNatTransHomotopy bottomToTop).h = nerveMap top :=
  ι₁_nerveNatTransCylinder bottomToTop

-- The two vertices of `N(Fin 2)` have the same image in the homotopy category of Kan
-- complexes, although the two maps differ.
example : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (nerveMap bottom) =
    LeanFormalizations.Quasicategories.toKanHomotopyCategory.map (nerveMap top) :=
  toKanHomotopyCategory_map_nerveMap_eq_of_zigzag (.single (Zag.of_hom bottomToTop))

example : nerveMap bottom ≠ nerveMap top := by
  intro h
  have := congrArg (fun f : nerve (Fin 1) ⟶ nerve (Fin 2) ↦
    nerveEquiv (f.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ 0))) h
  exact absurd this (by decide)

-- Functors joined by a zigzag, here `bottom ⟶ top ⟵ top`, pass the weak equivalence
-- test together.
example : simplicialGeometricWeakEquivalences (nerveMap bottom) ↔
    simplicialGeometricWeakEquivalences (nerveMap top) :=
  simplicialGeometricWeakEquivalences_nerveMap_iff_of_zigzag
    (.tail (.single (Zag.of_hom bottomToTop)) (Zag.of_inv (𝟙 top)))

/-! ### Adjunctions -/

/-- The bottom element `0` of `Fin 2` is left adjoint to the collapse `Fin 2 ⥤ Fin 1`. -/
theorem gc_bottom : GaloisConnection (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 1)) :=
  fun a b ↦ iff_of_true (Fin.zero_le b) (le_of_eq (Subsingleton.elim a 0))

example : simplicialGeometricWeakEquivalences (nerveMap bottom) :=
  simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction gc_bottom.adjunction

example : simplicialGeometricWeakEquivalences (nerveMap gc_bottom.monotone_u.functor) :=
  simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction gc_bottom.adjunction

-- The same in universe `u`, for the bottom element of `ULift (Fin 3)`.
theorem gc_bottom_ulift : GaloisConnection (fun _ : ULift.{u} (Fin 1) ↦ (⟨0⟩ : ULift.{u} (Fin 3)))
    (fun _ : ULift.{u} (Fin 3) ↦ (⟨0⟩ : ULift.{u} (Fin 1))) := by
  rintro ⟨a⟩ ⟨b⟩
  change (0 : Fin 3) ≤ b ↔ a ≤ 0
  exact iff_of_true (Fin.zero_le b) (le_of_eq (Subsingleton.elim a 0))

example : simplicialGeometricWeakEquivalences (nerveMap gc_bottom_ulift.{u}.monotone_l.functor) :=
  have := gc_bottom_ulift.{u}.adjunction.isLeftAdjoint
  simplicialGeometricWeakEquivalences_nerveMap_of_isLeftAdjoint _

example : simplicialGeometricWeakEquivalences (nerveMap gc_bottom_ulift.{u}.monotone_u.functor) :=
  have := gc_bottom_ulift.{u}.adjunction.isRightAdjoint
  simplicialGeometricWeakEquivalences_nerveMap_of_isRightAdjoint _

-- An equivalence of categories.
example : simplicialGeometricWeakEquivalences (nerveMap (𝟭 (Fin 3))) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _

/-! ### The dual of Theorem A -/

-- The structured arrow category at `1` of the bottom inclusion is empty.
example : IsEmpty (StructuredArrow (1 : Fin 2) bottom) :=
  ⟨fun X ↦ absurd (leOfHom X.hom : (1 : Fin 2) ≤ 0) (by decide)⟩

-- Each `CostructuredArrow bottom d` has a terminal object, the arrow `0 ≤ d`.
theorem isWeaklyContractible_nerve_costructuredArrow_bottom (d : Fin 2) :
    HigherToposTheory.IsWeaklyContractible (nerve (CostructuredArrow bottom d)) :=
  isWeaklyContractible_nerve_of_isTerminal (mkTerminalOfRightAdjoint _ gc_bottom.adjunction d)

example : simplicialGeometricWeakEquivalences (nerveMap bottom) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow _
    isWeaklyContractible_nerve_costructuredArrow_bottom

-- The supporting facts about opposites.
example : nerve (Fin 3)ᵒᵖ ≅ (nerve (Fin 3)).op := nerveOpIso (Fin 3)

example : HigherToposTheory.IsWeaklyContractible (nerve (Fin 3)) :=
  isWeaklyContractible_nerve_of_isTerminal isTerminalTop

example : HigherToposTheory.IsWeaklyContractible (nerve (Fin 3)ᵒᵖ) :=
  (isWeaklyContractible_nerve_op_iff _).2 (isWeaklyContractible_nerve_of_isTerminal isTerminalTop)

example {X Y : SSet.{u}} (f : X ⟶ Y) (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (opFunctor.map f) :=
  (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).2 hf

/-! ### Grothendieck constructions -/

/-- The constant diagram at `Fin 1` over `Fin 2`. -/
abbrev F₁ : Fin 2 ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Fin 1))

/-- The constant diagram at `Fin 2` over `Fin 2`. -/
abbrev F₂ : Fin 2 ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Fin 2))

/-- The bottom inclusion in each degree. -/
abbrev η : F₁ ⟶ F₂ := (Functor.const _).map bottom.toCatHom

instance (j : Fin 2) : (η.app j).toFunctor.IsLeftAdjoint := gc_bottom.adjunction.isLeftAdjoint

-- Each component is the bottom inclusion, which has a right adjoint, so the induced functor
-- of Grothendieck constructions `Fin 2 × Fin 1 ⥤ Fin 2 × Fin 2` has a nerve that is a weak
-- homotopy equivalence.
example : simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.map η)) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap_of_isLeftAdjoint η

example : simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.map η)) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap η fun _ ↦
    isWeaklyContractible_nerve_costructuredArrow_bottom

-- The fibre comma category over `(1, 1)` includes into the comma category of the
-- Grothendieck map by a weak homotopy equivalence.
example : simplicialGeometricWeakEquivalences
    (nerveMap (grothendieckMapFiberCommaInclusion η 1 (1 : Fin 2))) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckMapFiberCommaInclusion η 1 _

-- The constant functor at a weakly contractible category: the projection `J × [1] ⥤ J`.
example (J : Type u) [Category.{u} J] :
    simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.forget
      ((Functor.const J).obj (Cat.of (ULift.{u} (Fin 2)))))) := by
  have h : HigherToposTheory.IsWeaklyContractible (nerve (ULift.{u} (Fin 2))) :=
    isWeaklyContractible_nerve_of_zigzag_const ⟨1⟩
      (Zigzag.of_hom { app := fun x ↦ homOfLE (ULift.up_le.mpr (Fin.le_last x.down)) })
  exact simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget _ fun _ ↦ h

end
end NerveHomotopyTheoremsTests
