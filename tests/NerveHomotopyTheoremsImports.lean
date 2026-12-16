module
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Order.ULift

/-!
Narrow-import witnesses for the homotopy theorems on nerves of small categories.
Run with `lake env lean -DwarningAsError=true tests/NerveHomotopyTheoremsImports.lean`
after building the Book.

The module alone supplies the simplicial homotopy of a natural transformation, the
adjunction theorem and the dual of Theorem A, here in universe `u` on the inclusion of
the bottom element of `ULift (Fin 3)`. This file is itself a module, so the checks of the
constructions at the end use only what the module exports.
-/

open CategoryTheory Limits MonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

namespace NerveHomotopyTheoremsImportTests
noncomputable section

/-- The bottom element of `ULift (Fin 3)`, with right adjoint the constant map. -/
theorem gc_bottom : GaloisConnection (fun _ : ULift.{u} (Fin 1) ↦ (⟨0⟩ : ULift.{u} (Fin 3)))
    (fun _ : ULift.{u} (Fin 3) ↦ (⟨0⟩ : ULift.{u} (Fin 1))) := by
  rintro ⟨a⟩ ⟨b⟩
  change (0 : Fin 3) ≤ b ↔ a ≤ 0
  exact iff_of_true (Fin.zero_le b) (le_of_eq (Subsingleton.elim a 0))

/-- The inclusion of the bottom element of `ULift (Fin 3)`. -/
abbrev bottomInclusion : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 3) := gc_bottom.monotone_l.functor

/-- The collapse of `ULift (Fin 3)` onto the point. -/
abbrev collapse : ULift.{u} (Fin 3) ⥤ ULift.{u} (Fin 1) := gc_bottom.monotone_u.functor

-- The unit of the adjunction is a natural transformation `𝟭 ⟶ bottomInclusion ⋙ collapse`,
-- which gives a simplicial homotopy of nerves.
example : SSet.Homotopy (nerveMap (𝟭 (ULift.{u} (Fin 1))))
    (nerveMap (bottomInclusion.{u} ⋙ collapse)) :=
  nerveNatTransHomotopy gc_bottom.{u}.adjunction.unit

example : simplicialGeometricWeakEquivalences (nerveMap bottomInclusion.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction gc_bottom.adjunction

example : simplicialGeometricWeakEquivalences (nerveMap collapse.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction gc_bottom.adjunction

-- Every `CostructuredArrow bottomInclusion d` has a terminal object, so the dual of
-- Theorem A applies.
example : simplicialGeometricWeakEquivalences (nerveMap bottomInclusion.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow _
    fun d ↦ isWeaklyContractible_nerve_of_isTerminal
      (mkTerminalOfRightAdjoint _ gc_bottom.adjunction d)

/-! ### Exported descriptions of the constructions -/

section API

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D} (α : F ⟶ G)

-- The homotopy of `α` is its cylinder, which is `N(F)` at time `0` and `N(G)` at time `1`,
-- and comes from the functor `C × [1] ⥤ D` of `α`.
example : SSet.ι₀ ≫ (nerveNatTransHomotopy α).h = nerveMap F := by
  rw [nerveNatTransHomotopy_h, ι₀_nerveNatTransCylinder]

example : SSet.ι₁ ≫ (nerveNatTransHomotopy α).h = nerveMap G := by
  simp [ι₁_nerveNatTransCylinder]

example : (nerveNatTransHomotopy α).h = (nerve C ◁ (SSet.stdSimplex.isoNerve 1).hom) ≫
    nerveProdComparison C _ ≫ nerveMap (natTransCylinderFunctor α) := by
  rw [nerveNatTransHomotopy_h, nerveNatTransCylinder_eq]

example (c : C) : (natTransCylinderFunctor α).obj (c, ⟨0⟩) = F.obj c := by simp

example (c : C) : (natTransCylinderFunctor α).obj (c, ⟨1⟩) = G.obj c := by simp

example (E : Type u) [Category.{u} E] (n : SimplexCategoryᵒᵖ) (x : (nerve C ⊗ nerve E).obj n) :
    (nerveProdComparison C E).app n x = x.1.prod' x.2 := by
  rw [nerveProdComparison_app]

end API

-- Reversing a chain of `Aᵒᵖ`: vertex `0` of the reversed `2`-simplex is vertex `2`, and its
-- arrows are those of the original chain read in `A`.
example (A : Type u) [Category.{u} A] (x : ComposableArrows Aᵒᵖ 2) :
    (SSet.opObjEquiv ((nerveOpIso A).hom.app (Opposite.op ⦋2⦌) x)).obj 0 = (x.obj 2).unop := by
  rw [nerveOpIso_hom_app_obj]
  rfl

example (A : Type u) [Category.{u} A] {n : ℕ} (x : ComposableArrows Aᵒᵖ n) {i j : Fin (n + 1)}
    (f : i ⟶ j) :
    (SSet.opObjEquiv ((nerveOpIso A).hom.app (Opposite.op ⦋n⦌) x)).map f ≫
        eqToHom (nerveOpIso_hom_app_obj A x j) =
      eqToHom (nerveOpIso_hom_app_obj A x i) ≫
        (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f)))).unop := by
  simp [nerveOpIso_hom_app_map]

-- The inclusion of a fibre comma category of `Grothendieck.map η` on objects and maps. Its
-- `simps` lemmas use the simp normal form of `Grothendieck.ι`. The arrows they produce have
-- other implicit endpoints, which agree by `rfl` since the definition is exposed.
section Grothendieck

variable {J : Type u} [Category.{u} J] {F G : J ⥤ Cat.{u, u}} (η : F ⟶ G) (j : J)
  (y : G.obj j) {Z Z' : CostructuredArrow (η.app j).toFunctor y}

example : ((grothendieckMapFiberCommaInclusion η j y).obj Z).left =
    (Grothendieck.ι F j).obj Z.left := by
  simp

example : ((grothendieckMapFiberCommaInclusion η j y).obj Z).hom =
    (Grothendieck.ι G j).map Z.hom := by
  simp only [grothendieckMapFiberCommaInclusion_obj_hom, Grothendieck.ι_map]
  rfl

example (θ : Z ⟶ Z') : ((grothendieckMapFiberCommaInclusion η j y).map θ).left =
    (Grothendieck.ι F j).map θ.left := by
  simp only [grothendieckMapFiberCommaInclusion_map_left, Grothendieck.ι_map]
  rfl

end Grothendieck

-- The projection of a Grothendieck construction whose fibres have weakly contractible nerves.
example {J : Type u} [Category.{u} J] (F : J ⥤ Cat.{u, u})
    (h : ∀ j, IsWeaklyContractible (nerve (F.obj j))) :
    simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.forget F)) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget F h

end
end NerveHomotopyTheoremsImportTests
