module
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
Narrow-import checks for the homotopy theorems on nerves of small categories.
See `Examples/BottomInclusion.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

namespace NerveHomotopyTheoremsImportTests
noncomputable section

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
