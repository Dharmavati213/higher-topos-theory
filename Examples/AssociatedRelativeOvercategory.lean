import HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-!
# Associated transport for the walking-arrow diagram

Use the product fibration over the walking arrow, with the identity walking-arrow
diagram in its fibers. The supplied Cartesian cylinder keeps the first coordinate
fixed. The comparison produces a categorical equivalence and a coherent
homotopy on the endpoint fat overcategories.
-/

open CategoryTheory Limits HigherToposTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace AssociatedRelativeOvercategoryExamples

noncomputable section

private abbrev I : SSet.{u} := Δ[1]
private abbrev q : I.{u} ⊗ I ⟶ I := snd _ _
private abbrev p : I.{u} ⊗ I ⟶ I ⊗ I := 𝟙 _

private theorem hp : p.{u} ≫ q = snd I I := Category.id_comp _

private theorem productSquare :
    IsPullback (fst I.{u} I) q (stdSimplex.isTerminalObj₀.from I)
      (stdSimplex.isTerminalObj₀.from I) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀

private theorem hq : IsCartesianFibration q.{u} :=
  isCartesianFibration_of_isPullback productSquare (MarkedSSet.isCartesianFibration_toPoint I)

private theorem cartesian_of_constant_fst (e : I.{u} ⟶ I ⊗ I) (x : I.{u} _⦋0⦌)
    (hx : e ≫ fst I I = SSet.const x) : IsCartesianEdge q e := by
  apply ((MarkedSSet.isCartesianFibration_toPoint I).isCartesianEdge_iff_of_isPullback
    productSquare e).2
  rw [hx]
  exact (MarkedSSet.isCartesianFibration_toPoint I).isCartesianEdge_const _

private def G : correspondenceFiber q.{u} 1 ⟶ correspondenceFiber q 0 :=
  (productFiberIso I 1).inv ≫ (productFiberIso I 0).hom

private def α : correspondenceFiber q.{u} 1 ⊗ I ⟶ I ⊗ I :=
  (productFiberIso I 1).inv ▷ I

private theorem α_over : α.{u} ≫ q = snd _ _ := whiskerRight_snd _ _

private theorem α_zero :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ α.{u} =
      G.{u} ≫ pullback.fst _ _ := by
  change _ ≫ (productFiberIso I 1).inv ▷ I = _
  rw [G, Category.assoc]
  simp only [productFiberIso, pullback.lift_fst]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [SSet.comp_const]

private theorem α_one :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ α.{u} =
      pullback.fst _ _ := by
  change _ ≫ (productFiberIso I 1).inv ▷ I = _
  apply CartesianMonoidalCategory.hom_ext
  · simp [productFiberIso]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, pullback.condition, SSet.comp_const]

private theorem α_cartesian (x : (correspondenceFiber q.{u} 1) _⦋0⦌) :
    IsCartesianEdge q (lift (SSet.const x) (𝟙 I) ≫ α) := by
  apply cartesian_of_constant_fst _ ((productFiberIso I 1).inv.app _ x)
  rw [Category.assoc]
  change _ ≫ (productFiberIso I 1).inv ▷ I ≫ fst I I = _
  rw [whiskerRight_fst, ← Category.assoc, lift_fst, SSet.const_comp]

example :
    IsCartesianFibration (AssociatedRelativeOvercategory.projection q.{u} p) ∧
      Nonempty (AssociatedRelativeOvercategory.AssociatedSliceFunctorResult p.{u} hp G α) := by
  have hCart (k : I.{u} _⦋0⦌) : IsCartesianEdge q (lift (SSet.const k) (𝟙 I) ≫ p) := by
    apply cartesian_of_constant_fst _ k
    rw [Category.comp_id, lift_fst]
  exact ⟨(AssociatedRelativeOvercategory.isCartesianFibration_projection hq p hp hCart).1,
    AssociatedRelativeOvercategory.exists_associatedSliceFunctor
      hq p hp hCart G α α_over α_zero α_one α_cartesian⟩

end

end AssociatedRelativeOvercategoryExamples
