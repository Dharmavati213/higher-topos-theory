module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter3.MarkedPrisms

import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Cartesian homotopies on a replacement prism

The last lifting step in the positive-dimensional part of
[HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)
extends a homotopy from the relative prism formed by the boundary cylinder and
the full terminal face. The flat marking on the parameter means the marking
condition on a cylinder is exactly Cartesianness of its vertical vertex edges.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst lift whiskerLeft_fst_assoc whiskerRight_fst_assoc)
open SSet

open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet

/-- Extend a Cartesian homotopy on a simplicial subset with a specified time-one
map on the whole parameter. The extension lies over the same base map and has
the prescribed restrictions as literal equalities. -/
theorem exists_cartesianHomotopy_of_terminalPrism
    {B X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (A : B.Subcomplex) (b : B ⟶ S) (t : B ⟶ X)
    (h : (A : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (ht : t ≫ p = b)
    (hh : h ≫ p = fst _ _ ≫ A.ι ≫ b)
    (h₁ : (A : SSet.{u}) ◁ terminalEndpoint.ι ≫ h = fst _ _ ≫ A.ι ≫ t)
    (hCart : ∀ a : (A : SSet.{u}) _⦋0⦌, IsCartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ h)) :
    ∃ H : B ⊗ Δ[1] ⟶ X,
      H ≫ p = fst _ _ ≫ b ∧
      (A.ι ▷ (Δ[1] : SSet.{u})) ≫ H = h ∧
      (B ◁ terminalEndpoint.ι) ≫ H = fst _ _ ≫ t ∧
      ∀ x : B _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H) := by
  let base := (sharpHomEquiv (flat.obj B ⊗ sharp.obj Δ[1]) S).symm (fst _ _ ≫ b)
  let face : flat.obj B ⊗ sharp.obj (terminalEndpoint : SSet.{u}) ⟶ natural p hp :=
    fst _ _ ≫ (flatHomEquiv B (natural p hp)).symm t
  let side : flat.obj (A : SSet.{u}) ⊗ sharp.obj Δ[1] ⟶ natural p hp :=
    tensorHomOfIsMarked h ((isMarkedTensorHom_flat_sharp_iff _ _ _).2 hCart)
  have overlap :
      (flat.map A.ι ▷ sharp.obj (terminalEndpoint : SSet.{u})) ≫ face =
        (flat.obj (A : SSet.{u}) ◁ terminalEndpointInclusion) ≫ side := by
    apply MarkedSSet.hom_ext
    change (A.ι ▷ (terminalEndpoint : SSet.{u})) ≫ fst _ _ ≫ t = _
    rw [whiskerRight_fst_assoc]
    exact h₁.symm
  let glue := (isPushout_markedPrism A).desc face side overlap
  have faceIn :
      markedPrismι₁ A ≫ markedPrismInclusion (flat.obj B) A =
        flat.obj B ◁ terminalEndpointInclusion :=
    MarkedSSet.hom_ext (Subcomplex.unionProd.ι₁_ι A terminalEndpoint)
  have sideIn :
      markedPrismι₂ A ≫ markedPrismInclusion (flat.obj B) A =
        flat.map A.ι ▷ sharp.obj Δ[1] :=
    MarkedSSet.hom_ext (Subcomplex.unionProd.ι₂_ι A terminalEndpoint)
  have faceOver :
      face ≫ naturalHom p hp = (flat.obj B ◁ terminalEndpointInclusion) ≫ base := by
    apply MarkedSSet.hom_ext
    change (fst B (terminalEndpoint : SSet.{u}) ≫ t) ≫ p =
      (B ◁ terminalEndpoint.ι) ≫ fst B Δ[1] ≫ b
    rw [Category.assoc, ht, whiskerLeft_fst_assoc]
  have sideOver :
      side ≫ naturalHom p hp = (flat.map A.ι ▷ sharp.obj Δ[1]) ≫ base := by
    apply MarkedSSet.hom_ext
    change h ≫ p = (A.ι ▷ (Δ[1] : SSet.{u})) ≫ fst B Δ[1] ≫ b
    rw [whiskerRight_fst_assoc]
    exact hh
  have sq : CommSq glue (markedPrismInclusion (flat.obj B) A) (naturalHom p hp) base := by
    refine ⟨(isPushout_markedPrism A).hom_ext ?_ ?_⟩
    · rw [← Category.assoc, (isPushout_markedPrism A).inl_desc,
        ← Category.assoc, faceIn]
      exact faceOver
    · rw [← Category.assoc, (isPushout_markedPrism A).inr_desc,
        ← Category.assoc, sideIn]
      exact sideOver
  have hAnodyne := relativeMarkedPrismInclusions_le_markedAnodyne _
    (markedPrismInclusion_mem_relativeMarkedPrismInclusions B A)
  obtain ⟨L⟩ := ((rlp_markedAnodyne_naturalHom hp) _ hAnodyne).sq_hasLift sq |>.exists_lift
  refine ⟨L.l.hom, congrArg Hom.hom L.fac_right, ?_, ?_, ?_⟩
  · have restriction := congrArg (markedPrismι₂ A ≫ ·) L.fac_left
    rw [← Category.assoc, sideIn, (isPushout_markedPrism A).inr_desc] at restriction
    exact congrArg Hom.hom restriction
  · have restriction := congrArg (markedPrismι₁ A ≫ ·) L.fac_left
    rw [← Category.assoc, faceIn, (isPushout_markedPrism A).inl_desc] at restriction
    exact congrArg Hom.hom restriction
  · exact (isMarkedTensorHom_flat_sharp_iff B (natural p hp) L.l.hom).1
      (isMarkedTensorHom_tensorHomUnderlying L.l)

end HigherToposTheory
