module
import HigherToposTheory.Chapter4.Necklaces

/-!
Narrow-import witnesses for necklaces. Run with
`lake env lean -DwarningAsError=true tests/NecklacesImports.lean` after building the Book.

The module alone supplies the necklace shapes, the necklaces as subcomplexes of simplices and
as doubly pointed simplicial sets, their wedge decomposition, the inner anodyne inclusion into
the simplex and the interval property. This file is itself a module, so it sees only what the
module exports. The examples are the uses planned downstream: the family `necklaceShape` as the
shapes of `ShapedOver` and its hypothesis `hreal` (HHR Proposition 6.9, U5d), and maps out of a
necklace bead by bead (the Dugger–Spivak comparison, U2 and U4).
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklacesImportTests
noncomputable section

/-! ### Shapes -/

-- Shapes lie in `Type u` and index the shaped objects over a doubly pointed simplicial set.
example : Type u := NecklaceShape.{u}

example : NecklaceShape.{u} → DoublyPointedSSet.{u} := necklaceShape

example (B : DoublyPointedSSet.{u}) : Type u := ShapedOver necklaceShape.{u} B

example (B : DoublyPointedSSet.{u}) : Category.{u} (ShapedOver necklaceShape.{u} B) :=
  inferInstance

-- The exposed definitions unfold outside the module.
example : NecklaceShape.nil.{u}.beads = [] :=
  rfl

example (n : ℕ) (hn : 0 < n) : (NecklaceShape.bead.{u} n hn).beads = [n] :=
  rfl

example (T : NecklaceShape.{u}) : (necklaceShape T).toSSet = necklace T :=
  rfl

example (T : NecklaceShape.{u}) : (necklaceInclusion T).hom = (necklaceSubcomplex T.beads).ι :=
  rfl

/-! ### Segments and necklaces as subcomplexes -/

-- Segments are the ranges of Mathlib's `SimplexCategory.subinterval k m`, `i ↦ k + i`.
example (k m n : ℕ) (h : k + m ≤ n) (i : Fin (m + 1)) :
    ((subinterval k m h).toOrderHom i : ℕ) = k + i := by
  simp

example (k m n : ℕ) (h : k + m ≤ n) : Mono (stdSimplex.{u}.map (subinterval k m h)) :=
  inferInstance

/-! ### Maps out of necklaces -/

example (n : ℕ) (L : List ℕ) {X : SSet.{u}} (f : (Δ[n] : SSet.{u}) ⟶ X)
    (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ X)
    (w : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ f =
      SSet.const (necklaceSubcomplexSrc L) ≫ g) :
    (necklaceSubcomplex.{u} (n :: L) : SSet.{u}) ⟶ X :=
  (isPushout_necklaceSubcomplex_cons n L).desc f g w

example (n : ℕ) (L : List ℕ) :
    necklaceHead.{u} n L ≫ (necklaceSubcomplex (n :: L)).ι =
      stdSimplex.map (subinterval (n := n + L.sum) 0 n (by omega)) :=
  necklaceHead_ι n L

-- The endpoints of a necklace, as maps from the point, are the endpoints of its simplex.
example (L : List ℕ) :
    (SSet.const (necklaceSubcomplexSrc L) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (necklaceSubcomplex L).ι =
      stdSimplex.map (subinterval (n := L.sum) 0 0 (by omega)) :=
  const_necklaceSubcomplexSrc_ι L

example (L : List ℕ) :
    (SSet.const (necklaceSubcomplexTgt L) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (necklaceSubcomplex L).ι =
      stdSimplex.map (subinterval (n := L.sum) L.sum 0 (by omega)) :=
  const_necklaceSubcomplexTgt_ι L

/-! ### The inclusion and the interval property -/

-- The inclusion sends the endpoints of the necklace to `0` and `N`.
example (T : NecklaceShape.{u}) :
    (necklaceInclusion T).hom.app (op ⦋0⦌) (necklaceShape T).src = stdSimplex.obj₀Equiv.symm 0 :=
  (necklaceInclusion T).map_src

example (T : NecklaceShape.{u}) :
    (necklaceInclusion T).hom.app (op ⦋0⦌) (necklaceShape T).tgt =
      stdSimplex.obj₀Equiv.symm (Fin.last T.dim) :=
  (necklaceInclusion T).map_tgt

-- Intervals stay intervals along inner anodyne maps, for instance into a quasicategory.
example (T : NecklaceShape.{u}) {Y : SSet.{u}} (j : necklace T ⟶ Y)
    (hj : innerAnodyneExtensions j) :
    IsCategoricalInterval Y (j.app (op ⦋0⦌) (necklaceShape T).src)
      (j.app (op ⦋0⦌) (necklaceShape T).tgt) :=
  (isCategoricalInterval_necklaceShape T).map hj rfl rfl

end

end NecklacesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.NecklaceShape.beads_cons,
  ``HigherToposTheory.NecklaceShape.dim_cons,
  ``HigherToposTheory.necklaceShape_src,
  ``HigherToposTheory.necklaceShape_tgt,
  ``HigherToposTheory.range_subinterval,
  ``HigherToposTheory.segmentFaceIso_hom_ι,
  ``HigherToposTheory.necklaceSubcomplex_cons,
  ``HigherToposTheory.necklaceSubcomplex_singleton,
  ``HigherToposTheory.isPushout_necklaceSubcomplex_cons,
  ``HigherToposTheory.necklaceTail_ι,
  ``HigherToposTheory.necklaceHead_app_obj₀Equiv_symm_zero,
  ``HigherToposTheory.necklaceTail_app_necklaceSubcomplexTgt,
  ``HigherToposTheory.innerAnodyneExtensions_segmentFace_sup,
  ``HigherToposTheory.innerAnodyneExtensions_necklaceSubcomplex_ι,
  ``HigherToposTheory.innerAnodyneExtensions_necklaceInclusion,
  ``HigherToposTheory.isCategoricalInterval_necklaceShape]
