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

-- The shape data and its simp lemmas.
example (n : ℕ) (hn : 0 < n) (T : NecklaceShape.{u}) :
    (NecklaceShape.cons n hn T).beads = n :: T.beads :=
  NecklaceShape.beads_cons n hn T

example (n : ℕ) (hn : 0 < n) (T : NecklaceShape.{u}) :
    (NecklaceShape.cons n hn T).dim = n + T.dim :=
  NecklaceShape.dim_cons n hn T

-- The exposed definitions unfold outside the module.
example : NecklaceShape.nil.{u}.beads = [] :=
  rfl

example (n : ℕ) (hn : 0 < n) : (NecklaceShape.bead.{u} n hn).beads = [n] :=
  rfl

example (T : NecklaceShape.{u}) : (necklaceShape T).toSSet = necklace T :=
  rfl

-- The unfolding lemmas are plain theorems, not simp lemmas: `simp` keeps the objects
-- `(necklaceShape T).toSSet` of the maps of doubly pointed necklaces.
example (T : NecklaceShape.{u}) : (necklaceShape T).src = necklaceSubcomplexSrc T.beads :=
  necklaceShape_src T

example (T : NecklaceShape.{u}) : (necklaceShape T).tgt = necklaceSubcomplexTgt T.beads :=
  necklaceShape_tgt T

example (T : NecklaceShape.{u}) : (necklaceInclusion T).hom = (necklaceSubcomplex T.beads).ι :=
  rfl

/-! ### Segments and necklaces as subcomplexes -/

-- Segments are the ranges of Mathlib's `SimplexCategory.subinterval k m`, `i ↦ k + i`.
example (k m n : ℕ) (h : k + m ≤ n) (i : Fin (m + 1)) :
    ((subinterval k m h).toOrderHom i : ℕ) = k + i := by
  simp

example (k m n : ℕ) (h : k + m ≤ n) :
    Subcomplex.range (stdSimplex.{u}.map (subinterval k m h)) = segmentFace k m n :=
  range_subinterval k m n h

example (k m n : ℕ) (h : k + m ≤ n) : Mono (stdSimplex.{u}.map (subinterval k m h)) :=
  inferInstance

example (k m n : ℕ) (h : k + m ≤ n) :
    (segmentFaceIso.{u} k m n h).hom ≫ (segmentFace k m n).ι =
      stdSimplex.map (subinterval k m h) :=
  segmentFaceIso_hom_ι k m n h

example (n : ℕ) (L : List ℕ) :
    necklaceSubcomplex.{u} (n :: L) = segmentFace 0 n (n + L.sum) ⊔
      (necklaceSubcomplex L).image (stdSimplex.map (subinterval n L.sum le_rfl)) :=
  necklaceSubcomplex_cons n L

example (n : ℕ) : necklaceSubcomplex.{u} [n] = ⊤ :=
  necklaceSubcomplex_singleton n

/-! ### Maps out of necklaces -/

-- A necklace `Δ[n] ∨ N` is a pushout, so maps out of it are given bead by bead.
example (n : ℕ) (L : List ℕ) :
    IsPushout (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n])
      (SSet.const (necklaceSubcomplexSrc L)) (necklaceHead n L) (necklaceTail n L) :=
  isPushout_necklaceSubcomplex_cons n L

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

example (n : ℕ) (L : List ℕ) :
    necklaceTail.{u} n L ≫ (necklaceSubcomplex (n :: L)).ι =
      (necklaceSubcomplex L).ι ≫ stdSimplex.map (subinterval n L.sum le_rfl) :=
  necklaceTail_ι n L

-- The legs of the wedge meet the endpoints of the necklace.
example (n : ℕ) (L : List ℕ) :
    (necklaceHead.{u} n L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      necklaceSubcomplexSrc (n :: L) :=
  necklaceHead_app_obj₀Equiv_symm_zero n L

example (n : ℕ) (L : List ℕ) :
    (necklaceTail.{u} n L).app (op ⦋0⦌) (necklaceSubcomplexTgt L) =
      necklaceSubcomplexTgt (n :: L) :=
  necklaceTail_app_necklaceSubcomplexTgt n L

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

example (a b : ℕ) :
    innerAnodyneExtensions (segmentFace.{u} 0 a (a + b) ⊔ segmentFace a b (a + b)).ι :=
  innerAnodyneExtensions_segmentFace_sup a b

example (L : List ℕ) : innerAnodyneExtensions (necklaceSubcomplex.{u} L).ι :=
  innerAnodyneExtensions_necklaceSubcomplex_ι L

example (T : NecklaceShape.{u}) : innerAnodyneExtensions (necklaceInclusion T).hom :=
  innerAnodyneExtensions_necklaceInclusion T

-- The inclusion sends the endpoints of the necklace to `0` and `N`.
example (T : NecklaceShape.{u}) :
    (necklaceInclusion T).hom.app (op ⦋0⦌) (necklaceShape T).src = stdSimplex.obj₀Equiv.symm 0 :=
  (necklaceInclusion T).map_src

example (T : NecklaceShape.{u}) :
    (necklaceInclusion T).hom.app (op ⦋0⦌) (necklaceShape T).tgt =
      stdSimplex.obj₀Equiv.symm (Fin.last T.dim) :=
  (necklaceInclusion T).map_tgt

-- The hypothesis `hreal` of HHR Proposition 6.9 for the necklace family.
example : ∀ T : NecklaceShape.{u},
    IsCategoricalInterval (necklaceShape T).toSSet (necklaceShape T).src (necklaceShape T).tgt :=
  isCategoricalInterval_necklaceShape

-- Intervals stay intervals along inner anodyne maps, for instance into a quasicategory.
example (T : NecklaceShape.{u}) {Y : SSet.{u}} (j : necklace T ⟶ Y)
    (hj : innerAnodyneExtensions j) :
    IsCategoricalInterval Y (j.app (op ⦋0⦌) (necklaceShape T).src)
      (j.app (op ⦋0⦌) (necklaceShape T).tgt) :=
  (isCategoricalInterval_necklaceShape T).map hj rfl rfl

end

end NecklacesImportTests
