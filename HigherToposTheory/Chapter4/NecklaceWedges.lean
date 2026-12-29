module

public import HigherToposTheory.Chapter4.Necklaces

/-!
# Necklace wedges

This module concatenates necklaces and builds the wedge functor on the categories of necklaces in
a simplicial set. It is unit C (U2a) of the Dugger–Spivak route to HTT Proposition 2.2.4.1 (hub
issue #1903, tracker hub issue #1871) and is not a statement of HTT. Dugger and Spivak,
*Rigidification of quasi-categories* (arXiv:0910.0814), build a simplicial category from the
necklaces in `K`: its mapping space from `a` to `b` is a colimit over the necklaces in `K` from
`a` to `b`, and its composition (their (4.2)) joins a necklace from `a` to `b` and a necklace
from `b` to `c` at `b`. That join is the wedge functor constructed here. Their Proposition 4.3
identifies this simplicial category with the rigidification `C[K]`, and their Corollary 4.4
interprets the isomorphism as a description of the simplices of `C[K](a, b)` by necklaces in `K`.
Like `HigherToposTheory.Chapter4.Necklaces`, the module is Book-local and is a candidate for
moving to lean-formalizations together with `DoublyPointedSSet`.

## The necklace of a concatenation

For lists of bead dimensions `L` and `L'` with sums `a` and `b`, the necklace of `L ++ L'` inside
`Δ[a + b]` is the union of the necklace of `L` on the segment `[0, a]` and the necklace of `L'`
translated to `[a, a + b]` (`necklaceSubcomplex_append`). The two parts meet in the vertex `a`
(`necklaceSubcomplex_append_inf`). As for `isPushout_necklaceSubcomplex_cons`, the two parts and
their intersection form a bicartesian square of subcomplexes, and Mathlib's
`Subcomplex.BicartSq.isPushout` makes the necklace of `L ++ L'` the pushout of the two
necklaces along the last vertex of the first and the first vertex of the second
(`isPushout_necklaceSubcomplex_append`). The cons case is the special case of a single bead.

## Shapes and the wedge inclusions

`NecklaceShape.append T T'` concatenates the beads, so that its necklace is the wedge `T ∨ T'`.
Dimensions add (`NecklaceShape.dim_append`). The empty shape is a unit and concatenation is
associative as equalities of shapes; the left unit law holds by definition.

The inclusions `NecklaceShape.wedgeInl` and `NecklaceShape.wedgeInr` of the two parts preserve the
first and the last vertex respectively, and meet in the joint (`wedgeInl_app_tgt`). The wedge is
their pushout (`NecklaceShape.isPushout_wedge`).

The maps of simplicial sets in this module are stated between the simplicial sets
`(necklaceShape T).toSSet`, which are the necklaces `necklace T` by definition. In this form they
compose with the maps of doubly pointed necklaces. The lemmas `necklaceShape_toSSet`,
`necklaceShape_src` and `necklaceShape_tgt` of `HigherToposTheory.Chapter4.Necklaces`, which
unfold these objects, are not simp lemmas, so `simp` keeps the composites in this form. Since
`necklaceShape` is implicit-reducible, `simp` still matches these objects with `necklace T` in
implicit arguments.

## The wedge of maps

For doubly pointed maps `f : T ⟶ (K, a, b)` and `g : T' ⟶ (K, b, c)`, the wedge
`NecklaceShape.wedgeDesc f g : T ∨ T' ⟶ (K, a, c)` is the map out of the pushout that restricts to
`f` and `g` (`wedgeInl_wedgeDesc_hom`, `wedgeInr_wedgeDesc_hom`). Maps out of a wedge are
determined by their restrictions (`NecklaceShape.wedge_ext`), and the wedge is natural in `K`
(`wedgeDesc_comp_homMk`). Maps of necklaces `u : T₁ ⟶ T₂` and `v : T₁' ⟶ T₂'` wedge to
`NecklaceShape.wedgeMap u v : T₁ ∨ T₁' ⟶ T₂ ∨ T₂'`. This is functorial and compatible with
`wedgeDesc` (`wedgeMap_wedgeDesc`).

## Units and associativity

`NecklaceShape.nilPoint K a` is the empty necklace at the vertex `a`. The inclusions of `T` into
`nil ∨ T` and `T ∨ nil` are cobase changes of the isomorphism of `Δ[0]` onto the empty necklace
`nil`, so they are isomorphisms. Their inverses are the unitors `NecklaceShape.nilWedgeIso` and
`NecklaceShape.wedgeNilIso`. The associator `NecklaceShape.wedgeAssocIso` is the identity on each
of the three parts. All three are natural and compatible with `wedgeDesc`, and they satisfy the
triangle identity (`NecklaceShape.wedgeAssocIso_triangle`) and the pentagon identity
(`NecklaceShape.wedgeAssocIso_pentagon`).

## The wedge functor

Write `Nec(K, a, b)` for the category `ShapedOver necklaceShape (K, a, b)` of necklaces in `K`
from `a` to `b`. `necklaceWedgeFunctor K a b c : Nec(K, a, b) × Nec(K, b, c) ⥤ Nec(K, a, c)`
wedges necklaces and maps of necklaces over `K`. With the unit `necklaceWedgeUnit K a`, it has
the unitors `necklaceWedgeLeftUnitor` and `necklaceWedgeRightUnitor` and the associator
`necklaceWedgeAssociator`, as natural isomorphisms. Their components are the unitors and the
associator of shapes (`necklaceWedgeLeftUnitor_hom_app_hom_left` and its companions), so
`ShapedOver.hom_ext` reduces their triangle and pentagon identities to those of shapes. A map
`φ : K ⟶ K'` commutes with the wedge functors up to the isomorphism `necklaceWedgeFunctorMapIso`,
whose components are identities of shapes.
-/

public section

open CategoryTheory Limits Opposite SSet
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Segments -/

/-- The segment `[0, m]` of `⦋m⦌` is all of `⦋m⦌`. -/
private theorem subinterval_zero_self (m : ℕ) (h : 0 + m ≤ m) : subinterval 0 m h = 𝟙 ⦋m⦌ := by
  ext i
  simp

/-- Composing translations of segments, with the offset given up to equality. -/
private theorem stdSimplex_map_subinterval_comp {j k m M N : ℕ} (h₁ : k + m ≤ M) (h₂ : j + M ≤ N)
    {k' : ℕ} (hk : j + k = k') (h₃ : k' + m ≤ N) :
    stdSimplex.{u}.map (subinterval k m h₁) ≫ stdSimplex.map (subinterval j M h₂) =
      stdSimplex.map (subinterval k' m h₃) := by
  subst hk
  rw [← Functor.map_comp, subinterval_comp]

private theorem subcomplex_image_sup {X Y : SSet.{u}} (A B : X.Subcomplex) (f : X ⟶ Y) :
    (A ⊔ B).image f = A.image f ⊔ B.image f :=
  le_antisymm
    ((Subcomplex.image_le_iff _ _ _).2 (sup_le ((Subcomplex.image_le_iff _ _ _).1 le_sup_left)
      ((Subcomplex.image_le_iff _ _ _).1 le_sup_right)))
    (sup_le (Subcomplex.image_monotone _ le_sup_left) (Subcomplex.image_monotone _ le_sup_right))

/-! ### The necklace of a concatenation -/

/-- **The necklace of `L ++ L'` is the union of its two parts**: the necklace of `L` on the
segment `[0, a]` and the necklace of `L'` translated to `[a, a + b]`, where `a` and `b` are the
sums of `L` and `L'`. -/
theorem necklaceSubcomplex_append (L L' : List ℕ) :
    necklaceSubcomplex.{u} (L ++ L') =
      (necklaceSubcomplex L).image (stdSimplex.map (subinterval 0 L.sum (by simp))) ⊔
        (necklaceSubcomplex L').image (stdSimplex.map (subinterval L.sum L'.sum (by simp))) := by
  induction L with
  | nil =>
    change necklaceSubcomplex L' =
      (⊤ : (Δ[0] : SSet.{u}).Subcomplex).image
          (stdSimplex.map (subinterval (n := L'.sum) 0 0 (by simp))) ⊔
        (necklaceSubcomplex L').image (stdSimplex.map (subinterval (n := L'.sum) 0 L'.sum
          (by simp)))
    rw [subinterval_zero_self, CategoryTheory.Functor.map_id, Subcomplex.image_id,
      Subcomplex.image_top, range_subinterval]
    exact (sup_eq_right.2 (segmentFace_zero_le_necklaceSubcomplex L')).symm
  | cons n L ih =>
    change segmentFace 0 n (n + (L ++ L').sum) ⊔ (necklaceSubcomplex (L ++ L')).image
        (stdSimplex.map (subinterval n (L ++ L').sum le_rfl)) =
      (segmentFace 0 n (n + L.sum) ⊔
          (necklaceSubcomplex L).image (stdSimplex.map (subinterval n L.sum le_rfl))).image
          (stdSimplex.map (subinterval (n := n + (L ++ L').sum) 0 (n + L.sum) (by
            simp only [List.sum_append]; omega))) ⊔
        (necklaceSubcomplex L').image
          (stdSimplex.map (subinterval (n := n + (L ++ L').sum) (n + L.sum) L'.sum (by
            simp only [List.sum_append]; omega)))
    rw [ih, subcomplex_image_sup, ← Subcomplex.image_comp, ← Subcomplex.image_comp,
      subcomplex_image_sup, ← Subcomplex.image_comp, segmentFace_image _ _ _ _ _ (by omega)]
    rw [stdSimplex_map_subinterval_comp _ _ (Nat.add_zero n),
      stdSimplex_map_subinterval_comp _ _ rfl, stdSimplex_map_subinterval_comp _ _ (Nat.zero_add n)]
    · exact (sup_assoc _ _ _).symm
    · simp only [List.sum_append]
      omega

/-- The two parts of the necklace of `L ++ L'` meet in the joint, the vertex `a` (the sum of
`L`). -/
theorem necklaceSubcomplex_append_inf (L L' : List ℕ) :
    (necklaceSubcomplex.{u} L).image
        (stdSimplex.map (subinterval (n := (L ++ L').sum) 0 L.sum (by simp))) ⊓
      (necklaceSubcomplex L').image
        (stdSimplex.map (subinterval (n := (L ++ L').sum) L.sum L'.sum (by simp))) =
      segmentFace L.sum 0 (L ++ L').sum := by
  apply le_antisymm
  · rw [← segmentFace_inf_segmentFace L.sum L'.sum, ← range_subinterval 0 L.sum _ (by simp),
      ← range_subinterval L.sum L'.sum _ (by simp)]
    exact inf_le_inf (Subcomplex.image_le_range _ _) (Subcomplex.image_le_range _ _)
  · refine le_inf ?_ ?_
    · have h := segmentFace_image.{u} 0 L.sum 0 L.sum (L ++ L').sum (by omega) (by simp)
      simp only [Nat.zero_add] at h
      rw [← h]
      exact Subcomplex.image_monotone _ (segmentFace_last_le_necklaceSubcomplex L)
    · have h := segmentFace_image.{u} L.sum 0 0 L'.sum (L ++ L').sum (by omega) (by simp)
      simp only [Nat.add_zero] at h
      rw [← h]
      exact Subcomplex.image_monotone _ (segmentFace_zero_le_necklaceSubcomplex L')

/-- A translation of segments on vertices. -/
private theorem stdSimplex_map_subinterval_app_obj₀Equiv_symm (k m n : ℕ) (h : k + m ≤ n)
    (i : Fin (m + 1)) :
    (stdSimplex.{u}.map (subinterval k m h)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      stdSimplex.obj₀Equiv.symm ⟨k + i, by omega⟩ := by
  apply stdSimplex.obj₀Equiv.injective
  apply Fin.ext
  rw [stdSimplex.obj₀Equiv_apply, stdSimplex_map_subinterval_app_apply]
  rfl

/-- The necklace of `L` as the first part of the necklace of `L ++ L'`. -/
@[expose] def necklaceAppendInl (L L' : List ℕ) :
    (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ (necklaceSubcomplex.{u} (L ++ L') : SSet.{u}) :=
  Subcomplex.lift ((necklaceSubcomplex L).ι ≫ stdSimplex.map (subinterval 0 L.sum (by simp))) (by
    rw [Subcomplex.range_comp, necklaceSubcomplex_append]
    exact le_sup_of_le_left (Subcomplex.image_monotone _ (Subfunctor.range_ι _).le))

/-- The necklace of `L'`, translated by the sum of `L`, as the second part of the necklace of
`L ++ L'`. -/
@[expose] def necklaceAppendInr (L L' : List ℕ) :
    (necklaceSubcomplex.{u} L' : SSet.{u}) ⟶ (necklaceSubcomplex.{u} (L ++ L') : SSet.{u}) :=
  Subcomplex.lift
    ((necklaceSubcomplex L').ι ≫ stdSimplex.map (subinterval L.sum L'.sum (by simp))) (by
      rw [Subcomplex.range_comp, necklaceSubcomplex_append]
      exact le_sup_of_le_right (Subcomplex.image_monotone _ (Subfunctor.range_ι _).le))

@[reassoc (attr := simp)]
theorem necklaceAppendInl_ι (L L' : List ℕ) :
    necklaceAppendInl.{u} L L' ≫ (necklaceSubcomplex (L ++ L')).ι =
      (necklaceSubcomplex L).ι ≫ stdSimplex.map (subinterval 0 L.sum (by simp)) :=
  rfl

@[reassoc (attr := simp)]
theorem necklaceAppendInr_ι (L L' : List ℕ) :
    necklaceAppendInr.{u} L L' ≫ (necklaceSubcomplex (L ++ L')).ι =
      (necklaceSubcomplex L').ι ≫ stdSimplex.map (subinterval L.sum L'.sum (by simp)) :=
  rfl

/-- The first part starts at the first vertex of the necklace of `L ++ L'`. -/
@[simp]
theorem necklaceAppendInl_app_src (L L' : List ℕ) :
    dsimp% (necklaceAppendInl.{u} L L').app (op ⦋0⦌) (necklaceSubcomplexSrc L) =
      necklaceSubcomplexSrc (L ++ L') := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- The second part ends at the last vertex of the necklace of `L ++ L'`. -/
@[simp]
theorem necklaceAppendInr_app_tgt (L L' : List ℕ) :
    dsimp% (necklaceAppendInr.{u} L L').app (op ⦋0⦌) (necklaceSubcomplexTgt L') =
      necklaceSubcomplexTgt (L ++ L') := by
  apply Subtype.ext
  change (stdSimplex.map (subinterval (n := (L ++ L').sum) L.sum L'.sum (by simp))).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (Fin.last _)) = stdSimplex.obj₀Equiv.symm (Fin.last _)
  rw [stdSimplex_map_subinterval_app_obj₀Equiv_symm]
  congr 1
  ext
  simp

/-- The two parts meet in the joint: the last vertex of the first part is the first vertex of
the second part. -/
@[simp]
theorem necklaceAppendInl_app_tgt (L L' : List ℕ) :
    dsimp% (necklaceAppendInl.{u} L L').app (op ⦋0⦌) (necklaceSubcomplexTgt L) =
      (necklaceAppendInr L L').app (op ⦋0⦌) (necklaceSubcomplexSrc L') := by
  apply Subtype.ext
  change (stdSimplex.map (subinterval (n := (L ++ L').sum) 0 L.sum (by simp))).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (Fin.last _)) =
      (stdSimplex.map (subinterval (n := (L ++ L').sum) L.sum L'.sum (by simp))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
  rw [stdSimplex_map_subinterval_app_obj₀Equiv_symm, stdSimplex_map_subinterval_app_obj₀Equiv_symm]
  congr 1
  ext
  simp

/-- **Necklaces of concatenations are wedges** (HHR Definition 6.1). The necklace of `L ++ L'`
is the pushout of the necklaces of `L` and `L'`, glued along the last vertex of the first and
the first vertex of the second. This generalizes `isPushout_necklaceSubcomplex_cons`, where `L`
is a single bead. -/
theorem isPushout_necklaceSubcomplex_append (L L' : List ℕ) :
    IsPushout (SSet.const (necklaceSubcomplexTgt L) : (Δ[0] : SSet.{u}) ⟶ _)
      (SSet.const (necklaceSubcomplexSrc L')) (necklaceAppendInl L L')
      (necklaceAppendInr L L') := by
  let f₁ := stdSimplex.{u}.map (subinterval (n := (L ++ L').sum) 0 L.sum (by simp))
  let f₂ := stdSimplex.{u}.map (subinterval (n := (L ++ L').sum) L.sum L'.sum (by simp))
  let A := (necklaceSubcomplex.{u} L).image f₁
  let B := (necklaceSubcomplex.{u} L').image f₂
  have hAB : A ⊓ B = segmentFace L.sum 0 (L ++ L').sum := necklaceSubcomplex_append_inf L L'
  have : Mono ((necklaceSubcomplex.{u} L).toImage f₁) :=
    mono_of_mono_fac (Subcomplex.toImage_ι _ _)
  have : IsIso ((necklaceSubcomplex.{u} L).toImage f₁) := isIso_of_mono_of_epi _
  have : Mono ((necklaceSubcomplex.{u} L').toImage f₂) :=
    mono_of_mono_fac (Subcomplex.toImage_ι _ _)
  have : IsIso ((necklaceSubcomplex.{u} L').toImage f₂) := isIso_of_mono_of_epi _
  have sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  refine sq.isPushout.of_iso
    (Subcomplex.eqToIso hAB ≪≫ (segmentFaceIso L.sum 0 _ (by simp)).symm)
    (asIso ((necklaceSubcomplex.{u} L).toImage f₁)).symm
    (asIso ((necklaceSubcomplex.{u} L').toImage f₂)).symm
    (Subcomplex.eqToIso (necklaceSubcomplex_append L L').symm) ?_ ?_ ?_ ?_
  · apply (cancel_mono ((necklaceSubcomplex.{u} L).ι ≫ f₁)).1
    simp only [Iso.symm_hom, Iso.trans_hom, Category.assoc, asIso_inv]
    rw [const_necklaceSubcomplexTgt_ι_assoc, stdSimplex_map_subinterval_comp _ _ (Nat.zero_add _)
        (by simp), ← Subcomplex.toImage_ι, IsIso.inv_hom_id_assoc, Subcomplex.homOfLE_ι,
      ← segmentFaceIso_hom_ι, Iso.inv_hom_id_assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  · apply (cancel_mono ((necklaceSubcomplex.{u} L').ι ≫ f₂)).1
    simp only [Iso.symm_hom, Iso.trans_hom, Category.assoc, asIso_inv]
    rw [const_necklaceSubcomplexSrc_ι_assoc, stdSimplex_map_subinterval_comp _ _ (Nat.add_zero _)
        (by simp), ← Subcomplex.toImage_ι, IsIso.inv_hom_id_assoc, Subcomplex.homOfLE_ι,
      ← segmentFaceIso_hom_ι, Iso.inv_hom_id_assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  · apply (cancel_mono (necklaceSubcomplex.{u} (L ++ L')).ι).1
    simp only [Iso.symm_hom, Category.assoc, asIso_inv, necklaceAppendInl_ι]
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι,
      ← Subcomplex.toImage_ι, IsIso.inv_hom_id_assoc]
  · apply (cancel_mono (necklaceSubcomplex.{u} (L ++ L')).ι).1
    simp only [Iso.symm_hom, Category.assoc, asIso_inv, necklaceAppendInr_ι]
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι,
      ← Subcomplex.toImage_ι, IsIso.inv_hom_id_assoc]

/-! ### Concatenating shapes -/

namespace NecklaceShape

/-- The concatenation of two shapes: the beads of `T` followed by the beads of `T'`. Its
necklace is the wedge `T ∨ T'`, which glues the last vertex of `T` to the first vertex of
`T'`. -/
abbrev append (T T' : NecklaceShape.{u}) : NecklaceShape.{u} :=
  ⟨T.beads ++ T'.beads, fun n hn ↦ (List.mem_append.1 hn).elim (T.pos n) (T'.pos n)⟩

theorem beads_append (T T' : NecklaceShape.{u}) : (T.append T').beads = T.beads ++ T'.beads :=
  rfl

/-- The dimension of a wedge is the sum of the dimensions. -/
theorem dim_append (T T' : NecklaceShape.{u}) : (T.append T').dim = T.dim + T'.dim :=
  List.sum_append

/-- The empty necklace is a left unit for concatenation, definitionally. -/
theorem nil_append (T : NecklaceShape.{u}) : nil.append T = T :=
  rfl

/-- The empty necklace is a right unit for concatenation. -/
theorem append_nil (T : NecklaceShape.{u}) : T.append nil = T :=
  NecklaceShape.ext (List.append_nil _)

/-- Concatenation is associative. -/
theorem append_assoc (T₁ T₂ T₃ : NecklaceShape.{u}) :
    (T₁.append T₂).append T₃ = T₁.append (T₂.append T₃) :=
  NecklaceShape.ext (List.append_assoc _ _ _)

/-- Prepending a bead is concatenation with a single bead. -/
theorem cons_eq_append (n : ℕ) (hn : 0 < n) (T : NecklaceShape.{u}) :
    cons n hn T = (bead n hn).append T :=
  rfl

/-! ### The wedge inclusions

The maps below are stated between the simplicial sets `(necklaceShape T).toSSet`, which are the
necklaces `necklace T`, so that they compose with the maps of doubly pointed necklaces. -/

variable (T T' : NecklaceShape.{u})

/-- The inclusion of the first part `T` into the wedge `T ∨ T'`. -/
@[expose] def wedgeInl : (necklaceShape T).toSSet ⟶ (necklaceShape (T.append T')).toSSet :=
  necklaceAppendInl T.beads T'.beads

/-- The inclusion of the second part `T'` into the wedge `T ∨ T'`. -/
@[expose] def wedgeInr : (necklaceShape T').toSSet ⟶ (necklaceShape (T.append T')).toSSet :=
  necklaceAppendInr T.beads T'.beads

/-- The first part starts at the first vertex of the wedge. -/
theorem wedgeInl_app_src :
    (wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).src = (necklaceShape (T.append T')).src :=
  necklaceAppendInl_app_src _ _

/-- The second part ends at the last vertex of the wedge. -/
theorem wedgeInr_app_tgt :
    (wedgeInr T T').app (op ⦋0⦌) (necklaceShape T').tgt = (necklaceShape (T.append T')).tgt :=
  necklaceAppendInr_app_tgt _ _

/-- The two parts meet in the joint of the wedge: the last vertex of `T` is the first vertex of
`T'`. -/
theorem wedgeInl_app_tgt :
    (wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).tgt =
      (wedgeInr T T').app (op ⦋0⦌) (necklaceShape T').src :=
  necklaceAppendInl_app_tgt _ _

/-- **The wedge `T ∨ T'` is a pushout** (HHR Definition 6.1): it glues the last vertex of `T` to
the first vertex of `T'`. -/
theorem isPushout_wedge :
    IsPushout (SSet.const (necklaceShape T).tgt : (Δ[0] : SSet.{u}) ⟶ (necklaceShape T).toSSet)
      (SSet.const (necklaceShape T').src) (wedgeInl T T') (wedgeInr T T') :=
  isPushout_necklaceSubcomplex_append _ _

variable {T T'}

/-- Maps out of a wedge are determined by their restrictions to the two parts. -/
theorem wedge_hom_ext {X : SSet.{u}} {φ ψ : (necklaceShape (T.append T')).toSSet ⟶ X}
    (h₁ : wedgeInl T T' ≫ φ = wedgeInl T T' ≫ ψ) (h₂ : wedgeInr T T' ≫ φ = wedgeInr T T' ≫ ψ) :
    φ = ψ :=
  (isPushout_wedge T T').hom_ext h₁ h₂

/-- The map out of a wedge given by maps out of the two parts that agree on the joint. -/
@[expose] def wedgeDescHom {X : SSet.{u}} (f : (necklaceShape T).toSSet ⟶ X)
    (g : (necklaceShape T').toSSet ⟶ X)
    (h : f.app (op ⦋0⦌) (necklaceShape T).tgt = g.app (op ⦋0⦌) (necklaceShape T').src) :
    (necklaceShape (T.append T')).toSSet ⟶ X :=
  (isPushout_wedge T T').desc f g (by rw [SSet.const_comp, SSet.const_comp, h])

@[reassoc (attr := simp)]
theorem wedgeInl_wedgeDescHom {X : SSet.{u}} (f : (necklaceShape T).toSSet ⟶ X)
    (g : (necklaceShape T').toSSet ⟶ X)
    (h : f.app (op ⦋0⦌) (necklaceShape T).tgt = g.app (op ⦋0⦌) (necklaceShape T').src) :
    wedgeInl T T' ≫ wedgeDescHom f g h = f :=
  (isPushout_wedge T T').inl_desc _ _ _

@[reassoc (attr := simp)]
theorem wedgeInr_wedgeDescHom {X : SSet.{u}} (f : (necklaceShape T).toSSet ⟶ X)
    (g : (necklaceShape T').toSSet ⟶ X)
    (h : f.app (op ⦋0⦌) (necklaceShape T).tgt = g.app (op ⦋0⦌) (necklaceShape T').src) :
    wedgeInr T T' ≫ wedgeDescHom f g h = g :=
  (isPushout_wedge T T').inr_desc _ _ _

theorem wedgeDescHom_app_src {X : SSet.{u}} (f : (necklaceShape T).toSSet ⟶ X)
    (g : (necklaceShape T').toSSet ⟶ X)
    (h : f.app (op ⦋0⦌) (necklaceShape T).tgt = g.app (op ⦋0⦌) (necklaceShape T').src) :
    (wedgeDescHom f g h).app (op ⦋0⦌) (necklaceShape (T.append T')).src =
      f.app (op ⦋0⦌) (necklaceShape T).src := by
  rw [← wedgeInl_app_src, ← NatTrans.comp_app_apply, wedgeInl_wedgeDescHom]

theorem wedgeDescHom_app_tgt {X : SSet.{u}} (f : (necklaceShape T).toSSet ⟶ X)
    (g : (necklaceShape T').toSSet ⟶ X)
    (h : f.app (op ⦋0⦌) (necklaceShape T).tgt = g.app (op ⦋0⦌) (necklaceShape T').src) :
    (wedgeDescHom f g h).app (op ⦋0⦌) (necklaceShape (T.append T')).tgt =
      g.app (op ⦋0⦌) (necklaceShape T').tgt := by
  rw [← wedgeInr_app_tgt, ← NatTrans.comp_app_apply, wedgeInr_wedgeDescHom]

/-! ### The wedge of doubly pointed maps -/

section Desc

variable {K : SSet.{u}} {a b c : K _⦋0⦌}

/-- **The wedge of doubly pointed maps.** For `f : T ⟶ (K, a, b)` and `g : T' ⟶ (K, b, c)`, the
map `f ∨ g : T ∨ T' ⟶ (K, a, c)` out of the pushout `T ∨ T'` that is `f` on `T` and `g` on
`T'`. -/
@[expose] def wedgeDesc (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    necklaceShape (T.append T') ⟶ ⟨K, a, c⟩ :=
  DoublyPointedSSet.homMk (wedgeDescHom f.hom g.hom (f.map_tgt.trans g.map_src.symm))
    ((wedgeDescHom_app_src _ _ _).trans f.map_src) ((wedgeDescHom_app_tgt _ _ _).trans g.map_tgt)

theorem wedgeDesc_hom (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    (wedgeDesc f g).hom = wedgeDescHom f.hom g.hom (f.map_tgt.trans g.map_src.symm) :=
  rfl

/-- The wedge `f ∨ g` restricts to `f` on the first part. -/
@[reassoc (attr := simp)]
theorem wedgeInl_wedgeDesc_hom (f : necklaceShape T ⟶ ⟨K, a, b⟩)
    (g : necklaceShape T' ⟶ ⟨K, b, c⟩) : wedgeInl T T' ≫ (wedgeDesc f g).hom = f.hom :=
  wedgeInl_wedgeDescHom _ _ (f.map_tgt.trans g.map_src.symm)

/-- The wedge `f ∨ g` restricts to `g` on the second part. -/
@[reassoc (attr := simp)]
theorem wedgeInr_wedgeDesc_hom (f : necklaceShape T ⟶ ⟨K, a, b⟩)
    (g : necklaceShape T' ⟶ ⟨K, b, c⟩) : wedgeInr T T' ≫ (wedgeDesc f g).hom = g.hom :=
  wedgeInr_wedgeDescHom _ _ (f.map_tgt.trans g.map_src.symm)

/-- Doubly pointed maps out of a wedge are determined by their restrictions to the two parts. -/
theorem wedge_ext {X : DoublyPointedSSet.{u}} {φ ψ : necklaceShape (T.append T') ⟶ X}
    (h₁ : wedgeInl T T' ≫ φ.hom = wedgeInl T T' ≫ ψ.hom)
    (h₂ : wedgeInr T T' ≫ φ.hom = wedgeInr T T' ≫ ψ.hom) : φ = ψ :=
  DoublyPointedSSet.hom_ext (wedge_hom_ext h₁ h₂)

/-- The wedge `f ∨ g` is the only map restricting to `f` and `g`. -/
theorem eq_wedgeDesc {f : necklaceShape T ⟶ ⟨K, a, b⟩} {g : necklaceShape T' ⟶ ⟨K, b, c⟩}
    {φ : necklaceShape (T.append T') ⟶ ⟨K, a, c⟩} (h₁ : wedgeInl T T' ≫ φ.hom = f.hom)
    (h₂ : wedgeInr T T' ≫ φ.hom = g.hom) : φ = wedgeDesc f g :=
  wedge_ext (by rw [h₁, wedgeInl_wedgeDesc_hom]) (by rw [h₂, wedgeInr_wedgeDesc_hom])

/-- The wedge is natural in the target: composing `f ∨ g` with a map `φ : K ⟶ K'` gives the
wedge of the composites. -/
theorem wedgeDesc_comp_homMk {K' : SSet.{u}} (φ : K ⟶ K') (f : necklaceShape T ⟶ ⟨K, a, b⟩)
    (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    wedgeDesc f g ≫ DoublyPointedSSet.homMk (Y := ⟨K', φ.app _ a, φ.app _ c⟩) φ rfl rfl =
      wedgeDesc (f ≫ DoublyPointedSSet.homMk (Y := ⟨K', φ.app _ a, φ.app _ b⟩) φ rfl rfl)
        (g ≫ DoublyPointedSSet.homMk (Y := ⟨K', φ.app _ b, φ.app _ c⟩) φ rfl rfl) :=
  wedge_ext (by simp) (by simp)

end Desc

/-! ### The wedge of maps of necklaces -/

section Map

variable {T₁ T₂ T₃ T₁' T₂' T₃' : NecklaceShape.{u}}

/-- **The wedge of maps of necklaces.** Doubly pointed maps `u : T₁ ⟶ T₂` and `v : T₁' ⟶ T₂'`
induce `u ∨ v : T₁ ∨ T₁' ⟶ T₂ ∨ T₂'`, which is `u` on the first part and `v` on the second. -/
@[expose] def wedgeMap (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (v : necklaceShape T₁' ⟶ necklaceShape T₂') :
    necklaceShape (T₁.append T₁') ⟶ necklaceShape (T₂.append T₂') :=
  DoublyPointedSSet.homMk
    (wedgeDescHom (u.hom ≫ wedgeInl T₂ T₂') (v.hom ≫ wedgeInr T₂ T₂') (by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, u.map_tgt, v.map_src,
        wedgeInl_app_tgt]))
    (by rw [wedgeDescHom_app_src, NatTrans.comp_app_apply, u.map_src, wedgeInl_app_src])
    (by rw [wedgeDescHom_app_tgt, NatTrans.comp_app_apply, v.map_tgt, wedgeInr_app_tgt])

@[reassoc (attr := simp)]
theorem wedgeInl_wedgeMap_hom (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (v : necklaceShape T₁' ⟶ necklaceShape T₂') :
    wedgeInl T₁ T₁' ≫ (wedgeMap u v).hom = u.hom ≫ wedgeInl T₂ T₂' := by
  rw [wedgeMap, DoublyPointedSSet.homMk_hom, wedgeInl_wedgeDescHom]

@[reassoc (attr := simp)]
theorem wedgeInr_wedgeMap_hom (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (v : necklaceShape T₁' ⟶ necklaceShape T₂') :
    wedgeInr T₁ T₁' ≫ (wedgeMap u v).hom = v.hom ≫ wedgeInr T₂ T₂' := by
  rw [wedgeMap, DoublyPointedSSet.homMk_hom, wedgeInr_wedgeDescHom]

@[simp]
theorem wedgeMap_id (T T' : NecklaceShape.{u}) :
    wedgeMap (𝟙 (necklaceShape T)) (𝟙 (necklaceShape T')) = 𝟙 _ :=
  wedge_ext (by simp) (by simp)

theorem wedgeMap_comp (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (u' : necklaceShape T₂ ⟶ necklaceShape T₃) (v : necklaceShape T₁' ⟶ necklaceShape T₂')
    (v' : necklaceShape T₂' ⟶ necklaceShape T₃') :
    wedgeMap (u ≫ u') (v ≫ v') = wedgeMap u v ≫ wedgeMap u' v' :=
  wedge_ext (by simp) (by simp)

/-- Precomposing a wedge of maps with a wedge of maps of necklaces. -/
@[reassoc (attr := simp)]
theorem wedgeMap_wedgeDesc {K : SSet.{u}} {a b c : K _⦋0⦌}
    (u : necklaceShape T₁ ⟶ necklaceShape T₂) (v : necklaceShape T₁' ⟶ necklaceShape T₂')
    (f : necklaceShape T₂ ⟶ ⟨K, a, b⟩) (g : necklaceShape T₂' ⟶ ⟨K, b, c⟩) :
    wedgeMap u v ≫ wedgeDesc f g = wedgeDesc (u ≫ f) (v ≫ g) :=
  wedge_ext (by simp) (by simp)

end Map

/-! ### Units -/

/-- The empty necklace at a vertex `a` of `K`: the doubly pointed map from the point to
`(K, a, a)`. It is the unit for the wedge of maps. -/
@[expose] def nilPoint (K : SSet.{u}) (a : K _⦋0⦌) : necklaceShape nil ⟶ ⟨K, a, a⟩ :=
  DoublyPointedSSet.homMk (SSet.const a)
    (by have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _; simp [this])
    (by have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _; simp [this])

@[simp]
theorem nilPoint_hom (K : SSet.{u}) (a : K _⦋0⦌) : (nilPoint K a).hom = SSet.const a :=
  rfl

/-- A map from the point to a simplicial set with a monomorphism to the point is an
isomorphism. -/
private theorem isIso_of_mono_to_point {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X)
    (ι : X ⟶ Δ[0]) [Mono ι] : IsIso f := by
  have h : f ≫ ι = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨ι, h, ?_⟩⟩
  apply (cancel_mono ι).1
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]

/-- The point `Δ[0]` maps isomorphically onto the empty necklace. -/
private theorem isIso_const_nil (x : (necklaceShape nil.{u}).toSSet _⦋0⦌) :
    IsIso (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (necklaceShape nil).toSSet) :=
  @isIso_of_mono_to_point _ _ (necklaceSubcomplex.{u} []).ι
    (inferInstanceAs (Mono (necklaceSubcomplex.{u} []).ι))

/-- The inclusion of `T` into `∅ ∨ T` is an isomorphism: it is the cobase change of the
isomorphism `Δ[0] ⟶ ∅`. -/
instance isIso_wedgeInr_nil (T : NecklaceShape.{u}) : IsIso (wedgeInr nil T) :=
  have := isIso_const_nil (necklaceShape nil.{u}).tgt
  (isPushout_wedge nil T).isIso_inr_of_isIso

/-- The inclusion of `T` into `T ∨ ∅` is an isomorphism. -/
instance isIso_wedgeInl_nil (T : NecklaceShape.{u}) : IsIso (wedgeInl T nil) :=
  have := isIso_const_nil (necklaceShape nil.{u}).src
  (isPushout_wedge T nil).isIso_inl_of_isIso

/-- A doubly pointed map whose map of simplicial sets is an isomorphism is an isomorphism. -/
private def isoOfIsIsoHom {X Y : DoublyPointedSSet.{u}} (f : X ⟶ Y) [IsIso f.hom] : X ≅ Y where
  hom := f
  inv := DoublyPointedSSet.homMk (inv f.hom)
    (by rw [← f.map_src]; exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) X.src) (IsIso.hom_inv_id f.hom))
    (by rw [← f.map_tgt]; exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) X.tgt) (IsIso.hom_inv_id f.hom))
  hom_inv_id := DoublyPointedSSet.hom_ext (IsIso.hom_inv_id f.hom)
  inv_hom_id := DoublyPointedSSet.hom_ext (IsIso.inv_hom_id f.hom)

/-- **The left unitor of the wedge**: `∅ ∨ T ≅ T`. Its inverse is the inclusion of `T`. -/
def nilWedgeIso (T : NecklaceShape.{u}) : necklaceShape (nil.append T) ≅ necklaceShape T :=
  (isoOfIsIsoHom (DoublyPointedSSet.homMk (Y := necklaceShape (nil.append T)) (wedgeInr nil T)
    (by rw [← wedgeInl_app_tgt]; exact wedgeInl_app_src nil T) (wedgeInr_app_tgt nil T))).symm

/-- **The right unitor of the wedge**: `T ∨ ∅ ≅ T`. Its inverse is the inclusion of `T`. -/
def wedgeNilIso (T : NecklaceShape.{u}) : necklaceShape (T.append nil) ≅ necklaceShape T :=
  (isoOfIsIsoHom (DoublyPointedSSet.homMk (Y := necklaceShape (T.append nil)) (wedgeInl T nil)
    (wedgeInl_app_src T nil) (by rw [wedgeInl_app_tgt]; exact wedgeInr_app_tgt T nil))).symm

@[simp]
theorem nilWedgeIso_inv_hom (T : NecklaceShape.{u}) : (nilWedgeIso T).inv.hom = wedgeInr nil T := by
  unfold nilWedgeIso
  rfl

@[simp]
theorem wedgeNilIso_inv_hom (T : NecklaceShape.{u}) : (wedgeNilIso T).inv.hom = wedgeInl T nil := by
  unfold wedgeNilIso
  rfl

/-- The left unitor is the inverse of the inclusion of `T` into `nil ∨ T`. -/
@[reassoc (attr := simp)]
theorem wedgeInr_nilWedgeIso_hom (T : NecklaceShape.{u}) :
    wedgeInr nil T ≫ (nilWedgeIso T).hom.hom = 𝟙 _ := by
  rw [← nilWedgeIso_inv_hom, ← DoublyPointedSSet.comp_hom, Iso.inv_hom_id,
    DoublyPointedSSet.id_hom]

/-- The right unitor is the inverse of the inclusion of `T` into `T ∨ nil`. -/
@[reassoc (attr := simp)]
theorem wedgeInl_wedgeNilIso_hom (T : NecklaceShape.{u}) :
    wedgeInl T nil ≫ (wedgeNilIso T).hom.hom = 𝟙 _ := by
  rw [← wedgeNilIso_inv_hom, ← DoublyPointedSSet.comp_hom, Iso.inv_hom_id,
    DoublyPointedSSet.id_hom]

/-- The left unitor identifies `nilPoint K a ∨ f` with `f`. -/
theorem nilWedgeIso_hom_comp {K : SSet.{u}} {a b : K _⦋0⦌} (f : necklaceShape T ⟶ ⟨K, a, b⟩) :
    (nilWedgeIso T).hom ≫ f = wedgeDesc (nilPoint K a) f := by
  rw [← Iso.eq_inv_comp]
  exact DoublyPointedSSet.hom_ext (by simp)

/-- The right unitor identifies `f ∨ nilPoint K b` with `f`. -/
theorem wedgeNilIso_hom_comp {K : SSet.{u}} {a b : K _⦋0⦌} (f : necklaceShape T ⟶ ⟨K, a, b⟩) :
    (wedgeNilIso T).hom ≫ f = wedgeDesc f (nilPoint K b) := by
  rw [← Iso.eq_inv_comp]
  exact DoublyPointedSSet.hom_ext (by simp)

/-- The left unitor is natural. -/
theorem wedgeMap_nilWedgeIso_hom {T₁ T₂ : NecklaceShape.{u}}
    (u : necklaceShape T₁ ⟶ necklaceShape T₂) :
    wedgeMap (𝟙 (necklaceShape nil)) u ≫ (nilWedgeIso T₂).hom = (nilWedgeIso T₁).hom ≫ u := by
  have h : (nilWedgeIso T₁).inv ≫ wedgeMap (𝟙 (necklaceShape nil)) u =
      u ≫ (nilWedgeIso T₂).inv :=
    DoublyPointedSSet.hom_ext (by simp)
  rw [← Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The right unitor is natural. -/
theorem wedgeMap_wedgeNilIso_hom {T₁ T₂ : NecklaceShape.{u}}
    (u : necklaceShape T₁ ⟶ necklaceShape T₂) :
    wedgeMap u (𝟙 (necklaceShape nil)) ≫ (wedgeNilIso T₂).hom = (wedgeNilIso T₁).hom ≫ u := by
  have h : (wedgeNilIso T₁).inv ≫ wedgeMap u (𝟙 (necklaceShape nil)) =
      u ≫ (wedgeNilIso T₂).inv :=
    DoublyPointedSSet.hom_ext (by simp)
  rw [← Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### The associator -/

section Assoc

variable (T₁ T₂ T₃ : NecklaceShape.{u})

/-- Maps out of an iterated wedge are determined by their restrictions to the three parts. -/
theorem wedge_hom_ext₃ {X : SSet.{u}}
    {φ ψ : (necklaceShape ((T₁.append T₂).append T₃)).toSSet ⟶ X}
    (h₁ : wedgeInl T₁ T₂ ≫ wedgeInl _ T₃ ≫ φ = wedgeInl T₁ T₂ ≫ wedgeInl _ T₃ ≫ ψ)
    (h₂ : wedgeInr T₁ T₂ ≫ wedgeInl _ T₃ ≫ φ = wedgeInr T₁ T₂ ≫ wedgeInl _ T₃ ≫ ψ)
    (h₃ : wedgeInr _ T₃ ≫ φ = wedgeInr _ T₃ ≫ ψ) : φ = ψ :=
  wedge_hom_ext (wedge_hom_ext h₁ h₂) h₃

/-- Maps out of an iterated wedge are determined by their restrictions to the three parts. -/
theorem wedge_hom_ext₃' {X : SSet.{u}}
    {φ ψ : (necklaceShape (T₁.append (T₂.append T₃))).toSSet ⟶ X}
    (h₁ : wedgeInl T₁ _ ≫ φ = wedgeInl T₁ _ ≫ ψ)
    (h₂ : wedgeInl T₂ T₃ ≫ wedgeInr T₁ _ ≫ φ = wedgeInl T₂ T₃ ≫ wedgeInr T₁ _ ≫ ψ)
    (h₃ : wedgeInr T₂ T₃ ≫ wedgeInr T₁ _ ≫ φ = wedgeInr T₂ T₃ ≫ wedgeInr T₁ _ ≫ ψ) : φ = ψ :=
  wedge_hom_ext h₁ (wedge_hom_ext h₂ h₃)

/-- The inclusion of `T₁ ∨ T₂` into `T₁ ∨ (T₂ ∨ T₃)`. -/
private def assocHomInner :
    (necklaceShape (T₁.append T₂)).toSSet ⟶ (necklaceShape (T₁.append (T₂.append T₃))).toSSet :=
  wedgeDescHom (wedgeInl T₁ (T₂.append T₃)) (wedgeInl T₂ T₃ ≫ wedgeInr T₁ (T₂.append T₃)) (by
    rw [NatTrans.comp_app_apply, wedgeInl_app_src, wedgeInl_app_tgt])

/-- The map `(T₁ ∨ T₂) ∨ T₃ ⟶ T₁ ∨ (T₂ ∨ T₃)` of simplicial sets. -/
private def assocHom :
    (necklaceShape ((T₁.append T₂).append T₃)).toSSet ⟶
      (necklaceShape (T₁.append (T₂.append T₃))).toSSet :=
  wedgeDescHom (assocHomInner T₁ T₂ T₃) (wedgeInr T₂ T₃ ≫ wedgeInr T₁ (T₂.append T₃)) (by
    rw [assocHomInner, wedgeDescHom_app_tgt, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      wedgeInl_app_tgt])

/-- The inclusion of `T₂ ∨ T₃` into `(T₁ ∨ T₂) ∨ T₃`. -/
private def assocInvInner :
    (necklaceShape (T₂.append T₃)).toSSet ⟶ (necklaceShape ((T₁.append T₂).append T₃)).toSSet :=
  wedgeDescHom (wedgeInr T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃) (wedgeInr (T₁.append T₂) T₃) (by
    rw [NatTrans.comp_app_apply, wedgeInr_app_tgt, wedgeInl_app_tgt])

/-- The map `T₁ ∨ (T₂ ∨ T₃) ⟶ (T₁ ∨ T₂) ∨ T₃` of simplicial sets. -/
private def assocInv :
    (necklaceShape (T₁.append (T₂.append T₃))).toSSet ⟶
      (necklaceShape ((T₁.append T₂).append T₃)).toSSet :=
  wedgeDescHom (wedgeInl T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃) (assocInvInner T₁ T₂ T₃) (by
    rw [assocInvInner, wedgeDescHom_app_src, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      wedgeInl_app_tgt])

@[reassoc (attr := simp)]
private theorem wedgeInl_wedgeInl_assocHom :
    wedgeInl T₁ T₂ ≫ wedgeInl _ T₃ ≫ assocHom T₁ T₂ T₃ = wedgeInl T₁ (T₂.append T₃) := by
  simp [assocHom, assocHomInner]

@[reassoc (attr := simp)]
private theorem wedgeInr_wedgeInl_assocHom :
    wedgeInr T₁ T₂ ≫ wedgeInl _ T₃ ≫ assocHom T₁ T₂ T₃ =
      wedgeInl T₂ T₃ ≫ wedgeInr T₁ (T₂.append T₃) := by
  simp [assocHom, assocHomInner]

@[reassoc (attr := simp)]
private theorem wedgeInr_assocHom :
    wedgeInr _ T₃ ≫ assocHom T₁ T₂ T₃ = wedgeInr T₂ T₃ ≫ wedgeInr T₁ (T₂.append T₃) := by
  simp [assocHom]

@[reassoc (attr := simp)]
private theorem wedgeInl_assocInv :
    wedgeInl T₁ _ ≫ assocInv T₁ T₂ T₃ = wedgeInl T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃ := by
  simp [assocInv]

@[reassoc (attr := simp)]
private theorem wedgeInl_wedgeInr_assocInv :
    wedgeInl T₂ T₃ ≫ wedgeInr T₁ _ ≫ assocInv T₁ T₂ T₃ =
      wedgeInr T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃ := by
  simp [assocInv, assocInvInner]

@[reassoc (attr := simp)]
private theorem wedgeInr_wedgeInr_assocInv :
    wedgeInr T₂ T₃ ≫ wedgeInr T₁ _ ≫ assocInv T₁ T₂ T₃ = wedgeInr (T₁.append T₂) T₃ := by
  simp [assocInv, assocInvInner]

/-- **The associator of the wedge**: `(T₁ ∨ T₂) ∨ T₃ ≅ T₁ ∨ (T₂ ∨ T₃)`, the identity on each of
the three parts. -/
def wedgeAssocIso :
    necklaceShape ((T₁.append T₂).append T₃) ≅ necklaceShape (T₁.append (T₂.append T₃)) where
  hom := DoublyPointedSSet.homMk (assocHom T₁ T₂ T₃)
    (by rw [assocHom, wedgeDescHom_app_src, assocHomInner, wedgeDescHom_app_src,
      wedgeInl_app_src])
    (by rw [assocHom, wedgeDescHom_app_tgt, NatTrans.comp_app_apply, wedgeInr_app_tgt,
      wedgeInr_app_tgt])
  inv := DoublyPointedSSet.homMk (assocInv T₁ T₂ T₃)
    (by rw [assocInv, wedgeDescHom_app_src, NatTrans.comp_app_apply, wedgeInl_app_src,
      wedgeInl_app_src])
    (by rw [assocInv, wedgeDescHom_app_tgt, assocInvInner, wedgeDescHom_app_tgt,
      wedgeInr_app_tgt])
  hom_inv_id := DoublyPointedSSet.hom_ext (wedge_hom_ext₃ _ _ _ (by simp) (by simp) (by simp))
  inv_hom_id := DoublyPointedSSet.hom_ext (wedge_hom_ext₃' _ _ _ (by simp) (by simp) (by simp))

@[reassoc (attr := simp)]
theorem wedgeInl_wedgeInl_wedgeAssocIso_hom :
    wedgeInl T₁ T₂ ≫ wedgeInl _ T₃ ≫ (wedgeAssocIso T₁ T₂ T₃).hom.hom =
      wedgeInl T₁ (T₂.append T₃) :=
  wedgeInl_wedgeInl_assocHom T₁ T₂ T₃

@[reassoc (attr := simp)]
theorem wedgeInr_wedgeInl_wedgeAssocIso_hom :
    wedgeInr T₁ T₂ ≫ wedgeInl _ T₃ ≫ (wedgeAssocIso T₁ T₂ T₃).hom.hom =
      wedgeInl T₂ T₃ ≫ wedgeInr T₁ (T₂.append T₃) :=
  wedgeInr_wedgeInl_assocHom T₁ T₂ T₃

@[reassoc (attr := simp)]
theorem wedgeInr_wedgeAssocIso_hom :
    wedgeInr _ T₃ ≫ (wedgeAssocIso T₁ T₂ T₃).hom.hom =
      wedgeInr T₂ T₃ ≫ wedgeInr T₁ (T₂.append T₃) :=
  wedgeInr_assocHom T₁ T₂ T₃

@[reassoc (attr := simp)]
theorem wedgeInl_wedgeAssocIso_inv :
    wedgeInl T₁ _ ≫ (wedgeAssocIso T₁ T₂ T₃).inv.hom =
      wedgeInl T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃ :=
  wedgeInl_assocInv T₁ T₂ T₃

@[reassoc (attr := simp)]
theorem wedgeInl_wedgeInr_wedgeAssocIso_inv :
    wedgeInl T₂ T₃ ≫ wedgeInr T₁ _ ≫ (wedgeAssocIso T₁ T₂ T₃).inv.hom =
      wedgeInr T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃ :=
  wedgeInl_wedgeInr_assocInv T₁ T₂ T₃

@[reassoc (attr := simp)]
theorem wedgeInr_wedgeInr_wedgeAssocIso_inv :
    wedgeInr T₂ T₃ ≫ wedgeInr T₁ _ ≫ (wedgeAssocIso T₁ T₂ T₃).inv.hom =
      wedgeInr (T₁.append T₂) T₃ :=
  wedgeInr_wedgeInr_assocInv T₁ T₂ T₃

/-- **The pentagon identity** for the wedge of necklaces: the two ways of reassociating
`((T₁ ∨ T₂) ∨ T₃) ∨ T₄` to `T₁ ∨ (T₂ ∨ (T₃ ∨ T₄))` agree. -/
theorem wedgeAssocIso_pentagon (T₄ : NecklaceShape.{u}) :
    wedgeMap (wedgeAssocIso T₁ T₂ T₃).hom (𝟙 (necklaceShape T₄)) ≫
        (wedgeAssocIso T₁ (T₂.append T₃) T₄).hom ≫
          wedgeMap (𝟙 (necklaceShape T₁)) (wedgeAssocIso T₂ T₃ T₄).hom =
      (wedgeAssocIso (T₁.append T₂) T₃ T₄).hom ≫ (wedgeAssocIso T₁ T₂ (T₃.append T₄)).hom := by
  refine DoublyPointedSSet.hom_ext ?_
  refine wedge_hom_ext (wedge_hom_ext (wedge_hom_ext ?_ ?_) ?_) ?_ <;> simp

/-- **The triangle identity** for the wedge of necklaces: on `(T₁ ∨ nil) ∨ T₂`, the right unitor
of `T₁` agrees with the associator followed by the left unitor of `T₂`. -/
theorem wedgeAssocIso_triangle (T₁ T₂ : NecklaceShape.{u}) :
    (wedgeAssocIso T₁ nil T₂).hom ≫ wedgeMap (𝟙 (necklaceShape T₁)) (nilWedgeIso T₂).hom =
      wedgeMap (wedgeNilIso T₁).hom (𝟙 (necklaceShape T₂)) := by
  -- Both sides are determined by their composites with the inverse of the right-hand side.
  have hρ : wedgeMap (wedgeNilIso T₁).hom (𝟙 (necklaceShape T₂)) ≫
      wedgeMap (wedgeNilIso T₁).inv (𝟙 (necklaceShape T₂)) = 𝟙 _ := by
    rw [← wedgeMap_comp, Iso.hom_inv_id, Category.id_comp, wedgeMap_id]
  have h : wedgeMap (wedgeNilIso T₁).inv (𝟙 (necklaceShape T₂)) ≫ (wedgeAssocIso T₁ nil T₂).hom ≫
      wedgeMap (𝟙 (necklaceShape T₁)) (nilWedgeIso T₂).hom = 𝟙 _ :=
    DoublyPointedSSet.hom_ext (wedge_hom_ext (by simp) (by simp))
  rw [← Category.id_comp ((wedgeAssocIso T₁ nil T₂).hom ≫ _), ← hρ, Category.assoc, h,
    Category.comp_id]

variable {T₁ T₂ T₃}

/-- The associator identifies `(f ∨ g) ∨ h` with `f ∨ (g ∨ h)`. -/
theorem wedgeAssocIso_hom_comp_wedgeDesc {K : SSet.{u}} {a b c d : K _⦋0⦌}
    (f : necklaceShape T₁ ⟶ ⟨K, a, b⟩) (g : necklaceShape T₂ ⟶ ⟨K, b, c⟩)
    (h : necklaceShape T₃ ⟶ ⟨K, c, d⟩) :
    (wedgeAssocIso T₁ T₂ T₃).hom ≫ wedgeDesc f (wedgeDesc g h) = wedgeDesc (wedgeDesc f g) h :=
  DoublyPointedSSet.hom_ext (wedge_hom_ext₃ _ _ _ (by simp) (by simp) (by simp))

/-- The associator is natural. -/
theorem wedgeMap_wedgeAssocIso_hom {T₁' T₂' T₃' : NecklaceShape.{u}}
    (u : necklaceShape T₁ ⟶ necklaceShape T₁') (v : necklaceShape T₂ ⟶ necklaceShape T₂')
    (w : necklaceShape T₃ ⟶ necklaceShape T₃') :
    wedgeMap (wedgeMap u v) w ≫ (wedgeAssocIso T₁' T₂' T₃').hom =
      (wedgeAssocIso T₁ T₂ T₃).hom ≫ wedgeMap u (wedgeMap v w) :=
  DoublyPointedSSet.hom_ext (wedge_hom_ext₃ _ _ _ (by simp) (by simp) (by simp))

end Assoc

end NecklaceShape

/-! ### The necklace wedge functor -/

section Functor

open NecklaceShape

variable (K : SSet.{u})

/-- An isomorphism of shaped objects from an isomorphism of shapes over the base. -/
private def shapedOverIsoMk {B : DoublyPointedSSet.{u}} {x y : ShapedOver necklaceShape B}
    (e : necklaceShape x.shape ≅ necklaceShape y.shape) (w : e.hom ≫ y.arrow = x.arrow) :
    x ≅ y :=
  InducedCategory.isoMk (Over.isoMk e w)

/-- **The necklace wedge functor** `Nec(K, a, b) × Nec(K, b, c) ⥤ Nec(K, a, c)`, where
`Nec(K, a, b)` is the category `ShapedOver necklaceShape (K, a, b)` of necklaces in `K` from `a`
to `b`. It sends a pair of necklaces `T ⟶ (K, a, b)` and `T' ⟶ (K, b, c)` to their wedge
`T ∨ T' ⟶ (K, a, c)`, and a pair of maps of necklaces over `K` to their wedge. -/
@[expose] def necklaceWedgeFunctor (a b c : K _⦋0⦌) :
    ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩ ⥤
      ShapedOver necklaceShape ⟨K, a, c⟩ where
  obj x := ShapedOver.mk (x.1.shape.append x.2.shape) (wedgeDesc x.1.arrow x.2.arrow)
  map {x y} φ := ShapedOver.homMk
    (wedgeMap (T₁ := x.1.shape) (T₂ := y.1.shape) (T₁' := x.2.shape) (T₂' := y.2.shape)
      φ.1.hom.left φ.2.hom.left) (by
    rw [wedgeMap_wedgeDesc]
    congr 1
    · exact ShapedOver.w φ.1
    · exact ShapedOver.w φ.2)
  map_id x := ShapedOver.hom_ext (wedgeMap_id _ _)
  map_comp φ ψ := ShapedOver.hom_ext (wedgeMap_comp _ _ _ _)

variable {K}

@[simp]
theorem necklaceWedgeFunctor_obj_shape {a b c : K _⦋0⦌}
    (x : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) :
    ((necklaceWedgeFunctor K a b c).obj x).shape = x.1.shape.append x.2.shape :=
  rfl

@[simp]
theorem necklaceWedgeFunctor_obj_arrow {a b c : K _⦋0⦌}
    (x : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) :
    ((necklaceWedgeFunctor K a b c).obj x).arrow = wedgeDesc x.1.arrow x.2.arrow :=
  rfl

@[simp]
theorem necklaceWedgeFunctor_map_hom_left {a b c : K _⦋0⦌}
    {x y : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩}
    (φ : x ⟶ y) :
    ((necklaceWedgeFunctor K a b c).map φ).hom.left =
      wedgeMap (T₁ := x.1.shape) (T₂ := y.1.shape) (T₁' := x.2.shape) (T₂' := y.2.shape)
        φ.1.hom.left φ.2.hom.left :=
  rfl

variable (K)

/-- The unit of the wedge at a vertex `a` of `K`: the empty necklace at `a`. -/
@[expose] def necklaceWedgeUnit (a : K _⦋0⦌) : ShapedOver necklaceShape ⟨K, a, a⟩ :=
  ShapedOver.mk nil (nilPoint K a)

/-- **The left unitor of the necklace wedge functor**: wedging with the empty necklace at `a` on
the left is isomorphic to the identity, by `∅ ∨ T ≅ T`. -/
def necklaceWedgeLeftUnitor (a b : K _⦋0⦌) :
    Prod.sectR (necklaceWedgeUnit K a) _ ⋙ necklaceWedgeFunctor K a a b ≅ 𝟭 _ :=
  NatIso.ofComponents (fun y ↦ shapedOverIsoMk (nilWedgeIso y.shape) (nilWedgeIso_hom_comp _))
    (fun φ ↦ ShapedOver.hom_ext (wedgeMap_nilWedgeIso_hom φ.hom.left))

/-- **The right unitor of the necklace wedge functor**: wedging with the empty necklace at `b`
on the right is isomorphic to the identity, by `T ∨ ∅ ≅ T`. -/
def necklaceWedgeRightUnitor (a b : K _⦋0⦌) :
    Prod.sectL _ (necklaceWedgeUnit K b) ⋙ necklaceWedgeFunctor K a b b ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x ↦ shapedOverIsoMk (wedgeNilIso x.shape) (wedgeNilIso_hom_comp _))
    (fun φ ↦ ShapedOver.hom_ext (wedgeMap_wedgeNilIso_hom φ.hom.left))

/-- **The associator of the necklace wedge functor**: the two ways of wedging three necklaces are
isomorphic, by `(T₁ ∨ T₂) ∨ T₃ ≅ T₁ ∨ (T₂ ∨ T₃)`. -/
def necklaceWedgeAssociator (a b c d : K _⦋0⦌) :
    (necklaceWedgeFunctor K a b c).prod (𝟭 _) ⋙ necklaceWedgeFunctor K a c d ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (necklaceWedgeFunctor K b c d) ⋙
        necklaceWedgeFunctor K a b d :=
  NatIso.ofComponents
    (fun x ↦ shapedOverIsoMk (wedgeAssocIso x.1.1.shape x.1.2.shape x.2.shape)
      (wedgeAssocIso_hom_comp_wedgeDesc _ _ _))
    (fun φ ↦ ShapedOver.hom_ext
      (wedgeMap_wedgeAssocIso_hom φ.1.1.hom.left φ.1.2.hom.left φ.2.hom.left))

variable {K}

@[simp]
theorem necklaceWedgeLeftUnitor_hom_app_hom_left {a b : K _⦋0⦌}
    (y : ShapedOver necklaceShape ⟨K, a, b⟩) :
    ((necklaceWedgeLeftUnitor K a b).hom.app y).hom.left = (nilWedgeIso y.shape).hom := by
  unfold necklaceWedgeLeftUnitor
  rfl

@[simp]
theorem necklaceWedgeRightUnitor_hom_app_hom_left {a b : K _⦋0⦌}
    (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    ((necklaceWedgeRightUnitor K a b).hom.app x).hom.left = (wedgeNilIso x.shape).hom := by
  unfold necklaceWedgeRightUnitor
  rfl

@[simp]
theorem necklaceWedgeAssociator_hom_app_hom_left {a b c d : K _⦋0⦌}
    (x : (ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) ×
      ShapedOver necklaceShape ⟨K, c, d⟩) :
    ((necklaceWedgeAssociator K a b c d).hom.app x).hom.left =
      (wedgeAssocIso x.1.1.shape x.1.2.shape x.2.shape).hom := by
  unfold necklaceWedgeAssociator
  rfl

@[simp]
theorem necklaceWedgeLeftUnitor_inv_app_hom_left {a b : K _⦋0⦌}
    (y : ShapedOver necklaceShape ⟨K, a, b⟩) :
    ((necklaceWedgeLeftUnitor K a b).inv.app y).hom.left = (nilWedgeIso y.shape).inv := by
  unfold necklaceWedgeLeftUnitor
  rfl

@[simp]
theorem necklaceWedgeRightUnitor_inv_app_hom_left {a b : K _⦋0⦌}
    (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    ((necklaceWedgeRightUnitor K a b).inv.app x).hom.left = (wedgeNilIso x.shape).inv := by
  unfold necklaceWedgeRightUnitor
  rfl

@[simp]
theorem necklaceWedgeAssociator_inv_app_hom_left {a b c d : K _⦋0⦌}
    (x : (ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) ×
      ShapedOver necklaceShape ⟨K, c, d⟩) :
    ((necklaceWedgeAssociator K a b c d).inv.app x).hom.left =
      (wedgeAssocIso x.1.1.shape x.1.2.shape x.2.shape).inv := by
  unfold necklaceWedgeAssociator
  rfl

section Naturality

variable {K' : SSet.{u}} (φ : K ⟶ K') {a b c : K _⦋0⦌} {a' b' c' : K' _⦋0⦌}
  (ha : φ.app _ a = a') (hb : φ.app _ b = b') (hc : φ.app _ c = c')

/-- **The necklace wedge functor is natural in `K`.** A map `φ : K ⟶ K'` sending `a`, `b` and
`c` to `a'`, `b'` and `c'` commutes with the wedge functors up to isomorphism, along the functors
`ShapedOver.map` that compose necklaces in `K` with `φ`. The components are identities of
shapes. -/
def necklaceWedgeFunctorMapIso :
    (ShapedOver.map necklaceShape (DoublyPointedSSet.homMk φ ha hb)).prod
          (ShapedOver.map necklaceShape (DoublyPointedSSet.homMk φ hb hc)) ⋙
        necklaceWedgeFunctor K' a' b' c' ≅
      necklaceWedgeFunctor K a b c ⋙
        ShapedOver.map necklaceShape (DoublyPointedSSet.homMk φ ha hc) :=
  NatIso.ofComponents (fun x ↦ shapedOverIsoMk (Iso.refl _)
      ((Category.id_comp _).trans (wedge_ext (T := x.1.shape) (T' := x.2.shape)
        (by simp) (by simp))))
    (fun _ ↦ ShapedOver.hom_ext (by
      rw [ShapedOver.comp_hom_left, ShapedOver.comp_hom_left]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

@[simp]
theorem necklaceWedgeFunctorMapIso_hom_app_hom_left
    (x : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) :
    ((necklaceWedgeFunctorMapIso φ ha hb hc).hom.app x).hom.left = 𝟙 _ := by
  unfold necklaceWedgeFunctorMapIso
  rfl

@[simp]
theorem necklaceWedgeFunctorMapIso_inv_app_hom_left
    (x : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) :
    ((necklaceWedgeFunctorMapIso φ ha hb hc).inv.app x).hom.left = 𝟙 _ := by
  unfold necklaceWedgeFunctorMapIso
  rfl

end Naturality

end Functor

end

end HigherToposTheory
