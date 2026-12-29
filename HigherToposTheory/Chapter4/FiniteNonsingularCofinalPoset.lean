module

public import HigherToposTheory.Chapter4.CofinalNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# The cofinal face poset of a nonsingular simplicial set

[HTT Variant 4.2.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=274),
April 2017, printed p. 256, first treats the case in which each nondegenerate
simplex is a monomorphism. The functor from the poset of nondegenerate
simplices to the Book's category of simplices uses the actual face inclusions.
For each simplex, its degeneration onto its nondegenerate carrier is initial
among maps into nondegenerate simplices. This gives cofinality by ordinary
Quillen Theorem A. Composition with the Book's last-vertex map gives a
cofinal map from the nerve of the face poset to the original simplicial set.

When the simplicial set is finite, so is the face poset and so is its nerve.
The reduction of a general finite simplicial set to this nonsingular case is
a separate part of the variant.
-/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Include the face poset of a nonsingular simplicial set into its category
of simplices using the standard-simplex maps of the actual face inclusions. -/
def nonsingularFaceFunctor (K : SSet.{u}) [K.Nonsingular] :
    K.N ⥤ CategoryOfSimplices K where
  obj x := CategoryOfSimplices.mk (SSet.yonedaEquiv.symm x.simplex)
  map f := CategoryOfSimplices.homMk (SSet.stdSimplex.map (SSet.N.monoOfLE (leOfHom f)))
    (SSet.N.stdSimplex_map_monoOfLE_yonedaEquiv_symm_simplex (leOfHom f))
  map_id x := CategoryOfSimplices.hom_ext (by simp)
  map_comp f g := CategoryOfSimplices.hom_ext (by
    simp only [CategoryOfSimplices.homMk_hom_left, CategoryOfSimplices.comp_hom_left,
      ← Functor.map_comp]
    rw [SSet.N.monoOfLE_comp])

/-- The degeneration onto a nondegenerate carrier is initial in the category
of maps from the original simplex to a member of the face poset. -/
def nonsingularFaceFunctor_isInitial {K : SSet.{u}} [K.Nonsingular]
    (σ : CategoryOfSimplices K) (x : K.N) (e : ⦋σ.dim⦌ ⟶ ⦋x.dim⦌) [Epi e]
    (he : SSet.stdSimplex.map e ≫ SSet.yonedaEquiv.symm x.simplex = σ.simplex) :
    IsInitial (StructuredArrow.mk (CategoryOfSimplices.homMk (SSet.stdSimplex.map e) he) :
      StructuredArrow σ (nonsingularFaceFunctor K)) := by
  letI : IsSplitEpi e := isSplitEpi_of_epi e
  let t : StructuredArrow σ (nonsingularFaceFunctor K) :=
    StructuredArrow.mk (CategoryOfSimplices.homMk (SSet.stdSimplex.map e) he)
  change IsInitial t
  refine IsInitial.ofUniqueHom (fun z ↦ ?_) (fun _ f ↦ StructuredArrow.hom_ext _ _
    (Subsingleton.elim _ _))
  let zLeft : (Δ[σ.dim] : SSet.{u}) ⟶ Δ[z.right.dim] := z.hom.hom.left
  let g : ⦋x.dim⦌ ⟶ ⦋z.right.dim⦌ := SSet.stdSimplex.fullyFaithful.preimage
    (SSet.stdSimplex.map (section_ e) ≫ zLeft)
  have hg : SSet.stdSimplex.map g = SSet.stdSimplex.map (section_ e) ≫ zLeft :=
    SSet.stdSimplex.fullyFaithful.map_preimage _
  have hz : zLeft ≫ SSet.yonedaEquiv.symm z.right.simplex = σ.simplex :=
    CategoryOfSimplices.w z.hom
  have hw : SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm z.right.simplex =
      SSet.yonedaEquiv.symm x.simplex := by
    rw [hg, Category.assoc, hz, ← he, ← Category.assoc, ← Functor.map_comp, IsSplitEpi.id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hs := congrArg SSet.yonedaEquiv hw
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs
  letI : Mono g := K.mono_of_nonDegenerate ⟨_, x.nonDegenerate⟩ g _ hs
  have hxz : x ≤ z.right := SSet.N.le_iff_exists_mono.mpr ⟨g, inferInstance, hs⟩
  refine StructuredArrow.homMk (homOfLE hxz) (CategoryOfSimplices.hom_ext ?_)
  change SSet.stdSimplex.map e ≫ SSet.stdSimplex.map (SSet.N.monoOfLE hxz) = z.hom.hom.left
  rw [(SSet.N.monoOfLE_eq_iff hxz g).2 hs]
  let _ : Mono (SSet.yonedaEquiv.symm z.right.simplex) :=
    SSet.Nonsingular.mono' _ z.right.nonDegenerate
  apply (cancel_mono (SSet.yonedaEquiv.symm z.right.simplex)).mp
  rw [Category.assoc, hw, he]
  exact (CategoryOfSimplices.w z.hom).symm

/-- The face-poset nerve maps cofinally into the nerve of the category of
simplices of a nonsingular simplicial set. -/
theorem isCofinal_nerveMap_nonsingularFaceFunctor (K : SSet.{u}) [K.Nonsingular] :
    IsCofinal (nerveMap (nonsingularFaceFunctor K)) := by
  apply (isCofinal_nerveMap_iff (nonsingularFaceFunctor K)).2
  intro σ
  obtain ⟨n, e, he, y, hy⟩ := K.exists_nonDegenerate (SSet.yonedaEquiv σ.simplex)
  let x := SSet.N.mk y.val y.property
  have hw : SSet.stdSimplex.map e ≫ SSet.yonedaEquiv.symm x.simplex = σ.simplex := by
    exact (SSet.yonedaEquiv_symm_naturality_left e y.val).trans
      (congrArg SSet.yonedaEquiv.symm hy.symm |>.trans (Equiv.symm_apply_apply _ _))
  exact isWeaklyContractible_nerve_of_isInitial
    (@nonsingularFaceFunctor_isInitial K _ σ x e he hw)

/-- The last-vertex map restricted to the nerve of the face poset. -/
def nonsingularFaceLastVertex (K : SSet.{u}) [K.Nonsingular] : nerve K.N ⟶ K :=
  nerveMap (nonsingularFaceFunctor K) ≫ categoryOfSimplicesLastVertex K

/-- The face-poset last-vertex map is cofinal. -/
theorem isCofinal_nonsingularFaceLastVertex (K : SSet.{u}) [K.Nonsingular] :
    IsCofinal (nonsingularFaceLastVertex K) :=
  (isCofinal_nerveMap_nonsingularFaceFunctor K).comp
    (isCofinal_categoryOfSimplicesLastVertex K)

/-- The nerve of the face poset of a finite simplicial set is finite. -/
theorem finite_nerve_facePoset (K : SSet.{u}) [K.Finite] : (nerve K.N).Finite where
  finite := Finite.of_injective
    (fun x : (nerve K.N).N ↦ (Set.range x.simplex.obj : Set K.N))
    (fun x y h ↦ le_antisymm
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).2 (le_of_eq h))
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff y.simplex x.simplex).2 (le_of_eq h.symm)))

/-- The nonsingular case of HTT Variant 4.2.3.16. The chosen finite poset is
the face poset, and its nerve is a finite simplicial set. -/
theorem exists_isCofinal_nerve_finite_poset_of_nonsingular
    (K : SSet.{u}) [K.Finite] [K.Nonsingular] :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P) (_ : (nerve P).Finite)
      (f : nerve P ⟶ K), IsCofinal f :=
  ⟨K.N, inferInstance, inferInstance, finite_nerve_facePoset K,
    nonsingularFaceLastVertex K, isCofinal_nonsingularFaceLastVertex K⟩

end

end HigherToposTheory
