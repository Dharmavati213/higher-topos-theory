module

public import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Comparing realizations of nonsingular simplicial sets

For a nonsingular simplicial set `X`, Mathlib presents `X` as the colimit of its
nondegenerate standard simplices and their injective face maps. A comparison between
two functors on standard simplices along these face maps extends to their values on `X`
when both functors preserve this colimit. The comparison commutes with the actual
simplex inclusions and is natural for monomorphisms of nonsingular simplicial sets.

This supplies the colimit step for identifying a realized standard simplex boundary with a
sphere in the forward implication of HTT Proposition 5.3.1.15 (April 9, 2017, printed p. 384,
[PDF p. 402](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402)). The comparison
on standard simplices only requires face maps, as in HTT Remark 2.2.2.6 (printed p. 76,
[PDF p. 94](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=94)).
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace HigherToposTheory.NonsingularRealization

noncomputable section

variable {C : Type v} [Category.{w} C] {F G : SSet.{u} ⥤ C}
variable (e : (SemiSimplexCategory.toSimplexCategory ⋙ SSet.stdSimplex ⋙ F) ≅
  (SemiSimplexCategory.toSimplexCategory ⋙ SSet.stdSimplex ⋙ G))
variable (X : SSet.{u}) [X.Nonsingular]
variable [PreservesColimit X.functorN' F] [PreservesColimit X.functorN' G]

include e in
/-- An isomorphism on the standard semisimplices induces an isomorphism on the actual
values of the two functors on a nonsingular simplicial set. -/
def comparisonIso : F.obj X ≅ G.obj X :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves F X.isColimitCoconeN')
    (isColimitOfPreserves G X.isColimitCoconeN')
    (Functor.isoWhiskerLeft (SSet.N.toSemiSimplexCategory X) e)

/-- The induced comparison on each leg of the actual nondegenerate simplex cocone. -/
@[reassoc]
theorem comparisonIso_hom_leg (s : X.N) :
    F.map (X.coconeN'.ι.app s) ≫ (comparisonIso e X).hom =
      e.hom.app ⦋s.dim⦌ₛ ≫ G.map (X.coconeN'.ι.app s) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves F X.isColimitCoconeN')
    (isColimitOfPreserves G X.isColimitCoconeN')
    (Functor.isoWhiskerLeft (SSet.N.toSemiSimplexCategory X) e) s

/-- The induced comparison commutes with a monomorphism from a standard simplex. -/
@[reassoc]
theorem comparisonIso_hom_simplex {n : ℕ} (f : Δ[n] ⟶ X) [Mono f] :
    F.map f ≫ (comparisonIso e X).hom = e.hom.app ⦋n⦌ₛ ≫ G.map f := by
  have hid : SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) ∈ (Δ[n] : SSet.{u}).nonDegenerate n := by
    rw [← SSet.stdSimplex.map_id, SSet.yonedaEquiv_map,
      SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
    change Mono (𝟙 ⦋n⦌)
    infer_instance
  have hf : SSet.yonedaEquiv f ∈ X.nonDegenerate n := by
    rw [← Category.id_comp f, SSet.yonedaEquiv_comp]
    exact (SSet.nonDegenerate_iff_of_mono f _).2 hid
  have h := comparisonIso_hom_leg e X (SSet.N.mk (SSet.yonedaEquiv f) hf)
  let a : F.obj Δ[n] ⟶ G.obj Δ[n] := e.hom.app ⦋n⦌ₛ
  change F.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)) ≫ (comparisonIso e X).hom =
    a ≫ G.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f)) at h
  change F.map f ≫ (comparisonIso e X).hom = a ≫ G.map f
  simpa only [Equiv.symm_apply_apply] using h

/-- The induced comparisons are natural under monomorphisms of nonsingular simplicial sets. -/
@[reassoc]
theorem comparisonIso_hom_naturality {Y : SSet.{u}} [Y.Nonsingular]
    [PreservesColimit Y.functorN' F] [PreservesColimit Y.functorN' G]
    (f : X ⟶ Y) [Mono f] :
    F.map f ≫ (comparisonIso e Y).hom = (comparisonIso e X).hom ≫ G.map f := by
  apply (isColimitOfPreserves F X.isColimitCoconeN').hom_ext
  intro s
  let i : Δ[s.dim] ⟶ X := X.coconeN'.ι.app s
  change F.map i ≫ F.map f ≫ (comparisonIso e Y).hom =
    F.map i ≫ (comparisonIso e X).hom ≫ G.map f
  have : Mono i := SSet.Nonsingular.mono' s.simplex s.nonDegenerate
  rw [← Category.assoc, ← F.map_comp, comparisonIso_hom_simplex]
  let a : F.obj Δ[s.dim] ⟶ G.obj Δ[s.dim] := e.hom.app ⦋s.dim⦌ₛ
  change a ≫ G.map (i ≫ f) = F.map i ≫ (comparisonIso e X).hom ≫ G.map f
  have h := comparisonIso_hom_leg e X s
  change F.map i ≫ (comparisonIso e X).hom = a ≫ G.map i at h
  rw [G.map_comp, ← Category.assoc, ← h, Category.assoc]

end

end HigherToposTheory.NonsingularRealization
