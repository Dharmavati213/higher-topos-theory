module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryCartesian
import HigherToposTheory.Chapter2.Bifibrations

/-!
# Cartesian preservation for product targets

In the proof of [HTT Lemma 4.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=299),
printed p. 281 (April 9, 2017), the two parametrized fat undercategories over
the parameter simplex have Cartesian projections. Postcomposition by
`p × id` preserves Cartesian edges because the free right leg of a
Cartesian edge has an equivalence in its first component.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

private theorem isBifibration_id_product (D S : SSet.{u}) : IsBifibration (𝟙 (D ⊗ S)) := by
  refine ⟨(isCartesianFibration_of_isIso (𝟙 (D ⊗ S))).innerFibration, ?_, ?_⟩
  all_goals
    intro n a f sq _
    exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩

private theorem isCartesianFibration_productSnd (D S : SSet.{u}) [D.Quasicategory] :
    IsCartesianFibration (snd D S) := by
  simpa only [Category.id_comp] using (isBifibration_id_product D S).isCartesianFibration_snd

private theorem isCartesianEdge_productSnd_iff {D S : SSet.{u}} [D.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ D ⊗ S) :
    IsCartesianEdge (snd D S) e ↔ IsIso (homMk (Edge.mk' (yonedaEquiv (e ≫ fst D S)))) := by
  have h := (isBifibration_id_product D S).isCartesianEdge_snd_iff e
  have hf : e ≫ 𝟙 (D ⊗ S) ≫ fst D S = e ≫ fst D S :=
    congrArg (e ≫ ·) (Category.id_comp (fst D S))
  rw [hf, Category.id_comp] at h
  exact h

private theorem isCartesianEdge_productSnd_postcomp {D E S : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] (p : D ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ D ⊗ S) (he : IsCartesianEdge (snd D S) e) :
    IsCartesianEdge (snd E S) (e ≫ p ▷ S) := by
  apply (isCartesianEdge_productSnd_iff _).2
  let f := Edge.mk' (yonedaEquiv (e ≫ fst D S))
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 ((isCartesianEdge_productSnd_iff e).1 he)
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨(inv.map p).ofEq ?_⟩
  simp only [f, Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc, whiskerRight_fst]

private def isTerminal_obj_overTerminal {S : SSet.{u}} {J : Over S}
    (q : J ⟶ Over.mk (𝟙 S)) : IsTerminal (obj q) :=
  IsTerminal.ofUniqueHom
    (fun A ↦ (homEquiv q A).symm ⟨Over.mkIdTerminal.from _, Over.mkIdTerminal.hom_ext _ _⟩)
    (fun A _ ↦ (homEquiv q A).injective (Subtype.ext (Over.mkIdTerminal.hom_ext _ _)))

private theorem isIso_obj_hom_overTerminal {S : SSet.{u}} {J : Over S}
    (q : J ⟶ Over.mk (𝟙 S)) : IsIso (obj q).hom := by
  let e := (isTerminal_obj_overTerminal q).uniqueUpToIso (Over.mkIdTerminal (X := S))
  have h : ((Over.forget S).mapIso e).hom = (obj q).hom := by
    let f : (obj q).left ⟶ S := e.hom.left
    change f = (obj q).hom
    exact (Category.comp_id f).symm.trans (Over.w e.hom)
  rw [← h]
  infer_instance

/-- The parametrized fat undercategory of a constant-shape diagram in a
product family `D × S` is Cartesian over the original base `S`. -/
theorem isCartesianFibration_parametrizedProductProjection {D S : SSet.{u}} [D.Quasicategory]
    (K : SSet.{u}) (q : constantShape K S ⟶ constantShape D S) : IsCartesianFibration (obj q).hom := by
  let t := Over.mkIdTerminal.from (constantShape D S)
  have htLeft : t.left = snd D S := Over.mkIdTerminal_from_left (constantShape D S)
  have ht : IsCartesianFibration t.left := by
    rw [htLeft]
    exact isCartesianFibration_productSnd D S
  have : IsIso (obj (q ≫ t)).hom := isIso_obj_hom_overTerminal (q ≫ t)
  rw [← Over.w (postcomp q t)]
  exact isCartesianFibration_comp (isCartesianFibration_postcomp_constantShape K q t ht).1
    (isCartesianFibration_of_isIso _)

/-- Cartesian edges of the projection over `S` are detected by their
free right endpoints in the product family. -/
theorem isCartesianEdge_parametrizedProductProjection_iff {D S : SSet.{u}} [D.Quasicategory]
    (K : SSet.{u}) (q : constantShape K S ⟶ constantShape D S)
    (e : (Δ[1] : SSet.{u}) ⟶ (obj q).left) :
    IsCartesianEdge (obj q).hom e ↔ IsCartesianEdge (snd D S) (e ≫ (projection q).left) := by
  let t := Over.mkIdTerminal.from (constantShape D S)
  have htLeft : t.left = snd D S := Over.mkIdTerminal_from_left (constantShape D S)
  have ht : IsCartesianFibration t.left := by
    rw [htLeft]
    exact isCartesianFibration_productSnd D S
  have : IsIso (obj (q ≫ t)).hom := isIso_obj_hom_overTerminal (q ≫ t)
  let : InnerFibration (postcomp q t).left :=
    (isCartesianFibration_postcomp_constantShape K q t ht).1.innerFibration
  rw [← Over.w (postcomp q t)]
  refine (isPCartesianEdge_iff_isCartesianEdge_comp _ _ e (isCartesianEdge_of_isIso _ _)).symm.trans ?_
  have h := (isCartesianFibration_postcomp_constantShape K q t ht).2 e
  rwa [htLeft] at h

/-- The map of product families over `S` induced by a map of the fixed
factors. -/
@[expose]
def constantShapeMap {D E : SSet.{u}} (S : SSet.{u}) (p : D ⟶ E) :
    constantShape D S ⟶ constantShape E S :=
  Over.homMk (p ▷ S) (whiskerRight_snd _ _)

@[simp]
theorem constantShapeMap_left {D E : SSet.{u}} (S : SSet.{u}) (p : D ⟶ E) :
    (constantShapeMap S p).left = p ▷ S := rfl

@[reassoc (attr := simp)]
theorem postcomp_constantShapeMap_hom {K D E S : SSet.{u}}
    (q : constantShape K S ⟶ constantShape D S) (p : D ⟶ E) :
    (postcomp q (constantShapeMap S p)).left ≫ (obj (q ≫ constantShapeMap S p)).hom = (obj q).hom :=
  Over.w _

@[reassoc]
theorem postcomp_constantShapeMap_projection {K D E S : SSet.{u}}
    (q : constantShape K S ⟶ constantShape D S) (p : D ⟶ E) :
    (postcomp q (constantShapeMap S p)).left ≫ (projection (q ≫ constantShapeMap S p)).left =
      (projection q).left ≫ p ▷ S :=
  projection_postcomp q (constantShapeMap S p)

/-- Postcomposition by `p × id` preserves Cartesian edges of the
parametrized slice projections to the original base. -/
theorem isCartesianEdge_postcomp_constantShapeMap {D E S : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] (K : SSet.{u})
    (q : constantShape K S ⟶ constantShape D S) (p : D ⟶ E)
    {e : (Δ[1] : SSet.{u}) ⟶ (obj q).left} (he : IsCartesianEdge (obj q).hom e) :
    IsCartesianEdge (obj (q ≫ constantShapeMap S p)).hom (e ≫ (postcomp q (constantShapeMap S p)).left) := by
  apply (isCartesianEdge_parametrizedProductProjection_iff K (q ≫ constantShapeMap S p) _).2
  rw [Category.assoc, postcomp_constantShapeMap_projection, ← Category.assoc]
  exact isCartesianEdge_productSnd_postcomp p _ ((isCartesianEdge_parametrizedProductProjection_iff K q e).1 he)

end

end HigherToposTheory.ParametrizedFatUndercategory
