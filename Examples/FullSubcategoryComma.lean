import HigherToposTheory.Chapter4.FullSubcategoryComma

/-! The comma simplicial set of the initial vertex of `Δ¹` over its final vertex. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

universe u

private abbrev interval := (Δ[1] : SSet.{u})
private abbrev initialVertex : interval.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev finalVertex : interval.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
private abbrev tip : (Δ[0] : SSet.{u}) ⟶ interval := SSet.yonedaEquiv.symm finalVertex
private abbrev selectInitial : ObjectProperty interval.{u}.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = initialVertex

private theorem tip_eq : tip.{u} = SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [tip, SSet.yonedaEquiv_symm_zero, SSet.stdSimplex.δ_zero_eq_const]

private abbrev walkingEdgeVertex : (simplicialOvercategory tip.{u}) _⦋0⦌ :=
  (overcategoryPointEdgeEquiv finalVertex).symm
    ⟨𝟙 interval, (Category.comp_id _).trans tip_eq.symm⟩

private theorem walkingEdgeVertex_edge : overcategoryPointEdge finalVertex walkingEdgeVertex.{u} =
    𝟙 interval := by
  rw [← overcategoryPointEdgeEquiv_apply_val, walkingEdgeVertex, Equiv.apply_symm_apply]

private theorem walkingEdgeVertex_mem :
    walkingEdgeVertex.{u} ∈ (overcategoryFullSubcategory selectInitial tip).obj (op ⦋0⦌) := by
  rw [mem_overcategoryFullSubcategory_obj_zero_iff_source, walkingEdgeVertex_edge, Category.comp_id,
    SSet.stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rfl

/-- The walking edge lifts to the literal comma pullback and projects back to the
same overcategory vertex. -/
example : ∃ a : (relativeLink (fullSubcategory interval.{u} selectInitial).ι tip) _⦋0⦌,
    (pullback.fst (simplicialOvercategoryProjection tip.{u})
      (fullSubcategory interval.{u} selectInitial).ι).app (op ⦋0⦌) a = walkingEdgeVertex := by
  refine ⟨(overcategoryFullSubcategoryIso selectInitial tip).hom.app (op ⦋0⦌)
    ⟨walkingEdgeVertex, walkingEdgeVertex_mem⟩, ?_⟩
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (overcategoryFullSubcategoryIso_hom_fst selectInitial tip) (op ⦋0⦌)) _

private abbrev identityVertex : (simplicialOvercategory tip.{u}) _⦋0⦌ :=
  (overcategoryPointEdgeEquiv finalVertex).symm ⟨SSet.const finalVertex,
    (SSet.comp_const _ _).trans (SSet.yonedaEquiv_symm_zero finalVertex).symm⟩

private theorem identityVertex_edge : overcategoryPointEdge finalVertex identityVertex.{u} =
    SSet.const finalVertex := by
  rw [← overcategoryPointEdgeEquiv_apply_val, identityVertex, Equiv.apply_symm_apply]

/-- The identity of the final vertex has an excluded source. -/
example : identityVertex.{u} ∉ (overcategoryFullSubcategory selectInitial tip).obj (op ⦋0⦌) := by
  rw [mem_overcategoryFullSubcategory_obj_zero_iff_source, identityVertex_edge,
    SSet.comp_const, SSet.yonedaEquiv_const]
  intro h
  have he : (1 : Fin 2) = 0 := SSet.stdSimplex.obj₀Equiv.symm.injective h
  exact (by decide : (1 : Fin 2) ≠ 0) he

private abbrev triangle := (Δ[2] : SSet.{u})
private abbrev triangleCone : simplicialJoin (Δ[0] : SSet.{u}) Δ[1] ⟶ triangle :=
  (simplicialJoinStdIso 0 1).hom
private abbrev finalEdge : interval.{u} ⟶ triangle :=
  simplicialJoinInr Δ[0] Δ[1] ≫ triangleCone
private abbrev triangleSelectPrefix : ObjectProperty triangle.{u}.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) < (2 : Fin 3)

private abbrev triangleConeVertex : (simplicialOvercategory finalEdge.{u}) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv finalEdge).symm ⟨triangleCone, rfl⟩

private theorem triangleConeVertex_mem :
    triangleConeVertex.{u} ∈ (overcategoryFullSubcategory triangleSelectPrefix finalEdge).obj
      (op ⦋0⦌) := by
  rw [overcategoryFullSubcategory, mem_fullSubcategory_obj_zero]
  have hs := simplicialOvercategoryProjection_homEquiv finalEdge.{u}
    (SSet.yonedaEquiv.symm triangleConeVertex)
  rw [← simplicialOvercategoryVertexEquiv_apply_val, triangleConeVertex, Equiv.apply_symm_apply] at hs
  change _ = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom at hs
  rw [simplicialJoinStdIso_inl] at hs
  have hv := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ triangle ↦ SSet.yonedaEquiv f) hs
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
  have hzero : (simplicialOvercategoryProjection finalEdge).app (op ⦋0⦌) triangleConeVertex =
      SSet.stdSimplex.obj₀Equiv.symm 0 := by
    rw [hv, SSet.yonedaEquiv_map]
    change SSet.stdSimplex.objEquiv.symm (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    exact congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext_zero_left _ _ (by decide))
  change SSet.stdSimplex.obj₀Equiv
    ((simplicialOvercategoryProjection finalEdge).app (op ⦋0⦌) triangleConeVertex) < (2 : Fin 3)
  rw [hzero, Equiv.apply_symm_apply]
  decide

/-- The comma evaluation over the final edge recovers the full triangle. -/
example :
    ∃ a : (Δ[0] : SSet.{u}) ⟶ relativeLink (fullSubcategory triangle triangleSelectPrefix).ι finalEdge,
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 interval) ≫
        linkEvaluation (fullSubcategory triangle triangleSelectPrefix).ι finalEdge = triangleCone := by
  let v : (overcategoryFullSubcategory triangleSelectPrefix finalEdge : SSet.{u}) _⦋0⦌ :=
    ⟨triangleConeVertex, triangleConeVertex_mem⟩
  refine ⟨SSet.yonedaEquiv.symm v ≫ (overcategoryFullSubcategoryIso triangleSelectPrefix finalEdge).hom, ?_⟩
  rw [linkEvaluation_on_probe, Category.assoc, overcategoryFullSubcategoryIso_hom_fst,
    SSet.yonedaEquiv_symm_comp]
  change (simplicialOvercategoryHomEquiv finalEdge Δ[0] (SSet.yonedaEquiv.symm triangleConeVertex)).val = _
  rw [← simplicialOvercategoryVertexEquiv_apply_val, triangleConeVertex, Equiv.apply_symm_apply]

end

end HigherToposTheory.PointwiseKanExtension
