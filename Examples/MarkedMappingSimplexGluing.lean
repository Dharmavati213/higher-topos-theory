import HigherToposTheory.Chapter3.MarkedMappingSimplexGluing
import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarkedEdgeCoordinates

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HigherToposTheory.MarkedSSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Tests.MarkedMappingSimplexGluing

noncomputable section

private abbrev collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

private abbrev chart : Fin 3 ⥤ SSet.{0} :=
  ComposableArrows.mk₂ collapse (stdSimplex.δ (0 : Fin 2))

private abbrev coface : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 0
private abbrev tailChart := coface.toOrderHom.toFunctor ⋙ chart

private abbrev firstToLast : ⦋1⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkOfLe 0 (2 : Fin 3) (by decide)

-- The example uses a first transition that identifies the two parameter vertices.
example : ¬ Mono collapse := by
  intro h
  have hEq : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) = stdSimplex.δ 1 :=
    (cancel_mono collapse).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hVertices := congrArg (fun (f : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ↦ SSet.yonedaEquiv f 0) hEq
  exact (by decide : (1 : Fin 2) ≠ 0) hVertices

private def productEdge : (Δ[1] : SSet.{0}) ⟶ chart.obj 0 ⊗ Δ[2] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (stdSimplex.map firstToLast)

example :
    productEdge ≫ (markedCovariantMappingSimplexInitialProductMap chart).hom ∈
        (markedCovariantMappingSimplex chart).marked ∧
      productEdge ≫ (markedCovariantMappingSimplexInitialProductMap chart).hom ≫
        covariantMappingSimplexProjection chart = stdSimplex.map firstToLast := by
  constructor
  · apply (markedCovariantMappingSimplexInitialProductMap chart).map_mem
    apply (mem_tensorObj_marked_iff _ _ _).2
    refine ⟨⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩, trivial⟩
    exact (lift_fst _ _).symm
  · change productEdge ≫ covariantMappingSimplexInitialProductMap chart ≫
      covariantMappingSimplexProjection chart = stdSimplex.map firstToLast
    rw [covariantMappingSimplexInitialProductMap_projection]
    exact lift_snd _ _

private def tailEdge :=
  covariantMappingSimplexMarkedEdgeEquiv tailChart (𝟙 ⦋1⦌) (stdSimplex.obj₀Equiv.symm 0)

example :
    tailEdge.val ≫ (markedCovariantMappingSimplexMap chart coface).hom ∈
        (markedCovariantMappingSimplex chart).marked ∧
      tailEdge.val ≫ (markedCovariantMappingSimplexMap chart coface).hom ≫
        covariantMappingSimplexProjection chart = stdSimplex.δ (0 : Fin 3) := by
  constructor
  · exact (markedCovariantMappingSimplexMap chart coface).map_mem tailEdge.property.1
  · change tailEdge.val ≫ covariantMappingSimplexMap chart coface ≫
      covariantMappingSimplexProjection chart = stdSimplex.map coface
    rw [(isPullback_covariantMappingSimplexMap chart coface).w,
      ← Category.assoc, tailEdge.property.2, ← stdSimplex.map_comp, Category.id_comp]

-- The vertical walking arrow at vertex zero is not a marked transport.
example : SSet.yonedaEquiv.symm
    (⟨SimplexCategory.const ⦋1⦌ ⦋2⦌ 0, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ :
      (covariantMappingSimplex chart) _⦋1⦌) ∉ (markedCovariantMappingSimplex chart).marked := by
  let f := SimplexCategory.const ⦋1⦌ ⦋2⦌ 0
  let x : (chart.obj (f.toOrderHom 0)) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hNondegenerate : x ∉ (chart.obj (f.toOrderHom 0)).degenerate 1 :=
    stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  exact fun h ↦ hNondegenerate ((covariantMappingSimplexMarkedEdges_yonedaEquiv_symm chart f x).1 h)

private def tailToBase : markedCovariantMappingSimplex tailChart ⟶ sharp.obj (Δ[2] : SSet.{0}) :=
  (sharpHomEquiv _ _).symm (covariantMappingSimplexProjection tailChart ≫ stdSimplex.map coface)

private abbrev productToBase : flat.obj (chart.obj 0) ⊗ sharp.obj (Δ[2] : SSet.{0}) ⟶
    sharp.obj Δ[2] := snd _ _

-- The first-coface pushout glues the face projection to the product projection.
example : ∃ q : markedCovariantMappingSimplex chart ⟶ sharp.obj (Δ[2] : SSet.{0}),
    markedCovariantMappingSimplexMap chart coface ≫ q = tailToBase ∧
      markedCovariantMappingSimplexInitialProductMap chart ≫ q = productToBase := by
  let q : markedCovariantMappingSimplex chart ⟶ sharp.obj (Δ[2] : SSet.{0}) :=
    (sharpHomEquiv _ _).symm (covariantMappingSimplexProjection chart)
  have hTail : markedCovariantMappingSimplexMap chart coface ≫ q = tailToBase :=
    MarkedSSet.hom_ext (isPullback_covariantMappingSimplexMap chart coface).w
  have hProduct : markedCovariantMappingSimplexInitialProductMap chart ≫ q = productToBase :=
    MarkedSSet.hom_ext (covariantMappingSimplexInitialProductMap_projection chart)
  let h := isPushout_markedCovariantMappingSimplex_firstCoface chart
  let transition := chart.map (homOfLE (Fin.zero_le (coface.toOrderHom 0)))
  have overlap : ((flat.map transition ▷ sharp.obj Δ[1]) ≫
      markedCovariantMappingSimplexInitialProductMap tailChart) ≫ tailToBase =
        (flat.obj (chart.obj 0) ◁ sharp.map (stdSimplex.map coface)) ≫ productToBase := by
    rw [← hTail, ← hProduct, ← Category.assoc, ← Category.assoc, h.w]
  let glued := h.desc tailToBase productToBase overlap
  exact ⟨glued, h.inl_desc _ _ _, h.inr_desc _ _ _⟩

end

end HigherToposTheory.Tests.MarkedMappingSimplexGluing
