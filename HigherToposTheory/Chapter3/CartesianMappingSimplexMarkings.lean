module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The two markings of a Cartesian mapping simplex

[HTT Remark 3.2.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=197)
(April 9, 2017, printed p. 179) compares two marked simplicial sets with the
same underlying mapping simplex `M(φ)` when its projection `p : M(φ) ⟶ Δⁿ`
is a Cartesian fibration:

* `MarkedSSet.natural p hp` is `M(φ)♮` of Definition 3.1.1.8, whose marked
  edges are the `p`-Cartesian edges;
* `markedCartesianMappingSimplex D` is `M♮(φ)` of Notation 3.2.2.3, whose
  marked edges have a degenerate coordinate in the last fiber.

The remark says that these need not coincide. Here `n = 0`: the projection
to `Δ⁰` of a quasicategory is a Cartesian fibration, so its Cartesian edges are
the equivalences, while `M♮(φ)` marks only the degenerate edges. For a
single quasicategory the second marking is always contained in the first
(`markedCartesianMappingSimplex_marked_subset_natural_zero`). For the nerve of
the walking isomorphism the containment is strict, because its forward edge is
an equivalence with distinct endpoints
(`exists_markedCartesianMappingSimplex_marked_ssubset_natural`).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For `n = 0` the projection of the mapping simplex is the map to the point. -/
private theorem cartesianMappingSimplexProjection_zero (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) :
    cartesianMappingSimplexProjection D = stdSimplex.isTerminalObj₀.from _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For `n = 0` the mapping simplex of a quasicategory projects to `Δ⁰` by a
Cartesian fibration. -/
theorem isCartesianFibration_cartesianMappingSimplexProjection_zero
    (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) [(D.obj (op 0)).Quasicategory] :
    IsCartesianFibration (cartesianMappingSimplexProjection D) := by
  let e := cartesianMappingSimplexZeroIso D
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  let : (cartesianMappingSimplex D).Quasicategory := quasicategory_of_innerFibration e.hom
  rw [cartesianMappingSimplexProjection_zero]
  exact MarkedSSet.isCartesianFibration_toPoint _

/-- The degenerate edge at a vertex is classified by its first degeneracy. -/
private theorem yonedaEquiv_symm_σ_zero {X : SSet.{u}} (y : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (X.σ 0 y) = (SSet.const y : (Δ[1] : SSet.{u}) ⟶ X) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change X.map (SimplexCategory.σ 0).op y = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
  rw [SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]

/-- For `n = 0` every edge marked in `M♮(φ)` (Notation 3.2.2.3) is marked in
`M(φ)♮` (Definition 3.1.1.8): it is degenerate, hence Cartesian. -/
theorem markedCartesianMappingSimplex_marked_subset_natural_zero
    (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)) :
    (markedCartesianMappingSimplex D).marked ⊆ (MarkedSSet.natural _ hp).marked := by
  intro e he
  let Z := cartesianMappingSimplexZeroIso D
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have hx : x ∈ (D.obj (op (mappingSimplexLastVertex f))).degenerate 1 :=
    (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D f x).1 he
  obtain rfl : f = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := SimplexCategory.eq_const_to_zero f
  let x₀ : (D.obj (op 0)) _⦋1⦌ := x
  have hx₀ : x₀ ∈ (D.obj (op 0)).degenerate 1 := hx
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx₀
  obtain ⟨i, y, hy⟩ := hx₀
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  have he' : SSet.yonedaEquiv.symm
      (⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, x⟩ : (cartesianMappingSimplex D) _⦋1⦌) =
      SSet.const (Z.inv.app _ y) :=
    (congrArg SSet.yonedaEquiv.symm ((cartesianMappingSimplexZeroIso_inv_app D _ x₀).symm.trans
      (congrArg (Z.inv.app _) hy.symm))).trans (by
        rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_σ_zero, SSet.const_comp])
  exact (congrArg (IsCartesianEdge (cartesianMappingSimplexProjection D)) he').mpr
    (hp.isCartesianEdge_const _)

/-- The forward edge of the walking isomorphism is not degenerate. -/
private theorem coherentIso_hom_not_degenerate :
    coherentIso.hom.edge ∉ coherentIso.{u}.degenerate 1 := by
  intro h
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
  obtain ⟨i, y, hy⟩ := h
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  have h₀ : coherentIso.{u}.δ 1 coherentIso.hom.edge = y := by
    rw [← hy]
    exact SSet.δ_comp_σ_succ_apply (S := coherentIso.{u}) (i := 0) y
  have h₁ : coherentIso.{u}.δ 0 coherentIso.hom.edge = y := by
    rw [← hy]
    exact SSet.δ_comp_σ_self_apply (S := coherentIso.{u}) (i := 0) y
  rw [coherentIso.hom.src_eq] at h₀
  rw [coherentIso.hom.tgt_eq] at h₁
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (h₀.trans h₁.symm))

/-- The constant one-object diagram at the nerve of the walking isomorphism. -/
private abbrev coherentIsoDiagram : (Fin 1)ᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj coherentIso

private theorem isCartesianFibration_coherentIsoDiagram :
    IsCartesianFibration (cartesianMappingSimplexProjection coherentIsoDiagram.{u}) :=
  let : (coherentIsoDiagram.{u}.obj (op 0)).Quasicategory :=
    inferInstanceAs (nerve WalkingIso.{u}).Quasicategory
  isCartesianFibration_cartesianMappingSimplexProjection_zero _

/-- The forward edge of the walking isomorphism in the mapping simplex. -/
private noncomputable abbrev coherentIsoEdge :
    (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex coherentIsoDiagram.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge ≫
    (cartesianMappingSimplexZeroIso coherentIsoDiagram).inv

private theorem yonedaEquiv_coherentIsoEdge :
    SSet.yonedaEquiv coherentIsoEdge.{u} =
      (⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, coherentIso.hom.edge⟩ :
        (cartesianMappingSimplex coherentIsoDiagram.{u}) _⦋1⦌) := by
  rw [coherentIsoEdge, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
    cartesianMappingSimplexZeroIso_inv_app]

private theorem coherentIsoEdge_not_mem :
    coherentIsoEdge.{u} ∉ (markedCartesianMappingSimplex coherentIsoDiagram.{u}).marked := by
  intro h
  change coherentIsoEdge ∈ cartesianMappingSimplexMarkedEdges _ at h
  rw [← SSet.yonedaEquiv.symm_apply_apply coherentIsoEdge, yonedaEquiv_coherentIsoEdge,
    cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm] at h
  exact coherentIso_hom_not_degenerate h

private theorem coherentIsoEdge_mem :
    coherentIsoEdge.{u} ∈
      (MarkedSSet.natural _ isCartesianFibration_coherentIsoDiagram.{u}).marked := by
  let : KanComplex (Δ[0] : SSet.{u}) := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : InnerFibration (cartesianMappingSimplexProjection coherentIsoDiagram.{u}) :=
    isCartesianFibration_coherentIsoDiagram.innerFibration
  rw [MarkedSSet.mem_natural_marked_iff, isCartesianEdge_iff_invStruct_of_kanBase]
  exact ⟨coherentIso.invStructOfEqMapHom
    (g := (cartesianMappingSimplexZeroIso coherentIsoDiagram).inv)
    (by rw [coherentIsoEdge, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]; rfl)⟩

/-- HTT Remark 3.2.2.4, strict form. For `n = 0` and the nerve of the walking
isomorphism, the projection is a Cartesian fibration, and the marking of
`M♮(φ)` (Notation 3.2.2.3) is strictly contained in that of `M(φ)♮`
(Definition 3.1.1.8). -/
theorem exists_markedCartesianMappingSimplex_marked_ssubset_natural :
    ∃ (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)),
      (markedCartesianMappingSimplex D).marked ⊂ (MarkedSSet.natural _ hp).marked :=
  ⟨coherentIsoDiagram, isCartesianFibration_coherentIsoDiagram,
    Set.ssubset_iff_subset_ne.2 ⟨markedCartesianMappingSimplex_marked_subset_natural_zero _ _,
      fun h ↦ coherentIsoEdge_not_mem (h ▸ coherentIsoEdge_mem)⟩⟩

/-- HTT Remark 3.2.2.4. A mapping simplex whose projection is a Cartesian
fibration can carry two different marked simplicial set structures: the marking
`M♮(φ)` of Notation 3.2.2.3 and the Cartesian marking `M(φ)♮` of
Definition 3.1.1.8. -/
theorem exists_markedCartesianMappingSimplex_ne_natural :
    ∃ (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)),
      markedCartesianMappingSimplex D ≠ MarkedSSet.natural _ hp := by
  obtain ⟨D, hp, h⟩ := exists_markedCartesianMappingSimplex_marked_ssubset_natural.{u}
  refine ⟨D, hp, fun he ↦ h.ne ?_⟩
  have := (MarkedSSet.mk.inj he).2
  exact eq_of_heq this

end HigherToposTheory
