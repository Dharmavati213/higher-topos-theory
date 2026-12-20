module

import HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter4.IntervalIdempotentObstruction

/-!
# Original-map witnesses for HTT Proposition 4.4.5.20
-/

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem WalkingIdempotentEnd uliftStdIso)

namespace HigherToposTheory.Examples

noncomputable section

open WalkingRetract CoherentNerveBoundaryFillers

private abbrev walkingVertex : (IdemPlus : SSet.{0}) _⦋0⦌ := nerveEquiv.symm X

private def loop : (IdemPlus : SSet.{0}).Edge walkingVertex walkingVertex :=
  nerve.edgeMk e.{0}

set_option backward.isDefEq.respectTransparency false in
private theorem loop_ne_id : loop ≠ Edge.id (X := IdemPlus.{0}) walkingVertex := by
  intro h
  apply e_ne_id
  rw [← nerve.edgeMk_id] at h
  have h' := congrArg nerve.homEquiv h
  simpa only [loop, nerve.homEquiv_edgeMk] using h'

set_option backward.isDefEq.respectTransparency false in
example : loop ≠ Edge.id (X := IdemPlus.{0}) walkingVertex ∧
    HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint (C := IdemPlus.{0}) (x := walkingVertex) loop) := by
  constructor
  · exact loop_ne_id
  · apply hasCoherentIdempotentTriangle_of_idem_extension
    refine ⟨idemToIdemPlus, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
    let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
    have h : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
    change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
    rw [h, nerveMap_app_mk₁, idemInclusion_map_idempotent]

private def walkingTetrahedron : (Δ[3] : SSet.{0}) ⟶ IdemPlus :=
  SSet.yonedaEquiv.symm (idemChainE 3) ≫ idemToIdemPlus

set_option backward.isDefEq.respectTransparency false in
/-- The actual boundary of the walking retract's idempotent tetrahedron has
a nonidentity edge and gives a commuting endpoint square. -/
example :
    let b := (SSet.boundary.{0} 3).ι ≫ walkingTetrahedron
    (stdSimplex.δ 2 ≫ boundary.ι 3 ≫ b = SSet.yonedaEquiv.symm loop.edge) ∧
      loop ≠ Edge.id walkingVertex ∧
      CoherentNerveTetrahedronCommutes
        (D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj IdemPlus.{0}))
        (b ≫ topologicalCoherentRealizationAdjunction.unit.app IdemPlus.{0}) := by
  let b := (SSet.boundary.{0} 3).ι ≫ walkingTetrahedron
  refine ⟨?_, loop_ne_id, (exists_tetrahedron_iff_coherentNerveTetrahedronCommutes b).mp
    ⟨walkingTetrahedron, rfl⟩⟩
  have hδ {n : ℕ} (i : Fin (n + 2)) : (Idem : SSet.{0}).δ i (idemChainE (n + 1)) = idemChainE n :=
    (idem_mem_nonDegenerate_iff _).mp
      (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).mpr rfl))
  dsimp only [b, walkingTetrahedron]
  rw [← Category.assoc (boundary.ι 3), boundary.ι_ι, ← Category.assoc (stdSimplex.δ 3),
    stdSimplex.δ_comp_yonedaEquiv_symm, hδ,
    ← Category.assoc (stdSimplex.δ 2), stdSimplex.δ_comp_yonedaEquiv_symm, hδ]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
  let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
  have h : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
  change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
  rw [h, nerveMap_app_mk₁, idemInclusion_map_idempotent]

private def walkingTriangle : (Δ[2] : SSet.{0}) ⟶ IdemPlus :=
  SSet.yonedaEquiv.symm (idemChainE 2) ≫ idemToIdemPlus

set_option backward.isDefEq.respectTransparency false in
private theorem walkingTriangle_edge (i : Fin 3) :
    stdSimplex.δ i ≫ walkingTriangle = SSet.yonedaEquiv.symm loop.edge := by
  have hδ := (idem_mem_nonDegenerate_iff _).mp
    (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).mpr
      (rfl : idemChainE.{0} 2 = idemChainE 2)))
  dsimp only [walkingTriangle]
  rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hδ]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let a := SingleObj.star (ULift.{0} WalkingIdempotentEnd)
  let f : a ⟶ a := ULift.up WalkingIdempotentEnd.idempotent
  have he : idemChainE.{0} 1 = ComposableArrows.mk₁ f := ComposableArrows.ext₁ rfl rfl rfl
  change (nerveMap idemInclusion).app (Opposite.op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0}
  rw [he, nerveMap_app_mk₁, idemInclusion_map_idempotent]

set_option backward.isDefEq.respectTransparency false in
/-- The original quasicategory has a filler of the three literal nonidentity
edges whose image realizes the selected class at the two prescribed endpoints. -/
example :
    let b := (boundary.{0} 2).ι ≫ walkingTriangle
    let η := topologicalCoherentRealizationAdjunction.unit.app IdemPlus.{0}
    let D := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj IdemPlus.{0})
    let B : (∂Δ[2] : SSet.{0}) ⟶ simplicialNerveFunctor.obj D := b ≫ η
    let t : NerveFillers B := ⟨walkingTriangle ≫ η, (Category.assoc _ _ _).symm⟩
    ∃ (s : (Δ[2] : SSet.{0}) ⟶ IdemPlus) (hs : (boundary 2).ι ≫ s = b),
      (∀ i : Fin 3, stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm loop.edge) ∧
      loop ≠ Edge.id walkingVertex ∧
      SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge B
        ⟨s ≫ η, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) hs)⟩) =
      SSet.FundamentalGroupoid.homMk (coherentNerveTriangleEdge B t) := by
  dsimp only
  obtain ⟨s, hs, hclass⟩ := exists_triangle_realizing_coherentRealization_class
    ((boundary 2).ι ≫ walkingTriangle) (SSet.FundamentalGroupoid.homMk
      (coherentNerveTriangleEdge _ ⟨walkingTriangle ≫ _, (Category.assoc _ _ _).symm⟩))
  refine ⟨s, hs, fun i ↦ ?_, loop_ne_id, hclass⟩
  rw [← boundary.ι_ι, Category.assoc, hs, ← Category.assoc, boundary.ι_ι]
  exact walkingTriangle_edge i

set_option backward.isDefEq.respectTransparency false in
/-- Every triangle of the repeated cone on the walking retract has the
literal nonidentity loop as its base edge. -/
example :
    ∃ c : simplicialJoin (natSpine.{0} : SSet.{0}) (Δ[0] : SSet.{0}) ⟶ IdemPlus,
      (∀ n, natSpineSucc n ≫ simplicialJoinInl _ _ ≫ c = SSet.yonedaEquiv.symm loop.edge) ∧
      loop ≠ Edge.id walkingVertex := by
  let e := SSet.yonedaEquiv.symm loop.edge
  have he : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e := by
    dsimp only [e]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      loop.tgt_eq, loop.src_eq]
  obtain ⟨c, hc, _⟩ := exists_natSpine_repeated_triangle_cone e walkingTriangle he walkingTriangle_edge
  exact ⟨c, fun n ↦ by rw [hc, natSpineSucc_diagram], loop_ne_id⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two composition triangles of the walking retract give an `Idem`
extension on its nonidentity endomorphism. -/
example : ∃ F : (Idem : SSet.{0}) ⟶ IdemPlus,
    SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm loop.edge ∧
    loop ≠ Edge.id walkingVertex := by
  obtain ⟨A⟩ := (nerve.nonempty_compStruct_iff i.{0} r.{0} (𝟙 Y)).2 i_comp_r
  obtain ⟨B⟩ := (nerve.nonempty_compStruct_iff r.{0} i.{0} e.{0}).2 r_comp_i
  have A' : Edge.CompStruct (nerve.edgeMk i.{0}) (nerve.edgeMk r.{0})
      (Edge.id (X := IdemPlus.{0}) (nerveEquiv.symm Y)) := by
    rw [← nerve.edgeMk_id]
    exact A
  obtain ⟨F, hF⟩ := exists_idem_extension_of_retraction_triangles A' B
  exact ⟨F, hF, loop_ne_id⟩


set_option backward.isDefEq.respectTransparency false in
/-- The converse on the actual image of the walking retract's nonidentity
edge returns an extension with exactly that edge in the original nerve. -/
example : ∃ F : (Idem : SSet.{0}) ⟶ IdemPlus,
    SSet.yonedaEquiv.symm (idemChainE 1) ≫ F = SSet.yonedaEquiv.symm loop.edge ∧
    loop ≠ Edge.id walkingVertex := by
  have ht (i : Fin 4) : stdSimplex.δ i ≫ walkingTetrahedron = walkingTriangle := by
    have hδ := (idem_mem_nonDegenerate_iff _).mp
      (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).mpr
        (rfl : idemChainE.{0} 3 = idemChainE 3)))
    rw [walkingTetrahedron, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hδ]
    rfl
  have h := (hasCoherentIdempotentTriangle_iff_exists_tetrahedron loop).2
    ⟨walkingTriangle, walkingTetrahedron, walkingTriangle_edge, ht⟩
  obtain ⟨F, hF⟩ := exists_idem_extension_of_printedYoneda_image loop
    (hasCoherentIdempotentTriangle_ulift_map (printedYonedaEmbedding IdemPlus) loop h)
  exact ⟨F, hF, loop_ne_id⟩

set_option backward.isDefEq.respectTransparency false in
/-- The image of the literal nonidentity triangle has the path obtained by
applying the actual Yoneda map to the endpoints of its lifted triangle. -/
example :
    let s := (uliftStdIso.{0, 1} ⦋2⦌).inv ≫ SSet.uliftFunctor.map walkingTriangle
    let j := printedYonedaEmbedding IdemPlus.{0}
    loop ≠ Edge.id walkingVertex ∧
      coherentRealizationTrianglePath s ≫ coherentRealizationTriangleHomMap s j =
        coherentRealizationTrianglePath (s ≫ j) :=
  ⟨loop_ne_id, coherentRealizationTrianglePath_postcomp _ _⟩

open IntervalIdempotentObstruction in
/-- The interval loop is idempotent in the homotopy category and fails
the coherence equation in its actual endomorphism mapping groupoid. -/
example :
    SSet.HomotopyCategory.homMk intervalSpaceLoop ≫ SSet.HomotopyCategory.homMk intervalSpaceLoop =
      SSet.HomotopyCategory.homMk intervalSpaceLoop ∧
    ¬ HasCoherentIdempotentTriangle (coherentRealizationEndomorphismPoint intervalSpaceLoop) :=
  ⟨intervalSpaceLoop_idempotent, fun h ↦ intervalSpaceEdge_no_extension
    ((exists_idem_extension_iff_hasCoherentIdempotentTriangle intervalSpaceLoop).2 h)⟩

end

end HigherToposTheory.Examples
