import HigherToposTheory.Chapter3.MarkedCoherentStraightening

/-! A marked interval yields an actual marked edge with distinct endpoints in its
straightened value. A proper face inclusion transports the whole joined edge. -/

open CategoryTheory Limits HigherToposTheory SimplicialThickening SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace MarkedCoherentStraighteningExamples

noncomputable section

private abbrev I : SSet.{u} := Δ[1]
private abbrev Δ₂ : SSet.{u} := Δ[2]
private abbrev baseI := coherentRealization.obj I
private abbrev P := coherentMarkedStraightening (MarkedSSet.sharp.obj I) (𝟙 I) (𝟙 baseI)
private abbrev F := straighteningJoinedSimplex (𝟙 I) (𝟙 baseI) (𝟙 I)
private abbrev E := straighteningJoinedEdge (𝟙 I) (𝟙 baseI) (𝟙 I)

private abbrev i := coherentRealization.map (simplicialJoinInl I (Δ[0] : SSet.{u}))
private abbrev j := coherentRealization.map (simplicialJoinStdIso.{u} 1 0).hom

private def readTriangle : coherentRelativeCone (𝟙 I) (𝟙 baseI) ⟶ coherentRealization.obj Δ₂ :=
  pushout.desc j (i ≫ j) (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem joined_readTriangle : F ≫ readTriangle.{u} = 𝟙 _ := by
  let e := simplicialJoinStdIso.{u} 1 0
  let K := simplicialJoinBifunctor.{u}
  let s := e.inv ≫ K.map ((𝟙 I) ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hId : (𝟙 I) ×ₘ 𝟙 (Δ[0] : SSet.{u}) = 𝟙 (I, (Δ[0] : SSet.{u})) := rfl
  have hs : s = e.inv :=
    (congrArg (fun a ↦ e.inv ≫ K.map a) hId).trans
      ((congrArg (e.inv ≫ ·) (K.map_id _)).trans (Category.comp_id _))
  let l := pushout.inl i (coherentRealization.map (𝟙 I) ≫ 𝟙 baseI)
  have hl : l ≫ readTriangle = j := pushout.inl_desc _ _ _
  change (coherentRealization.map s ≫ l) ≫ readTriangle = _
  calc
    _ = coherentRealization.map s ≫ j :=
      (Category.assoc _ _ _).trans (congrArg (coherentRealization.map s ≫ ·) hl)
    _ = coherentRealization.map (e.inv ≫ e.hom) :=
      (congrArg (fun a ↦ coherentRealization.map a ≫ j) hs).trans
        (coherentRealization.map_comp _ _).symm
    _ = _ := (congrArg coherentRealization.map e.inv_hom_id).trans (coherentRealization.map_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem endpoints_distinct :
    stdSimplex.δ (1 : Fin 2) ≫ E.{u} ≠ stdSimplex.δ (0 : Fin 2) ≫ E.{u} := by
  let Inv := coherentRealizationStdSimplexIso.inv.app ⦋2⦌
  let Hom := coherentRealizationStdSimplexIso.hom.app ⦋2⦌
  let s := straighteningJoinedEdge_obj_source (𝟙 I) (𝟙 baseI) (𝟙 I)
  let t := straighteningJoinedEdge_obj_target (𝟙 I) (𝟙 baseI) (𝟙 I)
  have hiso : Inv ≫ F ≫ readTriangle.{u} ≫ Hom = 𝟙 _ := by
    rw [← Category.assoc F, joined_readTriangle, Category.id_comp]
    exact (coherentRealizationStdSimplexIso.app ⦋2⦌).inv_hom_id
  let H := readTriangle.{u} ≫ Hom
  have hh : Inv ≫ F ≫ H = 𝟙 _ := hiso
  let h0 := congrArg (fun K : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶
      cosimplicialThickening.{u}.obj ⦋2⦌ ↦ K.obj (triangleOrdinalVertex 0)) hh
  let h2 := congrArg (fun K : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶
      cosimplicialThickening.{u}.obj ⦋2⦌ ↦ K.obj (triangleOrdinalVertex 2)) hh
  have hs : H.obj ((coherentRelativeConeBase (𝟙 I) (𝟙 baseI)).obj
      (straighteningEdgeLabel (𝟙 I) (𝟙 baseI) (𝟙 I))) = triangleOrdinalVertex 0 :=
    (congrArg H.obj s).symm.trans h0
  have ht : H.obj (coherentRelativeConeApex (𝟙 I) (𝟙 baseI)) = triangleOrdinalVertex 2 :=
    (congrArg H.obj t).symm.trans h2
  have hc := homMap_comp (show (straighteningJoinedOrdinalSimplex (𝟙 I) (𝟙 baseI) (𝟙 I)) ≫ H =
      𝟙 (cosimplicialThickening.{u}.obj ⦋2⦌) from (Category.assoc _ _ _).trans hh)
      s t hs ht rfl rfl
  have heq : homMap (straighteningJoinedOrdinalSimplex (𝟙 I) (𝟙 baseI) (𝟙 I)) s t ≫ homMap H hs ht =
      𝟙 _ := hc.trans (Category.comp_id _)
  intro h
  have h' := congrArg (· ≫ homMap H hs ht) h
  rw [straighteningJoinedEdge_source, straighteningJoinedEdge_target, Category.assoc, Category.assoc,
    heq] at h'
  have hpath := (Category.comp_id _).symm.trans (h'.trans (Category.comp_id _))
  let a := triangleOrdinalVertex.{u} 0
  let b := triangleOrdinalVertex.{u} 1
  let c := triangleOrdinalVertex.{u} 2
  unfold thickeningVertexOfPath at hpath
  have hpaths := congrArg (fun k : ComposableArrows (a ⟶ c) 0 ↦ k.obj 0)
    (SSet.yonedaEquiv.symm.injective hpath)
  have hin := Iff.of_eq (congrArg (fun p : a ⟶ c ↦ b.as ∈ p.I) hpaths)
  change b.as ∈ ({a.as, c.as} : Set (ULift.{u} (Fin 3))) ↔
    b.as ∈ ({a.as, b.as} : Set (ULift.{u} (Fin 3))) ∪ {b.as, c.as} at hin
  exact (by simp [a, b, c] : b.as ∉ ({a.as, c.as} : Set (ULift.{u} (Fin 3))))
    (hin.mpr (Or.inl (by simp)))

example :
    E.{u} ∈ (P.value (straighteningEdgeLabel (𝟙 I) (𝟙 baseI) (𝟙 I))).marked ∧
      stdSimplex.δ (1 : Fin 2) ≫ E.{u} ≠ stdSimplex.δ (0 : Fin 2) ≫ E.{u} :=
  ⟨straighteningJoinedEdge_mem (MarkedSSet.sharp.obj I) (𝟙 I) (𝟙 baseI) (Set.mem_univ _),
    endpoints_distinct⟩

private abbrev face : I.{u} ⟶ Δ₂ := stdSimplex.δ (2 : Fin 3)
private abbrev faceMap : MarkedSSet.sharp.obj I.{u} ⟶ MarkedSSet.sharp.obj Δ₂ :=
  MarkedSSet.sharp.map face
private abbrev base₂ := coherentRealization.obj Δ₂
private abbrev faceLabel := straighteningEdgeLabel face (𝟙 base₂) (𝟙 I)
private abbrev faceStraighteningMap :=
  coherentMarkedStraighteningMap (𝟙 base₂) faceMap (Category.comp_id (face : I.{u} ⟶ Δ₂))

/-- The marked interval over the initial face maps into the marked triangle over itself. -/
example :
    straighteningJoinedEdge face (𝟙 base₂) (𝟙 I) ≫
        (MarkedSimplicialPresheafDiagram.component faceStraighteningMap faceLabel).hom ∈
      ((coherentMarkedStraightening (MarkedSSet.sharp.obj Δ₂) (𝟙 Δ₂)
        (𝟙 base₂)).value faceLabel).marked :=
  (MarkedSimplicialPresheafDiagram.component faceStraighteningMap faceLabel).map_mem
    (straighteningJoinedEdge_mem (MarkedSSet.sharp.obj I) face (𝟙 base₂) (Set.mem_univ _))


end

end MarkedCoherentStraighteningExamples
