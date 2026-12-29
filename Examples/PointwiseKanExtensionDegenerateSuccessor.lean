module

import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateSuccessor
import HigherToposTheory.Chapter1.TypesPushouts
import LeanFormalizations.Quasicategories.AugmentedOrdinalVertices

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open AugmentedSimplexCategory (inl' inr' inl'_eval inr'_eval tensorHomOf)

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev rightFace : (Δ[1] : SSet.{1}) ⟶ Δ[2] :=
  SSet.stdSimplex.map (inr' ⦋0⦌ ⦋1⦌)

private abbrev rightCollapse : (Δ[1] : SSet.{1}) ⟶ Δ[0] :=
  SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))

private abbrev B := pushout rightFace rightCollapse
private abbrev topSimplex : (Δ[2] : SSet.{1}) ⟶ B := pushout.inl _ _
private abbrev collapsedVertex : (Δ[0] : SSet.{1}) ⟶ B := pushout.inr _ _

private theorem image_lift {n : ℕ} (y : (Δ[n] : SSet.{1}) ⟶ B) :
    ∃ f : ⦋n⦌ ⟶ ⦋2⦌, y = SSet.stdSimplex.map f ≫ topSimplex := by
  have hp := (IsPushout.of_hasPushout rightFace rightCollapse).map
    ((evaluation _ (Type 1)).obj (op ⦋n⦌))
  obtain ⟨w, hw⟩ | ⟨v, _, hv⟩ := Types.eq_or_eq_of_isPushout' hp (SSet.yonedaEquiv y)
  · refine ⟨SSet.stdSimplex.objEquiv w, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
    exact hw.symm
  · exact (hv ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0),
      SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩).elim

private theorem image_cancel_at_zero {n : ℕ} {f g : ⦋n⦌ ⟶ ⦋2⦌}
    (hf : f.toOrderHom 0 = 0)
    (h : SSet.stdSimplex.map f ≫ topSimplex = SSet.stdSimplex.map g ≫ topSimplex) : f = g := by
  have hp := (IsPushout.of_hasPushout rightFace rightCollapse).map
    ((evaluation _ (Type 1)).obj (op ⦋n⦌))
  have hx : SSet.stdSimplex.objEquiv.symm f ∉ Set.range
      (((evaluation _ (Type 1)).obj (op ⦋n⦌)).map rightFace) := by
    rintro ⟨w, hw⟩
    have he : SSet.stdSimplex.objEquiv w ≫ inr' ⦋0⦌ ⦋1⦌ = f :=
      congrArg SSet.stdSimplex.objEquiv hw
    have h₀ := congrArg (fun k : ⦋n⦌ ⟶ ⦋2⦌ ↦ (k.toOrderHom 0).val) he
    change ((inr' ⦋0⦌ ⦋1⦌).toOrderHom ((SSet.stdSimplex.objEquiv w).toOrderHom 0)).val =
      (f.toOrderHom 0).val at h₀
    simp only [inr'_eval, Fin.val_cast, Fin.val_natAdd, hf, Fin.val_zero] at h₀
    omega
  have hxy := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
    SSet.yonedaEquiv_map] at hxy
  exact SSet.stdSimplex.objEquiv.symm.injective (eq_of_isPushout_of_notMem_range hp hx hxy)

private theorem top_nondegenerate : SSet.yonedaEquiv topSimplex ∈ B.nonDegenerate 2 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.mem_degenerate_iff]
  rintro ⟨m, hm, k, _, y, hy⟩
  obtain ⟨j, hj⟩ := image_lift (SSet.yonedaEquiv.symm y)
  have h : SSet.stdSimplex.map (𝟙 ⦋2⦌) ≫ topSimplex =
      SSet.stdSimplex.map (k ≫ j) ≫ topSimplex := by
    apply SSet.yonedaEquiv.injective
    rw [CategoryTheory.Functor.map_id, Category.id_comp, SSet.stdSimplex.map_comp,
      Category.assoc, ← hj, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact hy.symm
  have he := image_cancel_at_zero rfl h
  have : Mono k := mono_of_mono_fac he.symm
  exact (Nat.not_lt_of_ge (SimplexCategory.len_le_of_mono k)) hm

private abbrev atVertex (j : Fin 3) : (Δ[0] : SSet.{1}) ⟶ B :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) ≫ topSimplex

private def selected : ObjectProperty B.HomotopyCategory :=
  fun a ↦ SSet.HomotopyCategory.objEquiv a = SSet.yonedaEquiv (atVertex 0)

private theorem objEquiv_vertexAt {n : ℕ} (x : (Δ[n] : SSet.{1}) ⟶ B) (j : Fin (n + 1)) :
    SSet.HomotopyCategory.objEquiv (vertexAt (SSet.yonedaEquiv x) j) =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫ x) := by
  unfold vertexAt
  rw [SSet.yonedaEquiv_naturality]
  rfl

private theorem firstVertex_ne_collapsed : atVertex 0 ≠ collapsedVertex := by
  intro h
  have h₁ : atVertex 1 = collapsedVertex := by
    have hface :
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ inr' ⦋0⦌ ⦋1⦌ =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have hpt : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ :=
      Subsingleton.elim _ _
    change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ topSimplex = _
    rw [← hface, SSet.stdSimplex.map_comp, Category.assoc, pushout.condition, ← Category.assoc,
      ← SSet.stdSimplex.map_comp, hpt, CategoryTheory.Functor.map_id, Category.id_comp]
  have e := image_cancel_at_zero (f := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (g := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) rfl (h.trans h₁.symm)
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun k : ⦋0⦌ ⟶ ⦋2⦌ ↦ k.toOrderHom 0) e)

private abbrev σ := rightFace ≫ topSimplex

private theorem suffix_is_degenerate : SSet.yonedaEquiv σ ∈ B.degenerate 1 := by
  let a : DegeneracyFactorization σ :=
    ⟨0, by decide, SimplexCategory.σ 0, inferInstance, collapsedVertex, pushout.condition.symm⟩
  exact DegeneracyFactorization.nonempty_iff.1 ⟨a⟩

private theorem suffix_starts_outside : ¬ selected (vertexAt (SSet.yonedaEquiv σ) 0) := by
  unfold selected
  rw [objEquiv_vertexAt]
  intro h
  apply firstVertex_ne_collapsed
  have h' := SSet.yonedaEquiv.injective h
  rw [show σ = rightCollapse ≫ collapsedVertex from pushout.condition, ← Category.assoc,
    ← SSet.stdSimplex.map_comp] at h'
  have he : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ :=
    Subsingleton.elim _ _
  rwa [he, CategoryTheory.Functor.map_id, Category.id_comp, eq_comm] at h'

private abbrev edge : OutsideSimplex selected :=
  ⟨1, ⟨B.map (inr' ⦋0⦌ ⦋1⦌).op (SSet.yonedaEquiv topSimplex), by
    rw [SSet.yonedaEquiv_naturality]
    exact suffix_starts_outside⟩⟩

private def earlier : Set (OutsideSimplex selected) := {t | t.1 < 1}

private theorem degenerate_edge : edge.2.val ∈ B.degenerate edge.1 := by
  change B.map (inr' ⦋0⦌ ⦋1⦌).op (SSet.yonedaEquiv topSimplex) ∈ B.degenerate 1
  rw [SSet.yonedaEquiv_naturality]
  exact suffix_is_degenerate

private theorem prefix_selected (a : Fin 1) :
    selected (vertexAt (SSet.yonedaEquiv topSimplex) ((inl' ⦋0⦌ ⦋1⦌).toOrderHom a)) := by
  have : a = 0 := Subsingleton.elim _ _
  subst a
  unfold selected
  rw [objEquiv_vertexAt]
  rfl

private theorem new_probe :
    ∃ z : (Δ[0] : SSet.{1}) ⟶ cellLink selected edge,
      mixedCellMap selected edge z (𝟙 ⦋1⦌) = topSimplex ∧
        SSet.yonedaEquiv z ∉ (degenerateCellLink selected edge).obj (op ⦋0⦌) := by
  obtain ⟨z, hz, _⟩ := existsUnique_mixedCellProbe selected (p := 0) (q := 1)
    (SSet.yonedaEquiv topSimplex) prefix_selected
  let z' : (Δ[0] : SSet.{1}) ⟶ cellLink selected edge := z
  have hzz :
      probeEvaluation (fullSubcategory B selected).ι (SSet.yonedaEquiv.symm edge.2.val) z' =
        (simplicialJoinStdIso 0 1).hom ≫ topSimplex := by
    rw [Equiv.symm_apply_apply] at hz
    exact hz
  refine ⟨z', ?_, ?_⟩
  · apply (cancel_epi (simplicialJoinStdIso 0 1).hom).1
    calc
      _ = rightRestriction (𝟙 ⦋1⦌) ≫ probeEvaluation (fullSubcategory B selected).ι
          (SSet.yonedaEquiv.symm edge.2.val) z' :=
        mixedCellMap_classification selected edge z' (𝟙 ⦋1⦌)
      _ = _ := by rw [rightRestriction_id, Category.id_comp, hzz]
  · intro h
    obtain ⟨a, g, hg⟩ := (mem_degenerateLink_iff_join_factor _ _).1 h
    rw [Equiv.symm_apply_apply] at hg
    change rightRestriction a.quotient ≫ g =
      probeEvaluation (fullSubcategory B selected).ι (SSet.yonedaEquiv.symm edge.2.val) z' at hg
    rw [hzz] at hg
    let w := (simplicialJoinStdIso 0 a.dim).inv ≫ g
    have hk : Epi (tensorHomOf (𝟙 ⦋0⦌) a.quotient) :=
      AugmentedSimplexCategory.epi_tensorHomOf _ _
    have htop : SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋0⦌) a.quotient) ≫ w = topSimplex := by
      apply (cancel_epi (simplicialJoinStdIso 0 1).hom).1
      have hn : rightRestriction (X := (Δ[0] : SSet.{1})) a.quotient ≫
          (simplicialJoinStdIso 0 a.dim).hom =
        (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map
          (tensorHomOf (𝟙 ⦋0⦌) a.quotient) := by
        simpa only [CategoryTheory.Functor.map_id SSet.stdSimplex] using
          simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) a.quotient
      rw [← Category.assoc, ← hn, Category.assoc]
      dsimp only [w]
      rw [Iso.hom_inv_id_assoc, hg]
    apply ((SSet.mem_nonDegenerate_iff_notMem_degenerate B _).1 top_nondegenerate)
    rw [SSet.mem_degenerate_iff]
    refine ⟨0 + a.dim + 1, by have := a.proper; change a.dim < 1 at this; omega,
      tensorHomOf (𝟙 ⦋0⦌) a.quotient, hk, SSet.yonedaEquiv w, ?_⟩
    rw [SSet.yonedaEquiv_naturality, htop]

-- The collapsed vertex, which is the quotient of the new suffix, already
-- belongs to the preceding stage.
example : SSet.yonedaEquiv collapsedVertex ∈ (suffixStage selected earlier).obj (op ⦋0⦌) := by
  have hout : ¬ selected (vertexAt (SSet.yonedaEquiv collapsedVertex) 0) := by
    unfold selected
    rw [objEquiv_vertexAt]
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [h, CategoryTheory.Functor.map_id, Category.id_comp]
    exact fun e ↦ firstVertex_ne_collapsed (SSet.yonedaEquiv.injective e.symm)
  exact mem_suffixStage_of_outside_zero selected hout earlier Nat.zero_lt_one

-- Collapsing the final edge of a triangle makes its suffix degenerate
-- while the triangle itself appears for the first time at the edge stage.
example : SSet.yonedaEquiv topSimplex ∉ (suffixStage selected earlier).obj (op ⦋2⦌) ∧
    SSet.yonedaEquiv topSimplex ∈ (suffixStage selected (insert edge earlier)).obj (op ⦋2⦌) ∧
    IsPushout (outsideDegenerateBoundaryLift selected (U := earlier) edge (fun _ h ↦ h)
      degenerate_edge) (outsideDegenerateBoundary selected edge).ι
      (SSet.Subcomplex.homOfLE (suffixStage_mono selected (Set.subset_insert edge earlier)))
      (outsideCellLift selected earlier edge) := by
  obtain ⟨z, hz, hnew⟩ := new_probe
  have hs : edge ∉ earlier := Nat.lt_irrefl _
  have hd : ∀ t ∈ earlier, t.1 ≤ edge.1 := fun _ h ↦ Nat.le_of_lt h
  refine ⟨?_, ?_, isPushout_degenerate_outsideCell_successor selected edge
    (fun _ h ↦ h) hd hs degenerate_edge⟩
  · rw [← hz]
    exact not_mem_suffixStage_of_mixed_outside_degenerateLink selected edge hd hs z hnew (𝟙 ⦋1⦌)
  · apply range_outsideCellEvaluation_le selected ⟨edge, Set.mem_insert edge earlier⟩
    let y := SSet.stdSimplex.map (𝟙 ⦋1⦌)
    refine ⟨SSet.yonedaEquiv (joinedProbe z y), ?_⟩
    change (outsideCellEvaluation selected edge).app (op ⦋2⦌)
      (SSet.yonedaEquiv (joinedProbe z y)) = SSet.yonedaEquiv topSimplex
    rw [← SSet.yonedaEquiv_comp, joinedProbe_evaluation_eq_mixedCellMap]
    have hy : SSet.stdSimplex.preimage y = 𝟙 ⦋1⦌ :=
      SSet.stdSimplex.map_injective (SSet.stdSimplex.map_preimage y)
    rw [hy, hz]

end

end HigherToposTheory.PointwiseKanExtension.Examples
