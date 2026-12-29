module

public import HigherToposTheory.Chapter3.MarkedPrismGenerators

/-!
# The prism with only its final vertical edge marked

[HTT Lemma 3.2.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=191)
(April 9, 2017, printed p. 173) uses the terminal sheet and boundary prism with the
marking induced from a product in which only the final vertical edge and the
degenerate edges are marked.

The underlying filtration is the terminal-prism filtration. At each inner
attachment the final vertical edge is already in the boundary prism. At the
last attachment it comes from the final edge of the attached simplex. This
last argument also applies in degree zero, when the domain is the terminal
vertex of the interval.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
  SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The edge `{n} × Δ¹` in the product prism. -/
def finalVertexPrismEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 _)

/-- The final edge of the last simplex of the filtration is the final vertical edge. -/
theorem finalEdge_comp_prismSimplex_last (n : ℕ) :
    finalEdge n ≫ prismSimplex (Fin.last n) = finalVertexPrismEdge.{u} n := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [finalVertexPrismEdge, lift_fst]
    exact finalEdge_comp_prismSimplex_last_fst n
  · rw [finalVertexPrismEdge, lift_snd]
    apply stdSimplex_edge_ext
    · change (prismWalk (Fin.last n) (Fin.last n).castSucc).2 = 0
      exact prismWalk_snd_of_le _ _ (by simp)
    · change (prismWalk (Fin.last n) (Fin.last (n + 1))).2 = 1
      exact prismWalk_snd_of_lt _ _ (by simp)

/-- The product prism with the final vertical edge and every degenerate edge marked. -/
def finalVertexMarkedPrism (n : ℕ) : MarkedSSet.{u} where
  obj := Δ[n] ⊗ Δ[1]
  marked := {e | e = finalVertexPrismEdge n ∨ ∃ x, SSet.const x = e}
  const_mem x := Or.inr ⟨x, rfl⟩

/-- The terminal sheet joined with the boundary prism, with its induced marking. -/
abbrev finalVertexMarkedPrismInclusion (n : ℕ) :
    (finalVertexMarkedPrism.{u} n).comap (terminalPrism n).ι ⟶ finalVertexMarkedPrism n :=
  (finalVertexMarkedPrism n).comapHom (terminalPrism n).ι

private abbrev stage (n k : ℕ) : MarkedSSet.{u} :=
  (finalVertexMarkedPrism n).comap (terminalPrismStage n k).ι

private theorem innerStage_pushout {n : ℕ} (k : Fin (n + 1)) (hk : k.val < n) :
    IsPushout (flat.map (horn (n + 1) k.succ).ι)
      ((flatHomEquiv _ (stage n k.val)).symm
        ((terminalPrismStage n k.val).lift _ (range_horn_le_terminalPrismStage.{u} k)))
      ((flatHomEquiv _ (stage n (k.val + 1))).symm
        ((terminalPrismStage n (k.val + 1)).lift _ (range_prismSimplex_le_terminalPrismStage_succ k)))
      ((finalVertexMarkedPrism n).comapHomOfLE (terminalPrismStage_le_succ k)) := by
  refine isPushout_of_isPushout_hom (terminalPrismStage_isPushout k) ?_
  rintro e (h | ⟨x, h⟩)
  · have he : SSet.yonedaEquiv (e ≫ (terminalPrismStage n (k.val + 1)).ι) ∈
        (terminalPrism n).obj (op ⦋1⦌) := by
      have hm := mem_terminalPrism_of_const (by omega : 1 ≤ n)
        (finalVertexPrismEdge.{u} n) (by rw [finalVertexPrismEdge, lift_fst])
      exact (congrArg SSet.yonedaEquiv h).symm ▸ hm
    let edge := (terminalPrismStage n k.val).lift
      (e ≫ (terminalPrismStage n (k.val + 1)).ι)
      (by
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
        exact terminalPrism_le_stage n k.val _ he)
    refine Or.inr (Or.inl ⟨edge, Or.inl h, ?_⟩)
    exact (cancel_mono (terminalPrismStage n (k.val + 1)).ι).1 rfl
  · exact Or.inr (Or.inr ⟨_, (eq_const_of_comp_eq_const
      (terminalPrismStage.{u} n (k.val + 1)).ι h.symm).symm⟩)

private theorem lastSimplex_preservesMarking {n : ℕ} {e : Δ[1] ⟶ Δ[n + 1]}
    (h : e ∈ (stdSimplexFinalEdgeMarked n).marked) :
    e ≫ prismSimplex (Fin.last n) ∈ (finalVertexMarkedPrism.{u} n).marked := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact Or.inl (finalEdge_comp_prismSimplex_last n)
  · exact Or.inr ⟨_, (SSet.const_comp _ _).symm⟩

private def lastStageAttach (n : ℕ) :
    (stdSimplexFinalEdgeMarked n).comap Λ[n + 1, Fin.last (n + 1)].ι ⟶
      stage.{u} n (Fin.last n).val where
  hom := (terminalPrismStage n (Fin.last n).val).lift _
    (range_horn_le_terminalPrismStage (Fin.last n))
  map_mem {e} he := by
    change e ≫ Λ[n + 1, Fin.last (n + 1)].ι ≫ prismSimplex (Fin.last n) ∈ (finalVertexMarkedPrism n).marked
    rw [← Category.assoc]
    exact lastSimplex_preservesMarking he

private def lastStageSimplex (n : ℕ) :
    stdSimplexFinalEdgeMarked n ⟶ stage.{u} n ((Fin.last n).val + 1) where
  hom := (terminalPrismStage n ((Fin.last n).val + 1)).lift _
    (range_prismSimplex_le_terminalPrismStage_succ (Fin.last n))
  map_mem he := lastSimplex_preservesMarking he

private theorem lastStage_pushout (n : ℕ) :
    IsPushout (lastHornInclusion n) (lastStageAttach.{u} n) (lastStageSimplex n)
      ((finalVertexMarkedPrism n).comapHomOfLE (terminalPrismStage_le_succ _)) := by
  refine isPushout_of_isPushout_hom (terminalPrismStage_isPushout (Fin.last n)) ?_
  rintro e (h | ⟨x, h⟩)
  · refine Or.inl ⟨finalEdge n, Or.inl rfl, ?_⟩
    apply (cancel_mono (terminalPrismStage n ((Fin.last n).val + 1)).ι).1
    exact (finalEdge_comp_prismSimplex_last n).trans h.symm
  · exact Or.inr (Or.inr ⟨_, (eq_const_of_comp_eq_const
      (terminalPrismStage.{u} n ((Fin.last n).val + 1)).ι h.symm).symm⟩)

private theorem markedAnodyne_stageStep {n : ℕ} (k : Fin (n + 1)) :
    markedAnodyne ((finalVertexMarkedPrism.{u} n).comapHomOfLE (terminalPrismStage_le_succ k)) := by
  apply innerAndLastHornSaturation_le_markedAnodyne
  by_cases hk : k.val < n
  · exact innerAndLastHornSaturation.of_isPushout (innerStage_pushout k hk).flip
      (le_weakSaturation _ _ (Or.inl ⟨n + 1, k.succ, Fin.succ_pos _,
        by rw [Fin.lt_def]; simp only [Fin.val_succ, Fin.val_last]; omega⟩))
  · obtain rfl : k = Fin.last n := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    exact innerAndLastHornSaturation.of_isPushout (lastStage_pushout n).flip
      (le_weakSaturation _ _ (Or.inr ⟨n⟩))

/-- HTT Lemma 3.2.1.8. The terminal sheet union the boundary prism, with the induced
marking from the prism with only the final vertical edge marked beyond degeneracies,
includes into that prism by a marked-anodyne map. -/
theorem markedAnodyne_finalVertexMarkedPrismInclusion (n : ℕ) :
    markedAnodyne (finalVertexMarkedPrismInclusion.{u} n) := by
  have stages : ∀ j ≤ n + 1,
      markedAnodyne ((finalVertexMarkedPrism.{u} n).comapHomOfLE (terminalPrism_le_stage n j)) := by
    intro j hj
    induction j with
    | zero =>
      have start (A : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex) (h : terminalPrism n ≤ A)
          (he : A = terminalPrism n) :
          markedAnodyne ((finalVertexMarkedPrism n).comapHomOfLE h) := by
        subst he
        exact markedAnodyne.id_mem _
      exact start _ _ (terminalPrismStage_zero n)
    | succ j ih =>
      exact markedAnodyne.comp_mem _ _ (ih (by omega))
        (markedAnodyne_stageStep (n := n) ⟨j, by omega⟩)
  have finish (A : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex) (h : terminalPrism n ≤ A)
      (he : A = ⊤) (hA : markedAnodyne ((finalVertexMarkedPrism n).comapHomOfLE h)) :
      markedAnodyne (finalVertexMarkedPrismInclusion.{u} n) := by
    subst he
    let topInclusion := (finalVertexMarkedPrism.{u} n).comapHom
      (⊤ : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex).ι
    let : IsIso topInclusion := isIso_comapHom_top _
    exact markedAnodyne.comp_mem _ topInclusion hA (markedAnodyne.of_isIso topInclusion)
  exact finish _ _ (terminalPrismStage_last n) (stages _ le_rfl)

end HigherToposTheory.MarkedSSet
