module

import HigherToposTheory.Chapter4.RelativeColimitBaseChange

/-!
Positive witnesses and a negative control for HTT Lemma 4.3.1.13, Proposition 4.3.1.14,
Corollary 4.3.1.15, and Corollary 4.3.1.16.

1. Positive witnesses: for the Cartesian projection `projection : Δ[1] ⟶ Δ[0]`, vertex `0` is
   initial in the fiber `Δ[1]`, hence `projection`-initial in `Δ[1]` (Proposition 4.3.1.14),
   its image `(0, id)` is initial in `Δ[1] ×_{Δ[0]} (Δ[0])_{*/}` (Lemma 4.3.1.13), and the
   empty-base cone at `0` is a `projection`-colimit diagram (Corollaries 4.3.1.15–4.3.1.16).
2. Negative control: for the inner fibration `∂Δ[1].ι : ∂Δ[1] ⟶ Δ[1]` (which is not a Cartesian
   fibration), vertex `0` is initial in the strict fiber `(∂Δ[1])_0 ≅ Δ[0]`, yet `0` is NOT
   `∂Δ[1].ι`-initial in `∂Δ[1]` because the vertex `(1, 0 → 1)` of `∂Δ[1] ×_{Δ[1]} (Δ[1])_{0/}`
   has no lift to `(∂Δ[1])_{0/}`. This shows that the Cartesian fibration hypothesis in
   Proposition 4.3.1.14 and Corollaries 4.3.1.15–4.3.1.16 cannot be weakened to an inner fibration.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace RelativeColimitBaseChangeExamples

private abbrev projection : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem projection_inner : InnerFibration projection.{u} :=
  (quasicategory_iff_of_isTerminal projection stdSimplex.isTerminalObj₀).1 inferInstance

private theorem projection_cartesian : IsCartesianFibration projection.{u} := by
  let : InnerFibration projection.{u} := projection_inner
  refine ⟨inferInstance, fun f y _ ↦
    ⟨SSet.const (SSet.yonedaEquiv y), ?_, stdSimplex.isTerminalObj₀.hom_ext _ f, ?_⟩⟩
  · rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · exact isPCartesianEdge_const projection _

private theorem isRelativeInitial_projection_zero :
    IsRelativeInitial projection.{u} (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) := by
  let : InnerFibration projection.{u} := projection_inner
  let x₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let πd := simplicialUndercategoryProjection
    (SSet.const (projection.app (op ⦋0⦌) x₀) : (Δ[0] : SSet.{u}) ⟶ Δ[0])
  have hT : IsTerminal (simplicialUndercategory
      (SSet.const (projection.app (op ⦋0⦌) x₀) : (Δ[0] : SSet.{u}) ⟶ Δ[0])) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : IsIso πd := isIso_of_isTerminal hT stdSimplex.isTerminalObj₀ πd
  have hHInit : SimplicialMap.IsHInitial (relativeInitialTargetVertex projection.{u} x₀) := by
    let e : pullback projection.{u} πd ≅ Δ[1] := asIso (pullback.fst projection.{u} πd)
    rw [← SimplicialMap.isHInitial_iff_of_iso e, asIso_hom, relativeInitialTargetVertex_fst]
    exact isHInitial_stdSimplex_zero
  exact (isRelativeInitial_iff_isHInitial_pullback_undercategory projection.{u} x₀).2 hHInit

/-- Positive witness for Lemma 4.3.1.13 (`H`-initiality form). -/
example : SimplicialMap.IsHInitial
    (relativeInitialTargetVertex projection.{u} (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))) :=
  let : InnerFibration projection.{u} := projection_inner
  (isRelativeInitial_iff_isHInitial_pullback_undercategory projection.{u} _).1
    isRelativeInitial_projection_zero

/-- Positive witness for Corollary 4.3.1.16: the empty-base cone at `0` in the strict fiber of
`projection : Δ[1] ⟶ Δ[0]` is a colimit diagram iff its image in `Δ[1]` is a `projection`-colimit
diagram. -/
example :
    let e : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let f : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶
        pullback projection.{u} (SSet.const e : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :=
      (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
        SSet.const (strictFiberVertex projection.{u} (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
          (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
    IsColimitDiagram f ∧
      IsRelativeColimit projection.{u} (f ≫ pullback.fst projection.{u} (SSet.const e)) := by
  intro e f
  have hRel : IsRelativeColimit projection.{u} (f ≫ pullback.fst projection.{u} (SSet.const e)) := by
    have hcomp : f ≫ pullback.fst projection.{u} (SSet.const e) =
        (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      dsimp only [f]
      rw [Category.assoc, SSet.const_comp, strictFiberVertex_fst]
    rw [hcomp]
    exact (isRelativeInitial_iff_isRelativeColimit_empty projection.{u} _).1
      isRelativeInitial_projection_zero
  exact ⟨(isColimitDiagram_fiber_iff_isRelativeColimit projection.{u} projection_cartesian e f).2
    hRel, hRel⟩

/-! ### Negative control: `∂Δ[1].ι : ∂Δ[1] ⟶ Δ[1]` is an inner fibration, not Cartesian -/

private theorem boundaryOne_innerFibration :
    InnerFibration (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
  rw [SSet.innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let α : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    stdSimplex.objEquiv (SSet.yonedaEquiv g)
  -- Show `α` is not surjective: otherwise there is a consecutive step `k ↦ 0`, `k+1 ↦ 1`,
  -- whose 1-simplex lies in a face of `Λ[n + 2, i]` and thus lands in `∂Δ[1]`, impossible.
  have hnot_surj : ¬ Function.Surjective α.toOrderHom := by
    intro hsurj
    obtain ⟨a, ha⟩ := hsurj 0
    obtain ⟨b, hb⟩ := hsurj 1
    have h0' : α.toOrderHom 0 = 0 := by
      have hle : α.toOrderHom 0 ≤ α.toOrderHom a := α.toOrderHom.monotone (Fin.zero_le a)
      rw [ha] at hle
      exact le_antisymm hle (Fin.zero_le _)
    have hlast' : α.toOrderHom (Fin.last (n + 2)) = 1 := by
      have hle : α.toOrderHom b ≤ α.toOrderHom (Fin.last (n + 2)) :=
        α.toOrderHom.monotone (Fin.le_last b)
      rw [hb] at hle
      exact le_antisymm (Fin.le_last _) hle
    have hex : ∃ k : Fin (n + 2),
        α.toOrderHom k.castSucc = 0 ∧ α.toOrderHom k.succ = 1 := by
      by_contra hno
      push Not at hno
      have hall : ∀ m : ℕ, (hm : m < n + 3) → α.toOrderHom ⟨m, hm⟩ = 0 := by
        intro m
        induction m with
        | zero => intro _; exact h0'
        | succ m ih =>
          intro hm
          have hm' : m < n + 2 := Nat.lt_of_succ_lt_succ hm
          have hprev := ih (Nat.lt_trans hm' (Nat.lt_succ_self _))
          have hne := hno ⟨m, hm'⟩ hprev
          match hval : α.toOrderHom ⟨m + 1, hm⟩ with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact absurd hval hne
      have hcontra := hall (n + 2) (Nat.lt_succ_self _)
      change α.toOrderHom (Fin.last (n + 2)) = 0 at hcontra
      rw [hlast'] at hcontra
      exact absurd hcontra (by decide)
    obtain ⟨k, hk0, hk1⟩ := hex
    have hr_ex : ∃ r : Fin (n + 3), r ≠ i ∧ r ≠ k.castSucc ∧ r ≠ k.succ := by
      by_cases h0k : (0 : Fin (n + 3)) ≠ k.castSucc
      · refine ⟨0, ne_of_lt h0, h0k, (Fin.succ_ne_zero k).symm⟩
      · push Not at h0k
        refine ⟨Fin.last (n + 2), ne_of_gt hn, ?_, ?_⟩
        · intro heq
          have : (n + 2 : ℕ) = 0 := by
            have h1 := congrArg Fin.val (h0k.trans heq.symm)
            simpa using h1.symm
          omega
        · intro heq
          have hkval : k.val = 0 := by
            have := congrArg Fin.val h0k
            simpa using this.symm
          have hlastval : k.val + 1 = n + 2 := by
            have := congrArg Fin.val heq.symm
            simpa using this
          omega
    obtain ⟨r, hri, hr0, hr1⟩ := hr_ex
    let e : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
      SimplexCategory.mkOfLe k.castSucc k.succ (Nat.le_succ k.val)
    have he_mem : SSet.yonedaEquiv (stdSimplex.map e) ∈
        (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨r, hri, ?_⟩
      rintro ⟨j, hj⟩
      fin_cases j
      · exact hr0 hj.symm
      · exact hr1 hj.symm
    let eHorn : (Δ[1] : SSet.{u}) ⟶ Λ[n + 2, i] :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (stdSimplex.map e), he_mem⟩
    have heHorn_ι : eHorn ≫ Λ[n + 2, i].ι = stdSimplex.map e := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change (Λ[n + 2, i].ι.app (op ⦋1⦌)) (SSet.yonedaEquiv eHorn) = _
      dsimp only [eHorn]
      rw [Equiv.apply_symm_apply]
      rfl
    have hmem_bd : SSet.yonedaEquiv (stdSimplex.map e ≫ g) ∈
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
      have h1 : stdSimplex.map e ≫ g = (eHorn ≫ f) ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
        rw [Category.assoc, sq.w, ← Category.assoc, heHorn_ι]
      rw [h1, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (eHorn ≫ f)).property
    obtain ⟨y, hy⟩ := (mem_boundary_iff_notMem_range _).1 hmem_bd
    apply hy
    have hcomp : stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map e ≫ g)) = 𝟙 ⦋1⦌ := by
      ext j
      have hmap : stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map e ≫ g)) = e ≫ α := by
        rw [SSet.yonedaEquiv_comp]
        change stdSimplex.objEquiv (g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm e)) = e ≫ α
        have hnat := ConcreteCategory.congr_hom (g.naturality e.op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
        change g.app (op ⦋1⦌) ((Δ[n + 2]).map e.op (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) =
          (Δ[1]).map e.op (g.app (op ⦋n + 2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) at hnat
        change stdSimplex.objEquiv ((g.app (op ⦋1⦌)) ((Δ[n + 2]).map e.op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)))) = e ≫ α
        rw [hnat]
        rfl
      rw [hmap]
      fin_cases j
      · exact congrArg Fin.val hk0
      · exact congrArg Fin.val hk1
    refine ⟨y, ?_⟩
    exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ φ.toOrderHom y) hcomp
  have hg_mem : SSet.yonedaEquiv g ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋n + 2⦌) := by
    rw [mem_boundary_iff_notMem_range]
    by_contra hmem
    push Not at hmem
    exact hnot_surj hmem
  let l : (Δ[n + 2] : SSet.{u}) ⟶ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) :=
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv g, hg_mem⟩
  have hl_right : l ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.app (op ⦋n + 2⦌)) (SSet.yonedaEquiv l) =
      SSet.yonedaEquiv g
    dsimp only [l]
    rw [Equiv.apply_symm_apply]
    rfl
  have hl_left : Λ[n + 2, i].ι ≫ l = f := by
    apply (cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).1
    rw [Category.assoc, hl_right, sq.w]
  exact CommSq.HasLift.mk' ⟨l, hl_left, hl_right⟩

private def bdVertex (k : Fin 2) : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm k, by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨1 - k, ?_⟩
    rintro ⟨j, hj⟩
    fin_cases j
    fin_cases k
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)⟩

/-- Negative control for Proposition 4.3.1.14 and Corollaries 4.3.1.15–4.3.1.16:
`∂Δ[1].ι : ∂Δ[1] ⟶ Δ[1]` is an inner fibration between ∞-categories, vertex `0` is initial in its
strict fiber over `0`, yet `0` is NOT `∂Δ[1].ι`-initial in `∂Δ[1]`. -/
example :
    let p : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet ⟶ Δ[1] :=
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
    let v₀ : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet _⦋0⦌ := bdVertex 0
    InnerFibration p ∧
      IsRelativeInitial
        (baseChangeMap (Category.comp_id p)
          (SSet.const (p.app (op ⦋0⦌) v₀) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
        (strictFiberVertex p v₀ rfl) ∧
      ¬ IsRelativeInitial p v₀ := by
  intro p v₀
  have hInner : InnerFibration p := boundaryOne_innerFibration
  have hFibInit : IsRelativeInitial
      (baseChangeMap (Category.comp_id p)
        (SSet.const (p.app (op ⦋0⦌) v₀) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      (strictFiberVertex p v₀ rfl) := by
    let e0 : (Δ[1] : SSet.{u}) _⦋0⦌ := p.app (op ⦋0⦌) v₀
    let pb0 := pullback p (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let sec : (Δ[0] : SSet.{u}) ⟶ pb0 :=
      pullback.lift (SSet.const v₀) (𝟙 Δ[0]) (by rw [Category.id_comp, SSet.const_comp])
    have : Mono (pullback.snd p (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
      pullback.snd_of_mono
    have : IsSplitEpi (pullback.snd p (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
      IsSplitEpi.mk' ⟨sec, pullback.lift_snd _ _ _⟩
    have : IsIso (pullback.snd p (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
      isIso_of_mono_of_isSplitEpi _
    have hT1 : IsTerminal pb0 :=
      IsTerminal.ofIso stdSimplex.isTerminalObj₀ (asIso (pullback.snd p (SSet.const e0))).symm
    have hT2 : IsTerminal (pullback (𝟙 (Δ[1] : SSet.{u})) (SSet.const e0)) :=
      IsTerminal.ofIso stdSimplex.isTerminalObj₀ (asIso (pullback.snd (𝟙 Δ[1]) (SSet.const e0))).symm
    have hT_dom : IsTerminal (simplicialUndercategory
        (SSet.const (strictFiberVertex p v₀ rfl) : (Δ[0] : SSet.{u}) ⟶ pb0)) := by
      refine IsTerminal.ofUniqueHom
        (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hT1.from _, hT1.hom_ext _ _⟩)
        fun Y z ↦ ?_
      apply (simplicialUndercategoryHomEquiv _ Y).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact hT1.hom_ext _ _
    let pe := baseChangeMap (Category.comp_id p) (SSet.const e0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let c0 := strictFiberVertex p v₀ rfl
    have hT_U : IsTerminal (simplicialUndercategory
        (SSet.const (pe.app (op ⦋0⦌) c0) : (Δ[0] : SSet.{u}) ⟶ _)) := by
      refine IsTerminal.ofUniqueHom
        (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hT2.from _, hT2.hom_ext _ _⟩)
        fun Y z ↦ ?_
      apply (simplicialUndercategoryHomEquiv _ Y).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact hT2.hom_ext _ _
    have hT_cod : IsTerminal (pullback pe (simplicialUndercategoryProjection
        (SSet.const (pe.app (op ⦋0⦌) c0) : (Δ[0] : SSet.{u}) ⟶ _))) := by
      let : IsIso (simplicialUndercategoryProjection
          (SSet.const (pe.app (op ⦋0⦌) c0) : (Δ[0] : SSet.{u}) ⟶ _)) :=
        isIso_of_isTerminal hT_U hT2 _
      exact IsTerminal.ofIso hT1 (asIso (pullback.fst pe _)).symm
    let : IsIso (relativeInitialComparison pe c0) := isIso_of_isTerminal hT_dom hT_cod _
    rw [IsRelativeInitial, trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isIso _ _
  refine ⟨hInner, hFibInit, fun hRel ↦ ?_⟩
  rw [IsRelativeInitial, trivialKanFibrations_eq_rlp_monomorphisms] at hRel
  have hLift : HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (relativeInitialComparison p v₀) :=
    hRel (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι inferInstance
  let e01 : (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ⟶ Δ[1] :=
    (simplicialJoinStdIso 0 0).hom
  have he01_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e01 =
      SSet.const (p.app (op ⦋0⦌) v₀) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j
    dsimp only [e01]
    rw [simplicialJoinStdIso_inl]
    rfl
  have he01_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e01 =
      SSet.const (p.app (op ⦋0⦌) (bdVertex 1)) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j
    dsimp only [e01]
    rw [simplicialJoinStdIso_inr]
    rfl
  let u01 : (Δ[0] : SSet.{u}) ⟶
      simplicialUndercategory (SSet.const (p.app (op ⦋0⦌) v₀) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    (simplicialUndercategoryHomEquiv _ Δ[0]).symm ⟨e01, he01_inl⟩
  have hu01_proj : u01 ≫ simplicialUndercategoryProjection _ =
      SSet.const (bdVertex 1) ≫ p := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [u01]
    rw [Equiv.apply_symm_apply, he01_inr, SSet.const_comp]
  let target : (Δ[0] : SSet.{u}) ⟶
      pullback p (simplicialUndercategoryProjection
        (SSet.const (p.app (op ⦋0⦌) v₀) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    pullback.lift (SSet.const (bdVertex 1)) u01 hu01_proj.symm
  have hInitBd : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  have sq : CommSq (hInitBd.to _) (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (relativeInitialComparison p v₀) target :=
    ⟨hInitBd.hom_ext _ _⟩
  obtain ⟨l⟩ := (hLift.sq_hasLift sq).exists_lift
  let m : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet :=
    (simplicialUndercategoryHomEquiv (SSet.const v₀) Δ[0] l.l).val
  have hm_p : m ≫ p = e01 := by
    have h1 := congrArg (· ≫ pullback.snd _ _) l.fac_right
    rw [Category.assoc, relativeInitialComparison_snd, pullback.lift_snd] at h1
    have h2 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ Δ[0] z).val) h1
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp] at h2
    simpa only [u01, Equiv.apply_symm_apply] using h2
  have hmem : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    have hfac : ((simplicialJoinStdIso 0 0).inv ≫ m) ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
      rw [Category.assoc, hm_p]
      exact (simplicialJoinStdIso 0 0).inv_hom_id
    rw [← hfac, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ m)).property
  exact stdSimplex.notMem_boundary 1 hmem

end RelativeColimitBaseChangeExamples
