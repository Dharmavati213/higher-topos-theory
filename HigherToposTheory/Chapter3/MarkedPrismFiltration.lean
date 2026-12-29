module

public import HigherToposTheory.Chapter2.LeftAnodynePrism
public import HigherToposTheory.Chapter3.MarkedPrisms

/-!
# The marked prisms are marked anodyne

The last part of the proof of HTT Proposition 3.1.1.5 (April 9, 2017, printed p. 149,
[PDF p. 167](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=167)) shows that each map
`((∂Δᵐ)♭ × (Δ¹)♯) ⊔ ((Δᵐ)♭ × {1}♯) ⊆ (Δᵐ)♭ × (Δ¹)♯` of type (2′) lies in the weak saturation
`innerAndLastHornSaturation` of the inner horns (1) and the last horns (2) of Definition 3.1.1.1
(`markedPrismInclusions_le_innerAndLastHornSaturation`).

## The filtration

The source reverses the filtration used for Proposition 2.1.2.6. We
reuse the `(m + 1)`-simplices `prismSimplex k` of `Δᵐ × Δ¹` from
`HigherToposTheory.Chapter2.LeftAnodynePrism`: the simplex at `k` runs along `Δᵐ × {0}` up to
`(k, 0)`, steps to `(k, 1)` and continues along `Δᵐ × {1}`. Stage `k` (`terminalPrismStage`) is
`(∂Δᵐ × Δ¹) ∪ (Δᵐ × {1})` together with the simplices at `j < k`, so stage `0` is the prism and
stage `m + 1` is all of `Δᵐ × Δ¹`. The simplex at `k` meets stage `k` in the horn omitting its
vertex `(k, 1)`, which is the vertex `k + 1` (`terminalPrismStage_preimage`). Stage `k + 1` is
therefore obtained from stage `k` by attaching `Λᵐ⁺¹ₖ₊₁` (`terminalPrismStage_isPushout`).

## Markings

Mark the edges of each stage that are marked in `(Δᵐ)♭ × (Δ¹)♯`: those whose image in `Δᵐ` is
degenerate. For `k < m` the horn is inner, and the step is a pushout of `(Λᵐ⁺¹ₖ₊₁)♭ ⊆ (Δᵐ⁺¹)♭`.
For `k = m` the horn is `Λᵐ⁺¹ₘ₊₁`, the final edge of the simplex at `m` is the marked edge from
`(m, 0)` to `(m, 1)`, and the step is a pushout of the generator (2). The pushouts carry the
induced markings: for `m ≥ 1` every marked edge of `Δᵐ × Δ¹` lies in `∂Δᵐ × Δ¹`, hence in every
stage, and for `m = 0` the only nondegenerate marked edge is the final edge of the simplex attached
in the single step.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
  SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Attaching a simplex -/

/-- Attaching a simplex `f : Δⁿ ⟶ Z` to a simplicial subset `S` of `Z` is a pushout along the
preimage of `S`, when `f` is a monomorphism. -/
theorem isPushout_attachSimplex {Z : SSet.{u}} {n : ℕ} (f : Δ[n] ⟶ Z) [Mono f]
    {S S' : Z.Subcomplex} {H : (Δ[n] : SSet.{u}).Subcomplex} (hS : S ⊔ Subcomplex.range f = S')
    (hH : S.preimage f = H) (h₁ : Subcomplex.range (H.ι ≫ f) ≤ S)
    (h₂ : Subcomplex.range f ≤ S') (h₃ : S ≤ S') :
    IsPushout H.ι (S.lift (H.ι ≫ f) h₁) (S'.lift f h₂) (Subcomplex.homOfLE h₃) := by
  have inf_eq : Subcomplex.range f ⊓ S = Subcomplex.range (H.ι ≫ f) := by
    rw [Subcomplex.range_comp, show Subcomplex.range H.ι = H from Subfunctor.range_ι _, ← hH]
    ext d y
    change (∃ x, f.app d x = y) ∧ y ∈ S.obj d ↔
      ∃ x, x ∈ (S.preimage f).obj d ∧ f.app d x = y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
  let sq : Subcomplex.BicartSq (Subcomplex.range (H.ι ≫ f)) (Subcomplex.range f) S S' :=
    ⟨by rw [sup_comm]; exact hS, inf_eq⟩
  refine sq.isPushout.of_iso' (asIso (Subcomplex.toRange (H.ι ≫ f)))
    (asIso (Subcomplex.toRange f)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals
    first
    | apply (cancel_mono (Subcomplex.range f).ι).1
    | apply (cancel_mono S.ι).1
    | apply (cancel_mono S'.ι).1
    rfl

/-! ### The terminal-endpoint filtration -/

/-- The domain `(∂Δᵐ × Δ¹) ∪ (Δᵐ × {1})` of the terminal-endpoint prism inclusion. -/
abbrev terminalPrism (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (boundary m).unionProd terminalEndpoint

/-- Stage `k` of the filtration in the proof of HTT Proposition 3.1.1.5: the terminal-endpoint
prism together with the simplices whose vertical step occurs at a position `j < k`. -/
def terminalPrismStage (m k : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  terminalPrism m ⊔ ⨆ (j : {j : Fin (m + 1) // j.val < k}), Subcomplex.range (prismSimplex j.val)

theorem terminalPrism_le_stage (m k : ℕ) : terminalPrism.{u} m ≤ terminalPrismStage m k :=
  le_sup_left

theorem range_le_terminalPrismStage {m k : ℕ} (j : Fin (m + 1)) (h : j.val < k) :
    Subcomplex.range (prismSimplex.{u} j) ≤ terminalPrismStage m k :=
  le_sup_of_le_right (le_iSup (fun l : {l : Fin (m + 1) // l.val < k} ↦
    Subcomplex.range (prismSimplex l.val)) ⟨j, h⟩)

/-- Stage `k + 1` is stage `k` with the simplex at `k` attached. -/
theorem terminalPrismStage_succ {m : ℕ} (k : Fin (m + 1)) :
    terminalPrismStage.{u} m k.val ⊔ Subcomplex.range (prismSimplex k) =
      terminalPrismStage m (k.val + 1) := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left (iSup_le fun j ↦ ?_))
      (range_le_terminalPrismStage k (Nat.lt_succ_self _))
    exact range_le_terminalPrismStage j.val (by have := j.property; omega)
  · refine sup_le (le_sup_of_le_left le_sup_left) (iSup_le fun j ↦ ?_)
    by_cases h : j.val = k
    · simpa only [h] using (le_sup_right : Subcomplex.range (prismSimplex.{u} k) ≤ _)
    · have hj := j.property
      have hne : j.val.val ≠ k.val := fun e ↦ h (Fin.ext e)
      exact le_sup_of_le_left (range_le_terminalPrismStage j.val (by omega))

theorem terminalPrismStage_le_succ {m : ℕ} (k : Fin (m + 1)) :
    terminalPrismStage.{u} m k.val ≤ terminalPrismStage m (k.val + 1) :=
  le_sup_left.trans_eq (terminalPrismStage_succ k)

/-- The filtration starts at the terminal-endpoint prism. -/
theorem terminalPrismStage_zero (m : ℕ) : terminalPrismStage.{u} m 0 = terminalPrism m := by
  have : IsEmpty {j : Fin (m + 1) // j.val < 0} := ⟨fun j ↦ Nat.not_lt_zero _ j.property⟩
  simp [terminalPrismStage]

/-- The filtration ends at the whole prism `Δᵐ × Δ¹`. -/
theorem terminalPrismStage_last (m : ℕ) : terminalPrismStage.{u} m (m + 1) = ⊤ := by
  apply top_unique
  rw [← prismStage_end m]
  refine sup_le ?_ (iSup_le fun j ↦ range_le_terminalPrismStage j.val j.val.isLt)
  rintro ⟨⟨d⟩⟩ x hx
  rcases (Subcomplex.mem_unionProd_iff (boundary m) initialEndpoint x).1 hx with h | h
  · apply range_le_terminalPrismStage (Fin.last m) (Nat.lt_succ_self m)
    refine (mem_range_prismSimplex _ x).2 fun j ↦ ?_
    rw [← Prod.eta (prodStdSimplex.objEquiv x j), mem_range_prismWalk]
    have h₀ : x.2 j = 0 := by
      simp only [initialEndpoint, stdSimplex.mem_face_iff, Finset.mem_singleton] at h
      exact h j
    exact ⟨fun _ ↦ Fin.le_last _, fun h₁ ↦ absurd (h₀.symm.trans h₁) (by decide)⟩
  · exact terminalPrism_le_stage m (m + 1) _
      ((Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inr h))

/-- The simplex at `k` meets stage `k` in the horn omitting its vertex `(k, 1)`. -/
theorem terminalPrismStage_preimage {m : ℕ} (k : Fin (m + 1)) :
    (terminalPrismStage m k.val).preimage (prismSimplex.{u} k) = horn (m + 1) k.succ := by
  ext ⟨⟨d⟩⟩ x
  let y : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋d⦌ := (prismSimplex k).app (op ⦋d⦌) x
  have appAt (j : Fin (d + 1)) : prodStdSimplex.objEquiv y j = prismWalk k (x j) :=
    prismSimplex_app k x j
  change y ∈ (terminalPrismStage m k.val).obj _ ↔ x ∈ (horn _ _).obj _
  rw [mem_horn_iff_notMem_range]
  constructor
  · intro hy
    change y ∈ (terminalPrism m).obj _ ∨
      y ∈ (⨆ (j : {j : Fin (m + 1) // j.val < k.val}),
        Subcomplex.range (prismSimplex j.val) : (Δ[m] ⊗ Δ[1]).Subcomplex).obj _ at hy
    rcases hy with hy | hy
    · rcases (Subcomplex.mem_unionProd_iff _ _ y).1 hy with hy | hy
      · refine ⟨0, fun e ↦ Fin.succ_ne_zero k e.symm, ?_⟩
        rintro ⟨j, hj⟩
        have h₁ : y.2 j = 1 := (mem_terminalEndpoint y.2).1 hy j
        rw [← prodStdSimplex.objEquiv_apply_snd y j, appAt, hj,
          prismWalk_snd_of_le k 0 (Nat.zero_le _)] at h₁
        exact absurd h₁ (by decide)
      · obtain ⟨b, hb⟩ := (mem_boundary_iff_notMem_range y.1).1 hy
        by_cases h : b.val ≤ k.val
        · refine ⟨b.castSucc, fun e ↦ ?_, ?_⟩
          · have := congrArg Fin.val e
            simp only [Fin.val_castSucc, Fin.val_succ] at this
            omega
          · rintro ⟨j, hj⟩
            apply hb
            refine ⟨j, Fin.ext ?_⟩
            rw [← prodStdSimplex.objEquiv_apply_fst y j, appAt, hj]
            exact prismWalk_fst_of_le k _ h
        · refine ⟨b.succ, fun e ↦ ?_, ?_⟩
          · have := congrArg Fin.val e
            simp only [Fin.val_succ] at this
            omega
          · rintro ⟨j, hj⟩
            apply hb
            refine ⟨j, Fin.ext ?_⟩
            rw [← prodStdSimplex.objEquiv_apply_fst y j, appAt, hj,
              prismWalk_fst_of_lt k _ (show k.val < b.val + 1 by omega)]
            simp
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hy
      obtain ⟨a, ha⟩ := hy
      refine ⟨k.castSucc, (Fin.castSucc_lt_succ (i := k)).ne, ?_⟩
      · rintro ⟨j, hj⟩
        have hmem := (mem_range_prismSimplex a.val y).1 ha j
        rw [appAt, hj, ← Prod.eta (prismWalk k k.castSucc), mem_range_prismWalk,
          prismWalk_snd_of_le k _ le_rfl] at hmem
        have hle := Fin.le_def.mp (hmem.1 rfl)
        rw [prismWalk_fst_of_le k _ le_rfl] at hle
        have := a.property
        simp only [Fin.val_castSucc] at hle
        omega
  · rintro ⟨a, ha, hmiss⟩
    by_cases ha' : a = k.castSucc
    · subst a
      by_cases hk : k.val = 0
      · apply terminalPrism_le_stage m k.val _
        apply (Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl ?_)
        rw [mem_terminalEndpoint]
        intro j
        rw [← prodStdSimplex.objEquiv_apply_snd y j, appAt]
        apply prismWalk_snd_of_lt
        have hne : (x j).val ≠ k.val := fun e ↦ hmiss ⟨j, Fin.ext e⟩
        omega
      · let l : Fin (m + 1) := ⟨k.val - 1, by omega⟩
        apply range_le_terminalPrismStage l (show k.val - 1 < k.val by omega) _
        apply (mem_range_prismSimplex l y).2
        intro j
        rw [appAt, ← Prod.eta (prismWalk k (x j)), mem_range_prismWalk]
        have hne : (x j).val ≠ k.val := fun e ↦ hmiss ⟨j, Fin.ext e⟩
        rcases Nat.lt_or_gt_of_ne hne with hj | hj
        · rw [prismWalk_snd_of_le k _ hj.le]
          refine ⟨fun _ ↦ Fin.le_def.mpr ?_, fun e ↦ absurd e (by decide)⟩
          rw [prismWalk_fst_of_le k _ hj.le]
          change (x j).val ≤ k.val - 1
          omega
        · rw [prismWalk_snd_of_lt k _ hj]
          refine ⟨fun e ↦ absurd e (by decide), fun _ ↦ Fin.le_def.mpr ?_⟩
          rw [prismWalk_fst_of_lt k _ hj]
          change k.val - 1 ≤ (x j).val - 1
          omega
    · apply terminalPrism_le_stage m k.val _
      apply (Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inr ?_)
      apply (mem_boundary_iff_notMem_range y.1).2
      refine ⟨(prismWalk k a).1, ?_⟩
      rintro ⟨j, hj⟩
      rw [← prodStdSimplex.objEquiv_apply_fst y j, appAt] at hj
      exact hmiss ⟨j, prismWalk_unique_fst k ha' ha hj⟩

theorem range_prismSimplex_le_terminalPrismStage_succ {m : ℕ} (k : Fin (m + 1)) :
    Subcomplex.range (prismSimplex.{u} k) ≤ terminalPrismStage m (k.val + 1) :=
  le_sup_right.trans_eq (terminalPrismStage_succ k)

theorem range_horn_le_terminalPrismStage {m : ℕ} (k : Fin (m + 1)) :
    Subcomplex.range ((horn (m + 1) k.succ).ι ≫ prismSimplex.{u} k) ≤
      terminalPrismStage m k.val := by
  rw [Subcomplex.range_comp, show Subcomplex.range (horn (m + 1) k.succ).ι =
    horn (m + 1) k.succ from Subfunctor.range_ι _, Subcomplex.image_le_iff,
    terminalPrismStage_preimage]

/-- Stage `k + 1` is obtained from stage `k` by attaching the horn `Λᵐ⁺¹ₖ₊₁` of the simplex at
`k`. -/
theorem terminalPrismStage_isPushout {m : ℕ} (k : Fin (m + 1)) :
    IsPushout (horn (m + 1) k.succ).ι
      ((terminalPrismStage m k.val).lift _ (range_horn_le_terminalPrismStage.{u} k))
      ((terminalPrismStage m (k.val + 1)).lift _
        (range_prismSimplex_le_terminalPrismStage_succ k))
      (Subcomplex.homOfLE (terminalPrismStage_le_succ k)) :=
  isPushout_attachSimplex _ (terminalPrismStage_succ k) (terminalPrismStage_preimage k) _ _ _

namespace MarkedSSet

/-! ### The marked filtration -/

/-- Stage `k` of the filtration, with the edges marked in `(Δᵐ)♭ × (Δ¹)♯` marked. -/
abbrev terminalMarkedStage (m k : ℕ) : MarkedSSet.{u} :=
  (flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comap (terminalPrismStage m k).ι

/-- For `m ≥ 1`, an edge of `Δᵐ × Δ¹` whose image in `Δᵐ` is degenerate lies in `∂Δᵐ × Δ¹`. -/
theorem mem_terminalPrism_of_const {m : ℕ} (hm : 1 ≤ m) (e : (Δ[1] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1])
    {x : (Δ[m] : SSet.{u}) _⦋0⦌} (hx : SSet.const x = e ≫ fst _ _) :
    SSet.yonedaEquiv e ∈ (terminalPrism m).obj (op ⦋1⦌) := by
  refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((mem_boundary_iff_notMem_range _).2 ?_))
  have hv (j : Fin 2) : (SSet.yonedaEquiv e).1 j = x 0 := by
    change SSet.yonedaEquiv (e ≫ fst _ _) j = _
    rw [← hx]
    rfl
  by_cases h : (x 0).val = 0
  · refine ⟨Fin.last m, ?_⟩
    rintro ⟨j, hj⟩
    have := congrArg Fin.val ((hv j).symm.trans hj)
    simp only [Fin.val_last] at this
    omega
  · refine ⟨0, ?_⟩
    rintro ⟨j, hj⟩
    exact h (congrArg Fin.val ((hv j).symm.trans hj))

/-- The simplex at `m` carries the final edge to the edge from `(m, 0)` to `(m, 1)`, whose image
in `Δᵐ` is degenerate. -/
theorem finalEdge_comp_prismSimplex_last_fst (m : ℕ) :
    finalEdge m ≫ prismSimplex (Fin.last m) ≫ fst _ _ =
      SSet.const (stdSimplex.obj₀Equiv.{u}.symm (Fin.last m)) := by
  apply stdSimplex_edge_ext
  · change (prismWalk (Fin.last m) (Fin.last m).castSucc).1 = Fin.last m
    exact Fin.ext (prismWalk_fst_of_le _ _ (by simp))
  · change (prismWalk (Fin.last m) (Fin.last (m + 1))).1 = Fin.last m
    exact Fin.ext ((prismWalk_fst_of_lt _ _ (by simp)).trans (by simp))

/-- The simplex at `m` carries the marked edges of `(Δᵐ⁺¹, E)` to edges whose image in `Δᵐ` is
degenerate. -/
theorem comp_prismSimplex_last_fst_mem {m : ℕ} {a : (Δ[1] : SSet.{u}) ⟶ Δ[m + 1]}
    (ha : a ∈ (stdSimplexFinalEdgeMarked m).marked) :
    a ≫ prismSimplex (Fin.last m) ≫ fst _ _ ∈ (flat.obj Δ[m]).marked := by
  rcases ha with rfl | ⟨x, rfl⟩
  · exact ⟨_, (finalEdge_comp_prismSimplex_last_fst m).symm⟩
  · rw [SSet.const_comp]
    exact (flat.obj Δ[m]).const_mem _

/-- For `m = 0` the simplex at `0` is the identification `Δ¹ ≅ Δ⁰ × Δ¹`. -/
theorem prismSimplex_zero_snd : prismSimplex.{u} (Fin.last 0) ≫ snd _ _ = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change (prismWalk (Fin.last 0) (x j)).2 = x j
  by_cases h : (x j).val ≤ 0
  · rw [prismWalk_snd_of_le _ _ h]
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  · rw [prismWalk_snd_of_lt _ _ (by simp only [Fin.val_last]; omega)]
    exact Fin.ext (by have := (x j).isLt; simp only [Fin.val_one]; omega)

/-- The step from stage `k` to stage `k + 1` for `k < m` is a pushout of the flat inner horn
inclusion `(Λᵐ⁺¹ₖ₊₁)♭ ⊆ (Δᵐ⁺¹)♭`. -/
theorem terminalMarkedStage_isPushout_inner {m : ℕ} (k : Fin (m + 1)) (hk : k.val < m) :
    IsPushout (flat.map (horn (m + 1) k.succ).ι)
      ((flatHomEquiv _ (terminalMarkedStage m k.val)).symm
        ((terminalPrismStage m k.val).lift _ (range_horn_le_terminalPrismStage.{u} k)))
      ((flatHomEquiv _ (terminalMarkedStage m (k.val + 1))).symm
        ((terminalPrismStage m (k.val + 1)).lift _
          (range_prismSimplex_le_terminalPrismStage_succ k)))
      (comapHomOfLE _ (terminalPrismStage_le_succ k)) := by
  refine isPushout_of_isPushout_hom (terminalPrismStage_isPushout k) ?_
  rintro e ⟨⟨x, hx⟩, -⟩
  have he := mem_terminalPrism_of_const (by omega) _ hx
  refine Or.inr (Or.inl ⟨Subcomplex.lift (e ≫ (terminalPrismStage m (k.val + 1)).ι)
    ?_, ⟨⟨x, hx⟩, trivial⟩, rfl⟩)
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  exact terminalPrism_le_stage m k.val _ he

/-- The map from the horn `(Λᵐ⁺¹ₘ₊₁, E ∩ (Λᵐ⁺¹ₘ₊₁)₁)` to stage `m`. -/
@[simps]
noncomputable def terminalMarkedStageLastAttach (m : ℕ) :
    (stdSimplexFinalEdgeMarked m).comap Λ[m + 1, Fin.last (m + 1)].ι ⟶
      terminalMarkedStage.{u} m (Fin.last m).val where
  hom := (terminalPrismStage m (Fin.last m).val).lift _
    (range_horn_le_terminalPrismStage (Fin.last m))
  map_mem {e} he := ⟨by
    change e ≫ Λ[m + 1, Fin.last (m + 1)].ι ≫ prismSimplex (Fin.last m) ≫ fst _ _ ∈ _
    rw [← Category.assoc]
    exact comp_prismSimplex_last_fst_mem he, trivial⟩

/-- The map from `(Δᵐ⁺¹, E)` to stage `m + 1` given by the simplex at `m`. -/
@[simps]
noncomputable def terminalMarkedStageLastSimplex (m : ℕ) :
    stdSimplexFinalEdgeMarked m ⟶ terminalMarkedStage.{u} m ((Fin.last m).val + 1) where
  hom := (terminalPrismStage m ((Fin.last m).val + 1)).lift _
    (range_prismSimplex_le_terminalPrismStage_succ (Fin.last m))
  map_mem {e} he := ⟨by
    change e ≫ prismSimplex (Fin.last m) ≫ fst _ _ ∈ _
    exact comp_prismSimplex_last_fst_mem he, trivial⟩

/-- The step from stage `m` to stage `m + 1` is a pushout of the generator
`(Λᵐ⁺¹ₘ₊₁, E ∩ (Λᵐ⁺¹ₘ₊₁)₁) ⊆ (Δᵐ⁺¹, E)` of Definition 3.1.1.1 (2). -/
theorem terminalMarkedStage_isPushout_last (m : ℕ) :
    IsPushout (lastHornInclusion m) (terminalMarkedStageLastAttach.{u} m)
      (terminalMarkedStageLastSimplex m) (comapHomOfLE _ (terminalPrismStage_le_succ _)) := by
  refine isPushout_of_isPushout_hom (terminalPrismStage_isPushout (Fin.last m)) ?_
  rintro e ⟨⟨x, hx⟩, -⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let a : (Δ[1] : SSet.{u}) ⟶ Δ[0 + 1] :=
      e ≫ (terminalPrismStage 0 ((Fin.last 0).val + 1)).ι ≫ snd _ _
    refine Or.inl ⟨a, mem_stdSimplexFinalEdgeMarked_zero a, ?_⟩
    apply (cancel_mono (terminalPrismStage 0 ((Fin.last 0).val + 1)).ι).1
    change a ≫ prismSimplex (Fin.last 0) = _
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, prismSimplex_zero_snd, Category.comp_id]
      exact (Category.assoc _ _ _).symm
  · have he := mem_terminalPrism_of_const hm _ hx
    refine Or.inr (Or.inl ⟨Subcomplex.lift (e ≫ (terminalPrismStage m (m + 1)).ι)
      ?_, ⟨⟨x, hx⟩, trivial⟩, rfl⟩)
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact terminalPrism_le_stage m m _ he

/-- The weak saturation of the generators (1) and (2) of Definition 3.1.1.1. -/
abbrev innerAndLastHornSaturation : MorphismProperty MarkedSSet.{u} :=
  weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators)

/-- Each step of the marked filtration lies in the weak saturation of (1) and
(2). -/
theorem innerAndLastHornSaturation_terminalMarkedStage_step {m : ℕ} (k : Fin (m + 1)) :
    innerAndLastHornSaturation.{u}
      ((flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comapHomOfLE (terminalPrismStage_le_succ k)) := by
  by_cases hk : k.val < m
  · exact (innerAndLastHornSaturation.{u}).of_isPushout
      (terminalMarkedStage_isPushout_inner k hk).flip
      (le_weakSaturation _ _ (Or.inl ⟨m + 1, k.succ, Fin.succ_pos _,
        by rw [Fin.lt_def]; simp only [Fin.val_succ, Fin.val_last]; omega⟩))
  · obtain rfl : k = Fin.last m := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    exact (innerAndLastHornSaturation.{u}).of_isPushout
      (terminalMarkedStage_isPushout_last m).flip (le_weakSaturation _ _ (Or.inr ⟨m⟩))

theorem innerAndLastHornSaturation_terminalMarkedStage (m : ℕ) :
    ∀ j ≤ m + 1, innerAndLastHornSaturation.{u}
      ((flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comapHomOfLE (terminalPrism_le_stage m j))
  | 0, _ => by
    have key (S : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex) (h : terminalPrism m ≤ S)
        (hS : S = terminalPrism m) :
        innerAndLastHornSaturation.{u} ((flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comapHomOfLE h) := by
      subst hS
      exact (innerAndLastHornSaturation.{u}).id_mem _
    exact key _ _ (terminalPrismStage_zero m)
  | j + 1, hj => by
    have h := (innerAndLastHornSaturation.{u}).comp_mem _ _
      (innerAndLastHornSaturation_terminalMarkedStage m j (by omega))
      (innerAndLastHornSaturation_terminalMarkedStage_step (m := m) ⟨j, by omega⟩)
    exact h

/-- Each map `((∂Δᵐ)♭ × (Δ¹)♯) ⊔ ((Δᵐ)♭ × {1}♯) ⊆ (Δᵐ)♭ × (Δ¹)♯` of type (2′) lies in the weak
saturation of (1) and (2) of Definition 3.1.1.1 (HTT Proposition 3.1.1.5). -/
theorem innerAndLastHornSaturation_markedPrismInclusion_boundary (m : ℕ) :
    innerAndLastHornSaturation.{u} (markedPrismInclusion (flat.obj Δ[m]) (boundary m)) := by
  have key (S : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex) (h : terminalPrism m ≤ S) (hS : S = ⊤)
      (hW : innerAndLastHornSaturation.{u} ((flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comapHomOfLE h)) :
      innerAndLastHornSaturation.{u} (markedPrismInclusion (flat.obj Δ[m]) (boundary m)) := by
    subst hS
    have : IsIso ((flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comapHom
        (⊤ : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex).ι) := isIso_comapHom_top _
    have h' := (innerAndLastHornSaturation.{u}).comp_mem _ _ hW
      ((innerAndLastHornSaturation.{u}).of_isIso
        ((flat.obj Δ[m] ⊗ sharp.obj Δ[1]).comapHom (⊤ : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex).ι))
    exact h'
  exact key _ _ (terminalPrismStage_last m)
    (innerAndLastHornSaturation_terminalMarkedStage m (m + 1) le_rfl)

/-- The maps (2′) lie in the weak saturation of (1) and (2) of
Definition 3.1.1.1 (HTT Proposition 3.1.1.5). -/
theorem markedPrismInclusions_le_innerAndLastHornSaturation :
    markedPrismInclusions.{u} ≤ innerAndLastHornSaturation := by
  rintro _ _ _ ⟨m⟩
  exact innerAndLastHornSaturation_markedPrismInclusion_boundary m

end MarkedSSet

end HigherToposTheory
