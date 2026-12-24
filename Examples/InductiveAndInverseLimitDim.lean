module

import HigherToposTheory.Chapter7.InductiveAndInverseLimitDim
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples and Negative Controls for HTT Remarks 7.2.3.3 & 7.2.3.4

1. **Positive witness (`7.2.3.4` on `ℝ`)**: `HasSmallInductiveDimLE ℝ 1` and
   `¬ HasSmallInductiveDimLE ℝ 0`, witnessing exact small inductive dimension `ind ℝ = 1`.
2. **Positive witness (`7.2.3.3` & `7.2.3.4` on Cantor space `ℕ → Bool`)**:
   - All four 0-dimensional conditions (`dim = ind = Ind = 0` and `TotallyDisconnectedSpace`) hold
     on `ℕ → Bool`.
   - `ℕ → Bool` is explicitly exhibited as the cofiltered limit in `TopCat` of the finite discrete
     truncation tower `n ↦ (Fin n → Bool)`, yielding `HasCoveringDimLE (ℕ → Bool) 0` directly from
     `hasCoveringDimLE_of_isCofilteredLimit_compactT2` AND the Stone–profinite representation from
     `exists_cofilteredLimit_finiteDiscrete_of_hasCoveringDimLE_zero`.
3. **Negative control (`7.2.3.4`, necessity of `T1Space` for `ind ≤ Ind`)**: The 2-point
   Sierpiński space `TwoPtSierp` (which is `T0Space` and `NormalSpace` but not `T1Space`) satisfies
   `HasLargeInductiveDimLE TwoPtSierp 0` (`Ind = 0`) yet `¬ HasSmallInductiveDimLE TwoPtSierp 0`
   (`ind = 1`), proving `T1Space` cannot be dropped from `HasLargeInductiveDimLE.hasSmallInductiveDimLE`.
4. **Negative control (`7.2.3.4`, necessity of `T2Space` in 0-dim TFAE)**: The 2-point indiscrete
   space `TwoPtIndisc` is compact with `dim = ind = Ind = 0`, yet not `TotallyDisconnectedSpace`.
-/

open CategoryTheory Opposite Set TopologicalSpace

namespace HigherToposTheory.Examples.InductiveAndInverseLimitDim

/-! ### 1. Exact small inductive dimension `ind ℝ = 1` (HTT Remark 7.2.3.4) -/

example : HasSmallInductiveDimLE ℝ 1 ∧ ¬ HasSmallInductiveDimLE ℝ 0 := by
  constructor
  · intro x U hUo hxU
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hUo x hxU
    let V : Set ℝ := Set.Ioo (x - ε / 2) (x + ε / 2)
    have hVo : IsOpen V := isOpen_Ioo
    have hxV : x ∈ V := ⟨by linarith, by linarith⟩
    have hVU : V ⊆ U := fun y ⟨hLo, hHi⟩ ↦ hBall (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩)
    refine ⟨V, hVo, hxV, hVU, ?_⟩
    -- `frontier V = {x - ε / 2, x + ε / 2}` is a 2-point discrete space, hence `ind = 0`:
    have hFrEq : frontier V = {x - ε / 2, x + ε / 2} := by
      have hLt : x - ε / 2 < x + ε / 2 := by linarith
      rw [frontier, closure_Ioo hLt.ne, isOpen_Ioo.interior_eq]
      ext y
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, hNot⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact Or.inr rfl
          · exact (hNot ⟨h1', h2'⟩).elim
      · rintro (rfl | rfl)
        · exact ⟨⟨le_rfl, hLt.le⟩, fun h ↦ lt_irrefl _ h.1⟩
        · exact ⟨⟨hLt.le, le_rfl⟩, fun h ↦ lt_irrefl _ h.2⟩
    intro z W hWo hzW
    -- Since `frontier V` is finite and `T1Space`, `{z}` is clopen in `frontier V`!
    have hFin : (frontier V).Finite := by
      rw [hFrEq]
      exact (Set.finite_singleton _).insert _
    have : Finite (frontier V) := hFin.to_subtype
    have hDisc : DiscreteTopology (frontier V) := inferInstance
    refine ⟨{z}, isOpen_discrete _, rfl, Set.singleton_subset_iff.mpr hzW, ?_⟩
    change closure ({z} : Set (frontier V)) \ interior ({z} : Set (frontier V)) = ∅
    rw [(isClosed_discrete _).closure_eq, (isOpen_discrete _).interior_eq, Set.sdiff_self]
  · intro hZero
    obtain ⟨V, hVo, h0V, hVSub, hFr⟩ := hZero 0 ({(1 : ℝ)}ᶜ) isClosed_singleton.isOpen_compl
      (by norm_num)
    have hVc : IsClosed V := by
      rw [← closure_subset_iff_isClosed]
      intro y hyCl
      by_contra hyV
      have : y ∈ frontier V := ⟨hyCl, fun hInt ↦ hyV (interior_subset hInt)⟩
      rw [hFr] at this
      exact this
    have hClopen : IsClopen V := ⟨hVc, hVo⟩
    have hEq := isClopen_iff.mp hClopen
    rcases hEq with hE | hU
    · rw [hE] at h0V; exact h0V
    · have h1V : (1 : ℝ) ∈ V := by rw [hU]; trivial
      exact hVSub h1V rfl

/-! ### 2. Cantor space `ℕ → Bool` as cofiltered inverse limit of finite discrete spaces (7.2.3.3 & 7.2.3.4) -/

private def cantorTruncDiagram : ℕᵒᵖ ⥤ TopCat.{0} where
  obj n := TopCat.of (Fin n.unop → Bool)
  map {m n} f :=
    TopCat.ofHom
      ⟨fun v i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (leOfHom f.unop)⟩,
       continuous_of_discreteTopology⟩
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

private def cantorTruncCone : Limits.Cone cantorTruncDiagram where
  pt := TopCat.of (ℕ → Bool)
  π :=
    { app n := TopCat.ofHom ⟨fun f i ↦ f i.1, continuous_pi fun i ↦ continuous_apply i.1⟩
      naturality _ _ _ := by ext _; rfl }

private noncomputable def isLimit_cantorTruncCone : Limits.IsLimit cantorTruncCone := by
  let L := TopCat.limitCone.{0, 0} cantorTruncDiagram
  let hL := TopCat.limitConeIsLimit.{0, 0} cantorTruncDiagram
  have hComp : ∀ n : ℕᵒᵖ, CompactSpace (cantorTruncDiagram.obj n) := fun n ↦
    inferInstanceAs (CompactSpace (Fin n.unop → Bool))
  have hT2 : ∀ n : ℕᵒᵖ, T2Space (cantorTruncDiagram.obj n) := fun n ↦
    inferInstanceAs (T2Space (Fin n.unop → Bool))
  have hT2L : T2Space L.pt := (compactSpace_and_t2Space_of_isLimit _ hComp hT2 hL).2
  let f : TopCat.of (ℕ → Bool) ⟶ L.pt := hL.lift cantorTruncCone
  have hfBij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ funext fun k ↦ ?_, fun u ↦ ?_⟩
    · have hAt := congrArg (fun v : L.pt ↦ v.1 (op (k + 1)) ⟨k, Nat.lt_succ_self k⟩) hxy
      exact hAt
    · refine ⟨fun k ↦ u.1 (op (k + 1)) ⟨k, Nat.lt_succ_self k⟩, Subtype.ext (funext fun n ↦ funext fun i ↦ ?_)⟩
      have hle : i.1 + 1 ≤ n.unop := i.isLt
      have hCompat := congrArg (fun w : Fin (i.1 + 1) → Bool ↦ w ⟨i.1, Nat.lt_succ_self i.1⟩)
        (u.2 (homOfLE hle).op)
      exact hCompat.symm
  let e : (ℕ → Bool) ≃ₜ L.pt :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfBij) f.hom.continuous
  have hIso : cantorTruncCone ≅ L :=
    Limits.Cone.ext (TopCat.isoOfHomeo e) fun n ↦ by ext x; rfl
  exact Limits.IsLimit.ofIsoLimit hL hIso.symm

/-- Direct application of HTT Remark `7.2.3.3` (forward direction) to the finite truncation tower
`n ↦ (Fin n → Bool)` proves `HasCoveringDimLE (ℕ → Bool) 0`, `HasSmallInductiveDimLE (ℕ → Bool) 0`,
`HasLargeInductiveDimLE (ℕ → Bool) 0`, `TotallyDisconnectedSpace (ℕ → Bool)`, and yields the
Stone–profinite inverse-limit representation of `ℕ → Bool`. -/
example :
    HasCoveringDimLE (ℕ → Bool) 0 ∧
    HasSmallInductiveDimLE (ℕ → Bool) 0 ∧
    HasLargeInductiveDimLE (ℕ → Bool) 0 ∧
    TotallyDisconnectedSpace (ℕ → Bool) ∧
    (∃ (J : Type) (_ : SmallCategory J) (_ : IsCofiltered J)
      (D : J ⥤ TopCat.{0}) (c : Limits.Cone D),
      c.pt = TopCat.of (ℕ → Bool) ∧
      Nonempty (Limits.IsLimit c) ∧
      (∀ j, Finite (D.obj j) ∧ DiscreteTopology (D.obj j) ∧ HasCoveringDimLE (D.obj j) 0)) := by
  have hCofiltered : IsCofiltered ℕᵒᵖ :=
    { cone_objs := fun m n ↦
        ⟨op (max m.unop n.unop), (homOfLE (le_max_left _ _)).op, (homOfLE (le_max_right _ _)).op, trivial⟩
      cone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨op 0⟩ }
  have hDim : HasCoveringDimLE (ℕ → Bool) 0 :=
    hasCoveringDimLE_of_isCofilteredLimit_compactT2 cantorTruncDiagram
      (fun n ↦ inferInstanceAs (CompactSpace (Fin n.unop → Bool)))
      (fun n ↦ inferInstanceAs (T2Space (Fin n.unop → Bool)))
      (fun n ↦ by
        have : DiscreteTopology (cantorTruncDiagram.obj n) :=
          inferInstanceAs (DiscreteTopology (Fin n.unop → Bool))
        exact hasCoveringDimLE_zero_of_discrete _)
      isLimit_cantorTruncCone
  refine ⟨hDim,
    (hasCoveringDimLE_zero_tfae_compact_t2 (ℕ → Bool)).out 1 2 |>.mp hDim,
    (hasCoveringDimLE_zero_tfae_compact_t2 (ℕ → Bool)).out 1 3 |>.mp hDim,
    (hasCoveringDimLE_zero_tfae_compact_t2 (ℕ → Bool)).out 1 4 |>.mp hDim,
    exists_cofilteredLimit_finiteDiscrete_of_hasCoveringDimLE_zero (ℕ → Bool) hDim⟩

/-! ### 3. Negative control: `Ind = 0 < 1 = ind` on the non-`T1Space` 2-point Sierpiński space -/

private structure TwoPtSierp where
  val : Bool

private instance : TopologicalSpace TwoPtSierp where
  IsOpen s := ∀ a b : TwoPtSierp, a ∈ s → a.val = false → b.val = true → b ∈ s
  isOpen_univ _ _ _ _ _ := trivial
  isOpen_inter s t hs ht a b hab ha hb := ⟨hs a b hab.1 ha hb, ht a b hab.2 ha hb⟩
  isOpen_sUnion S hS a b h ha hb := by
    rcases h with ⟨t, htS, hat⟩
    exact ⟨t, htS, hS t htS a b hat ha hb⟩

/-- Negative control: `TwoPtSierp` is `T0Space` and `NormalSpace`, yet not `T1Space`; it satisfies
`HasLargeInductiveDimLE TwoPtSierp 0` (`Ind = 0`) yet `¬ HasSmallInductiveDimLE TwoPtSierp 0`
(and `HasSmallInductiveDimLE TwoPtSierp 1`), demonstrating that `T1Space` is essential for
`ind X ≤ Ind X`. -/
example :
    T0Space TwoPtSierp ∧
    NormalSpace TwoPtSierp ∧
    ¬ T1Space TwoPtSierp ∧
    HasLargeInductiveDimLE TwoPtSierp 0 ∧
    ¬ HasSmallInductiveDimLE TwoPtSierp 0 ∧
    HasSmallInductiveDimLE TwoPtSierp 1 := by
  have hOpenT : IsOpen ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := by
    intro a b ha haF _
    cases a with
    | mk v => cases v <;> simp_all
  have hFalseInClosed (K : Set TwoPtSierp) (hK : IsClosed K) (hNE : K.Nonempty) :
      (⟨false⟩ : TwoPtSierp) ∈ K := by
    by_contra hNot
    have hTNot : (⟨true⟩ : TwoPtSierp) ∈ Kᶜ := hK.isOpen_compl ⟨false⟩ ⟨true⟩ hNot rfl rfl
    obtain ⟨⟨v⟩, hv⟩ := hNE
    cases v
    · exact hNot hv
    · exact hTNot hv
  have hT0 : T0Space TwoPtSierp := by
    refine ⟨fun a b hInsep ↦ ?_⟩
    cases a with
    | mk va =>
      cases b with
      | mk vb =>
        cases va <;> cases vb
        · rfl
        · exfalso
          have hT : (⟨true⟩ : TwoPtSierp) ∈ ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := rfl
          have hF : (⟨false⟩ : TwoPtSierp) ∈ ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) :=
            (hInsep.mem_open_iff hOpenT).mpr hT
          cases hF
        · exfalso
          have hT : (⟨true⟩ : TwoPtSierp) ∈ ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := rfl
          have hF : (⟨false⟩ : TwoPtSierp) ∈ ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) :=
            (hInsep.mem_open_iff hOpenT).mp hT
          cases hF
        · rfl
  have hNorm : NormalSpace TwoPtSierp := by
    refine ⟨fun A B hA hB hDisj ↦ ?_⟩
    by_cases hAE : A = ∅
    · subst hAE
      exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, Set.empty_disjoint _⟩
    · by_cases hBE : B = ∅
      · subst hBE
        exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, Set.disjoint_empty _⟩
      · have hFA := hFalseInClosed A hA (Set.nonempty_iff_ne_empty.mpr hAE)
        have hFB := hFalseInClosed B hB (Set.nonempty_iff_ne_empty.mpr hBE)
        exact (Set.disjoint_left.mp hDisj hFA hFB).elim
  have hNotT1 : ¬ T1Space TwoPtSierp := by
    intro hT1
    have hClosedT : IsClosed ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := isClosed_singleton
    have hFalseMem := hFalseInClosed _ hClosedT ⟨⟨true⟩, rfl⟩
    cases hFalseMem
  have hInd0 : HasLargeInductiveDimLE TwoPtSierp 0 := by
    intro K U hKc hUo hKU
    by_cases hKE : K = ∅
    · subst hKE
      exact ⟨∅, isOpen_empty, Subset.rfl, empty_subset _, by simp⟩
    · have hFalseK : (⟨false⟩ : TwoPtSierp) ∈ K :=
        hFalseInClosed K hKc (Set.nonempty_iff_ne_empty.mpr hKE)
      have hUUniv : U = Set.univ := by
        ext ⟨v⟩
        simp only [Set.mem_univ, iff_true]
        cases v
        · exact hKU hFalseK
        · exact hUo ⟨false⟩ ⟨true⟩ (hKU hFalseK) rfl rfl
      refine ⟨Set.univ, isOpen_univ, subset_univ _, by rw [hUUniv], by simp⟩
  have hNotSmall0 : ¬ HasSmallInductiveDimLE TwoPtSierp 0 := by
    intro hSmall
    obtain ⟨V, hVo, hTV, hVSub, hFr⟩ := hSmall ⟨true⟩ {⟨true⟩} hOpenT rfl
    have hVEq : V = {⟨true⟩} := Set.Subset.antisymm hVSub (Set.singleton_subset_iff.mpr hTV)
    have hFalseCl : (⟨false⟩ : TwoPtSierp) ∈ closure V := by
      rw [mem_closure_iff]
      intro W hWo hFW
      exact ⟨⟨true⟩, hWo ⟨false⟩ ⟨true⟩ hFW rfl rfl, hTV⟩
    have hFalseNotInt : (⟨false⟩ : TwoPtSierp) ∉ interior V := by
      intro hInt
      have : (⟨false⟩ : TwoPtSierp) ∈ V := interior_subset hInt
      rw [hVEq] at this
      cases this
    have : (⟨false⟩ : TwoPtSierp) ∈ frontier V := ⟨hFalseCl, hFalseNotInt⟩
    rw [hFr] at this
    exact this
  have hSmall1 : HasSmallInductiveDimLE TwoPtSierp 1 := by
    intro x U hUo hxU
    cases x with
    | mk v =>
      cases v
      · have hUUniv : U = Set.univ := by
          ext ⟨w⟩; simp only [Set.mem_univ, iff_true]
          cases w
          · exact hxU
          · exact hUo ⟨false⟩ ⟨true⟩ hxU rfl rfl
        refine ⟨Set.univ, isOpen_univ, trivial, by rw [hUUniv], ?_⟩
        have : IsEmpty (frontier (Set.univ : Set TwoPtSierp)) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
        exact HasSmallInductiveDimLE.of_isEmpty 0
      · refine ⟨{⟨true⟩}, hOpenT, rfl, Set.singleton_subset_iff.mpr hxU, ?_⟩
        -- `frontier {⟨true⟩}` is a subsingleton `{⟨false⟩}`, hence `ind = 0`:
        intro z W hWo hzW
        have hSub : Subsingleton (frontier ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp)) := by
          refine ⟨fun a b ↦ Subtype.ext ?_⟩
          have haF : a.1 = ⟨false⟩ := by
            cases h : a.1 with
            | mk w =>
              cases w
              · rfl
              · exfalso
                have : a.1 ∈ interior ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := by
                  rw [hOpenT.interior_eq, h]; rfl
                exact a.2.2 this
          have hbF : b.1 = ⟨false⟩ := by
            cases h : b.1 with
            | mk w =>
              cases w
              · rfl
              · exfalso
                have : b.1 ∈ interior ({(⟨true⟩ : TwoPtSierp)} : Set TwoPtSierp) := by
                  rw [hOpenT.interior_eq, h]; rfl
                exact b.2.2 this
          exact haF.trans hbF.symm
        have hWUniv : W = Set.univ := by
          ext w; simp only [Set.mem_univ, iff_true]
          rw [Subsingleton.elim w z]; exact hzW
        exact ⟨Set.univ, isOpen_univ, trivial, by rw [hWUniv], by simp⟩
  exact ⟨hT0, hNorm, hNotT1, hInd0, hNotSmall0, hSmall1⟩

/-! ### 4. Negative control: necessity of `T2Space` in 0-dimensional TFAE -/

private structure TwoPtIndisc where
  val : Bool

private instance : TopologicalSpace TwoPtIndisc where
  IsOpen s := s = ∅ ∨ s = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
  isOpen_sUnion S hS := by
    by_cases h : Set.univ ∈ S
    · right
      exact Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ⟨Set.univ, h, trivial⟩
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t htS
      rcases hS t htS with rfl | rfl
      · exact id
      · exact (h htS).elim

/-- Negative control: the 2-point indiscrete space is compact and satisfies `HasCoveringDimLE _ 0`,
`HasSmallInductiveDimLE _ 0`, and `HasLargeInductiveDimLE _ 0`, yet is not
`TotallyDisconnectedSpace`, confirming `T2Space` is essential in
`hasCoveringDimLE_zero_tfae_compact_t2`. -/
example :
    CompactSpace TwoPtIndisc ∧
    HasCoveringDimLE TwoPtIndisc 0 ∧
    HasSmallInductiveDimLE TwoPtIndisc 0 ∧
    HasLargeInductiveDimLE TwoPtIndisc 0 ∧
    ¬ TotallyDisconnectedSpace TwoPtIndisc := by
  have hInd0 : HasLargeInductiveDimLE TwoPtIndisc 0 := by
    intro K U hKc hUo hKU
    rcases hUo with rfl | rfl
    · exact ⟨∅, isOpen_empty, hKU, Subset.rfl, by simp⟩
    · exact ⟨Set.univ, isOpen_univ, subset_univ _, Subset.rfl, by simp⟩
  have hSmall0 : HasSmallInductiveDimLE TwoPtIndisc 0 := by
    intro x U hUo hxU
    rcases hUo with rfl | rfl
    · exact hxU.elim
    · exact ⟨Set.univ, isOpen_univ, trivial, Subset.rfl, by simp⟩
  have hDim0 : HasCoveringDimLE TwoPtIndisc 0 := by
    intro α U hUo hUCov
    have hEx : ∃ a : α, U a = Set.univ := by
      have : (⟨false⟩ : TwoPtIndisc) ∈ ⋃ a, U a := by rw [hUCov]; trivial
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp this
      rcases hUo a with hE | hU
      · rw [hE] at ha; exact ha.elim
      · exact ⟨a, hU⟩
    classical
    let a₀ := hEx.choose
    refine ⟨fun a ↦ if a = a₀ then Set.univ else ∅,
      fun a ↦ by dsimp only; split_ifs <;> [exact isOpen_univ; exact isOpen_empty],
      by apply Set.Subset.antisymm (Set.subset_univ _); intro x _; exact Set.mem_iUnion.mpr ⟨a₀, by simp⟩,
      fun a ↦ by dsimp only; split_ifs with h <;> [rw [h, hEx.choose_spec]; exact empty_subset _], ?_⟩
    rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hfInj hx
    have h0 : f 0 = a₀ := by
      have := hx 0; by_contra hne; simp [hne] at this
    have h1 : f 1 = a₀ := by
      have := hx 1; by_contra hne; simp [hne] at this
    exact absurd (hfInj (h0.trans h1.symm)) (by decide)
  have hNotTD : ¬ TotallyDisconnectedSpace TwoPtIndisc := by
    intro hTD
    have hConn : IsPreconnected (Set.univ : Set TwoPtIndisc) := by
      intro u v hu hv hCov ⟨x, _, hxu⟩ ⟨y, _, hyv⟩
      rcases hu with rfl | rfl
      · exact hxu.elim
      · rcases hv with rfl | rfl
        · exact hyv.elim
        · exact ⟨x, trivial, trivial, trivial⟩
    have hEq : (⟨false⟩ : TwoPtIndisc) = ⟨true⟩ :=
      hTD.isTotallyDisconnected_univ _ (subset_univ _) hConn trivial trivial
    cases hEq
  have hComp : CompactSpace TwoPtIndisc := by
    have : Finite TwoPtIndisc := Finite.of_equiv Bool
      { toFun := TwoPtIndisc.mk, invFun := TwoPtIndisc.val,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    infer_instance
  exact ⟨hComp, hDim0, hSmall0, hInd0, hNotTD⟩

end HigherToposTheory.Examples.InductiveAndInverseLimitDim
