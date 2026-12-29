module

public import Mathlib.Order.Heyting.Basic
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Spectral.Basic

/-!
# Heyting Spaces, Heyting Dimension, and Krull Dimension (HTT §7.2.4)

Formalization of HTT §7.2.4 (`7.2.4.1`, `7.2.4.2`, `7.2.4.3`, `7.2.4.4`, `7.2.4.5`, `7.2.4.6`,
`7.2.4.7`; April 9, 2017,
[PDF pp. 760–762](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=760),
printed pp. 742–744):

- **Heyting spaces & Remark `7.2.4.1`**:
  - `IsHeytingSpace X`: a topological space `X` whose compact open subsets form a basis for the
    topology, are stable under finite intersections (in particular `CompactSpace X`), and satisfy
    that `interior (U ∪ Vᶜ)` is compact whenever `U, V` are compact open.
  - `CompactOpens X`: the lattice of compact open subsets of a Heyting space `X`, equipped with a
    canonical `HeytingAlgebra` structure (`himp U V = interior (V ∪ Uᶜ)`).
  - `HeytingSpectrum L`: the space of prime filters of any `HeytingAlgebra L`, proved to be a
    sober Heyting space (`HeytingSpectrum.isHeytingSpace_heytingSpectrum`, `QuasiSober`, `T0Space`),
    with `HeytingSpectrum.compactOpensOrderIso : L ≃o CompactOpens (HeytingSpectrum L)` and
    `HeytingSpectrum.soberHeytingHomeoSpectrum : X ≃ₜ HeytingSpectrum (CompactOpens X)` for every
    sober Heyting space `X`.
- **Remark `7.2.4.2`**: Every `NoetherianSpace` is a Heyting space
  (`IsHeytingSpace.of_noetherianSpace`).
- **Remark `7.2.4.3`**: Every compact open subspace `U` and every cocompact closed subspace `K`
  of a Heyting space is a Heyting space (`IsHeytingSpace.of_compactOpen`,
  `IsHeytingSpace.of_cocompactClosed`), and the boundary `frontier U` of any compact open
  `U` is cocompact closed (`isCocompactClosed_frontier_of_isOpen_isCompact`), hence a Heyting space
  (`IsHeytingSpace.of_frontier_compactOpen`).
- **Heyting dimension & Remark `7.2.4.4`**:
  - `HasHeytingDimLE X α` (for `α : WithBot Ordinal.{u}`): recursive ordinal Heyting dimension
    (`⊥` iff `IsEmpty X`; `↑β` iff every compact open `U` has `frontier U` of Heyting dimension
    `< ↑β`), plus `heytingDim X : WithTop (WithBot Ordinal.{u})`.
  - For a `T0Space` Heyting space `X`, `hasHeytingDimLE_zero_iff_t2Space`:
    `HasHeytingDimLE X (0 : Ordinal.{u}) ↔ T2Space X`. (As shown by the 2-point indiscrete space in
    `Examples/HeytingDimension.lean`, the `T0Space` hypothesis tacitly used in HTT §7.2.4 is
    necessary for `→`.)
  - `isHeytingSpace_t0_dimZero_iff_compact_t2_totallyDisconnected`: `T0` Heyting spaces of Heyting
    dimension `≤ 0` are precisely compact totally disconnected Hausdorff spaces, which are
    paracompact (`ParacompactSpace`) and have pairwise-disjoint finite clopen refinements of every
    open cover (`paracompact_and_coveringDim_zero_of_compact_t2_totallyDisconnected`).
- **Proposition `7.2.4.5`**:
  1. `HasHeytingDimLE.of_compactOpen` and `HasHeytingDimLE.of_cocompactClosed`: compact open and
     cocompact closed subspaces inherit `HasHeytingDimLE _ α`.
  2. `HasHeytingDimLE.of_finite_iUnion_compactOpen`: a finite union of compact open subspaces of
     Heyting dimension `≤ α` has Heyting dimension `≤ α`.
  3. `HasHeytingDimLE.of_finite_iUnion_cocompactClosed`: a finite union of cocompact closed
     subspaces of Heyting dimension `≤ α` has Heyting dimension `≤ α`.
- **Remark `7.2.4.6`**: The 2-point Sierpiński space `SierpinskiTwo` is a Noetherian Heyting space
  with Heyting dimension `1` (not `≤ 0`), yet is the union of two locally closed subspaces of
  Heyting dimension `0` (`SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample`).
- **Proposition `7.2.4.7`**: For any Noetherian space `X`, defining ordinal Krull rank
  `krullRank (K : IrreducibleCloseds X) : Ordinal.{u}` via `WellFounded.rank (· < ·)` and
  `krullDim X : WithBot Ordinal.{u}` (`⊥` when `IsEmpty (IrreducibleCloseds X)`, otherwise
  `↑(⨆ K : IrreducibleCloseds X, krullRank K)`), proves `hasHeytingDimLE_iff_krullDim_le` and
  `heytingDim_eq_krullDim`.
-/

public section

open TopologicalSpace Topology

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Heyting spaces and Remark 7.2.4.1 -/

/-- **HTT §7.2.4 (Heyting space).** A topological space `X` is a *Heyting space* if:
1. the compact open subsets of `X` form a basis for the topology of `X`;
2. `X` is compact and the intersection of any two compact open subsets is compact;
3. for any two compact open subsets `U, V ⊆ X`, `interior (U ∪ Vᶜ)` is compact. -/
class IsHeytingSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Compact open subsets form a topological basis. -/
  isTopologicalBasis_compactOpen : IsTopologicalBasis { U : Set X | IsOpen U ∧ IsCompact U }
  /-- The whole space `X` is compact (empty finite intersection). -/
  compactSpace : CompactSpace X
  /-- Binary intersection of compact open subsets is compact. -/
  isCompact_inter_of_isOpen :
    ∀ ⦃U V : Set X⦄, IsOpen U → IsCompact U → IsOpen V → IsCompact V → IsCompact (U ∩ V)
  /-- Heyting implication of compact opens is compact: `interior (U ∪ Vᶜ)` is compact. -/
  isCompact_interior_union_compl :
    ∀ ⦃U V : Set X⦄, IsOpen U → IsCompact U → IsOpen V → IsCompact V →
      IsCompact (interior (U ∪ Vᶜ))

attribute [instance] IsHeytingSpace.compactSpace

/-- A subset `K ⊆ X` is *cocompact closed* (HTT Remark 7.2.4.3) if its complement `Kᶜ` is compact
and open (equivalently, `K` is closed and `Kᶜ` is compact). -/
@[expose]
def IsCocompactClosed {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  IsOpen Kᶜ ∧ IsCompact Kᶜ

theorem IsCocompactClosed.isClosed {X : Type u} [TopologicalSpace X] {K : Set X}
    (hK : IsCocompactClosed K) : IsClosed K :=
  isOpen_compl_iff.mp hK.1

theorem IsCocompactClosed.isCompact_compl {X : Type u} [TopologicalSpace X] {K : Set X}
    (hK : IsCocompactClosed K) : IsCompact Kᶜ :=
  hK.2

theorem isCocompactClosed_compl_iff {X : Type u} [TopologicalSpace X] {U : Set X} :
    IsCocompactClosed Uᶜ ↔ IsOpen U ∧ IsCompact U := by
  simp only [IsCocompactClosed, compl_compl]

theorem isCocompactClosed_empty (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    IsCocompactClosed (∅ : Set X) := by
  rw [IsCocompactClosed, Set.compl_empty]
  exact ⟨isOpen_univ, isCompact_univ⟩

theorem isCocompactClosed_univ (X : Type u) [TopologicalSpace X] :
    IsCocompactClosed (Set.univ : Set X) := by
  rw [IsCocompactClosed, Set.compl_univ]
  exact ⟨isOpen_empty, isCompact_empty⟩

/-- Transport `IsHeytingSpace` along a homeomorphism. -/
theorem IsHeytingSpace.of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [hX : IsHeytingSpace X] (e : X ≃ₜ Y) :
    IsHeytingSpace Y where
  isTopologicalBasis_compactOpen := by
    have hBasis := e.symm.isInducing.isTopologicalBasis hX.isTopologicalBasis_compactOpen
    refine hBasis.of_isOpen_of_subset (fun _ h ↦ h.1) ?_
    rintro W ⟨U, ⟨hUo, hUc⟩, rfl⟩
    refine ⟨hUo.preimage e.symm.continuous, ?_⟩
    have hPre : e.symm ⁻¹' U = e '' U := by
      ext y
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rw [Set.mem_preimage, ← hxy, e.symm_apply_apply]; exact hx⟩
    rw [hPre]
    exact hUc.image e.continuous
  compactSpace := e.compactSpace
  isCompact_inter_of_isOpen U V hUo hUc hVo hVc := by
    have hU' : IsOpen (e ⁻¹' U) ∧ IsCompact (e ⁻¹' U) :=
      ⟨hUo.preimage e.continuous, by
        have hEq : e ⁻¹' U = e.symm '' U := by
          ext x
          exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [Set.mem_preimage, ← hyx, e.apply_symm_apply]; exact hy⟩
        rw [hEq]; exact hUc.image e.symm.continuous⟩
    have hV' : IsOpen (e ⁻¹' V) ∧ IsCompact (e ⁻¹' V) :=
      ⟨hVo.preimage e.continuous, by
        have hEq : e ⁻¹' V = e.symm '' V := by
          ext x
          exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [Set.mem_preimage, ← hyx, e.apply_symm_apply]; exact hy⟩
        rw [hEq]; exact hVc.image e.symm.continuous⟩
    have hInt := hX.isCompact_inter_of_isOpen hU'.1 hU'.2 hV'.1 hV'.2
    have hEq : U ∩ V = e '' (e ⁻¹' U ∩ e ⁻¹' V) := by
      ext y
      exact ⟨fun ⟨hyU, hyV⟩ ↦ ⟨e.symm y, ⟨by simpa using hyU, by simpa using hyV⟩,
        e.apply_symm_apply y⟩, fun ⟨x, ⟨hxU, hxV⟩, hxy⟩ ↦ by subst hxy; exact ⟨hxU, hxV⟩⟩
    rw [hEq]
    exact hInt.image e.continuous
  isCompact_interior_union_compl U V hUo hUc hVo hVc := by
    have hU' : IsOpen (e ⁻¹' U) ∧ IsCompact (e ⁻¹' U) :=
      ⟨hUo.preimage e.continuous, by
        have hEq : e ⁻¹' U = e.symm '' U := by
          ext x
          exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [Set.mem_preimage, ← hyx, e.apply_symm_apply]; exact hy⟩
        rw [hEq]; exact hUc.image e.symm.continuous⟩
    have hV' : IsOpen (e ⁻¹' V) ∧ IsCompact (e ⁻¹' V) :=
      ⟨hVo.preimage e.continuous, by
        have hEq : e ⁻¹' V = e.symm '' V := by
          ext x
          exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [Set.mem_preimage, ← hyx, e.apply_symm_apply]; exact hy⟩
        rw [hEq]; exact hVc.image e.symm.continuous⟩
    have hH := hX.isCompact_interior_union_compl hU'.1 hU'.2 hV'.1 hV'.2
    have hPre : U ∪ Vᶜ = e '' (e ⁻¹' U ∪ (e ⁻¹' V)ᶜ) := by
      ext y
      exact ⟨fun hy ↦ ⟨e.symm y, hy.imp (by simpa using ·) (by simpa using ·),
        e.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ by subst hxy; exact hx⟩
    have hEq : interior (U ∪ Vᶜ) = e '' interior (e ⁻¹' U ∪ (e ⁻¹' V)ᶜ) := by
      rw [hPre, e.image_interior]
    rw [hEq]
    exact hH.image e.continuous

/-- Every Heyting space is a Mathlib `PrespectralSpace`. -/
instance (priority := low) IsHeytingSpace.prespectralSpace (X : Type u) [TopologicalSpace X]
    [hX : IsHeytingSpace X] : PrespectralSpace X where
  isTopologicalBasis := hX.isTopologicalBasis_compactOpen

/-- Every Heyting space is quasi-separated. -/
instance (priority := low) IsHeytingSpace.quasiSeparatedSpace (X : Type u) [TopologicalSpace X]
    [hX : IsHeytingSpace X] : QuasiSeparatedSpace X where
  inter_isCompact _ _ hUo hUc hVo hVc := hX.isCompact_inter_of_isOpen hUo hUc hVo hVc

/-- The type of compact open subsets of a topological space `X`. -/
structure CompactOpens (X : Type u) [TopologicalSpace X] where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Openness of the subset. -/
  isOpen' : IsOpen carrier
  /-- Compactness of the subset. -/
  isCompact' : IsCompact carrier

namespace CompactOpens

variable {X : Type u} [TopologicalSpace X]

instance : SetLike (CompactOpens X) X where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr

@[ext]
theorem ext {U V : CompactOpens X} (h : (U : Set X) = (V : Set X)) : U = V :=
  SetLike.ext' h

theorem isOpen (U : CompactOpens X) : IsOpen (U : Set X) := U.isOpen'

theorem isCompact (U : CompactOpens X) : IsCompact (U : Set X) := U.isCompact'

/-- **HTT Remark 7.2.4.1 (part 1).** For any Heyting space `X`, the poset `CompactOpens X` of
compact open subsets of `X` forms a `HeytingAlgebra`, with Heyting implication
`U ⇨ V = interior (V ∪ Uᶜ)`. -/
instance [hX : IsHeytingSpace X] : HeytingAlgebra (CompactOpens X) where
  le U V := (U : Set X) ⊆ (V : Set X)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup U V := ⟨(U : Set X) ∪ V, U.isOpen.union V.isOpen, U.isCompact.union V.isCompact⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf U V := ⟨(U : Set X) ∩ V, U.isOpen.inter V.isOpen,
    hX.isCompact_inter_of_isOpen U.isOpen U.isCompact V.isOpen V.isCompact⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ, isOpen_univ, isCompact_univ⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, isOpen_empty, isCompact_empty⟩
  bot_le _ := Set.empty_subset _
  himp U V := ⟨interior ((V : Set X) ∪ (U : Set X)ᶜ), isOpen_interior,
    hX.isCompact_interior_union_compl V.isOpen V.isCompact U.isOpen U.isCompact⟩
  le_himp_iff W U V := by
    constructor
    · intro h x ⟨hxW, hxU⟩
      have hMem := interior_subset (h hxW)
      rcases hMem with hxV | hxNotU
      · exact hxV
      · exact (hxNotU hxU).elim
    · intro h
      refine interior_maximal (fun x hxW ↦ ?_) W.isOpen
      by_cases hxU : x ∈ (U : Set X)
      · exact Or.inl (h ⟨hxW, hxU⟩)
      · exact Or.inr hxU
  compl U := ⟨interior (U : Set X)ᶜ, isOpen_interior, by
    have h := hX.isCompact_interior_union_compl isOpen_empty isCompact_empty U.isOpen U.isCompact
    simpa only [Set.empty_union] using h⟩
  himp_bot U := by
    apply ext
    change interior (∅ ∪ (U : Set X)ᶜ) = interior (U : Set X)ᶜ
    rw [Set.empty_union]

end CompactOpens

/-- **HTT Remark 7.2.4.1 (prime-filter spectrum of a Heyting algebra).** A prime filter of a
Heyting algebra `L` is a proper upward-closed subset containing `⊤`, closed under `⊓`, and
splitting `⊔`. -/
structure HeytingSpectrum (L : Type u) [HeytingAlgebra L] where
  /-- Underlying subset of `L`. -/
  carrier : Set L
  /-- `⊤` lies in the filter. -/
  top_mem' : ⊤ ∈ carrier
  /-- `⊥` does not lie in the filter. -/
  not_bot_mem' : ⊥ ∉ carrier
  /-- Upward closure. -/
  upward_closed' : ∀ ⦃a b : L⦄, a ∈ carrier → a ≤ b → b ∈ carrier
  /-- Closure under binary meets. -/
  inf_mem' : ∀ ⦃a b : L⦄, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  /-- Primeness: `a ⊔ b ∈ F → a ∈ F ∨ b ∈ F`. -/
  sup_mem' : ∀ ⦃a b : L⦄, a ⊔ b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

namespace HeytingSpectrum

variable {L : Type u} [HeytingAlgebra L]

instance : SetLike (HeytingSpectrum L) L where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

@[ext]
theorem ext {F G : HeytingSpectrum L} (h : ∀ a, a ∈ F ↔ a ∈ G) : F = G :=
  SetLike.ext h

theorem top_mem (F : HeytingSpectrum L) : (⊤ : L) ∈ F := F.top_mem'
theorem not_bot_mem (F : HeytingSpectrum L) : (⊥ : L) ∉ F := F.not_bot_mem'
theorem upward_closed (F : HeytingSpectrum L) {a b : L} (ha : a ∈ F) (hab : a ≤ b) : b ∈ F :=
  F.upward_closed' ha hab
theorem inf_mem (F : HeytingSpectrum L) {a b : L} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F :=
  F.inf_mem' ha hb
theorem sup_mem (F : HeytingSpectrum L) {a b : L} (hab : a ⊔ b ∈ F) : a ∈ F ∨ b ∈ F :=
  F.sup_mem' hab

theorem inf_mem_iff (F : HeytingSpectrum L) (a b : L) : a ⊓ b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  ⟨fun h ↦ ⟨F.upward_closed h inf_le_left, F.upward_closed h inf_le_right⟩,
   fun ⟨ha, hb⟩ ↦ F.inf_mem ha hb⟩

theorem sup_mem_iff (F : HeytingSpectrum L) (a b : L) : a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F :=
  ⟨F.sup_mem, fun h ↦ h.elim (fun ha ↦ F.upward_closed ha le_sup_left)
    (fun hb ↦ F.upward_closed hb le_sup_right)⟩

/-- Prime filter separation theorem for distributive lattices (via Zorn's lemma):
given `a : L` and a downward-closed `⊔`-subsemilattice `I ⊆ L` containing `⊥` with `a ∉ I`, there
exists a prime filter `F : HeytingSpectrum L` with `a ∈ F` and `F ∩ I = ∅`. -/
theorem exists_primeFilter_disjoint {a : L} {I : Set L}
    (hBotI : (⊥ : L) ∈ I)
    (hDownI : ∀ ⦃x y : L⦄, y ∈ I → x ≤ y → x ∈ I)
    (hSupI : ∀ ⦃x y : L⦄, x ∈ I → y ∈ I → x ⊔ y ∈ I)
    (haI : a ∉ I) :
    ∃ F : HeytingSpectrum L, a ∈ F ∧ ∀ x ∈ I, x ∉ F := by
  -- Consider the family `𝒮` of filters (containing `a`, upward-closed, `⊓`-closed) disjoint from `I`.
  let IsGood (S : Set L) : Prop :=
    a ∈ S ∧ (∀ ⦃x y : L⦄, x ∈ S → x ≤ y → y ∈ S) ∧
      (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x ⊓ y ∈ S) ∧ Disjoint S I
  have hZorn : ∃ M, Maximal (fun S ↦ S ∈ Set.ofPred IsGood) M := by
    refine zorn_subset (Set.ofPred IsGood) fun c hc hChain ↦ ?_
    by_cases hcEmpty : c.Nonempty
    · refine ⟨⋃₀ c, ?_, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
      obtain ⟨S₀, hS₀⟩ := hcEmpty
      refine ⟨Set.mem_sUnion.mpr ⟨S₀, hS₀, (hc hS₀).1⟩, ?_, ?_, ?_⟩
      · rintro x y hx hxy
        obtain ⟨S, hSc, hxS⟩ := Set.mem_sUnion.mp hx
        exact Set.mem_sUnion.mpr ⟨S, hSc, (hc hSc).2.1 hxS hxy⟩
      · rintro x y hx hy
        obtain ⟨S₁, hS₁, hxS₁⟩ := Set.mem_sUnion.mp hx
        obtain ⟨S₂, hS₂, hyS₂⟩ := Set.mem_sUnion.mp hy
        rcases hChain.total hS₁ hS₂ with hSub | hSub
        · exact Set.mem_sUnion.mpr ⟨S₂, hS₂, (hc hS₂).2.2.1 (hSub hxS₁) hyS₂⟩
        · exact Set.mem_sUnion.mpr ⟨S₁, hS₁, (hc hS₁).2.2.1 hxS₁ (hSub hyS₂)⟩
      · rw [Set.disjoint_left]
        intro x hx hxI
        obtain ⟨S, hSc, hxS⟩ := Set.mem_sUnion.mp hx
        exact Set.disjoint_left.mp (hc hSc).2.2.2 hxS hxI
    · rw [Set.not_nonempty_iff_eq_empty] at hcEmpty
      refine ⟨Set.Ici a, ⟨le_rfl, fun _ _ hx hxy ↦ hx.trans hxy,
        fun _ _ hx hy ↦ le_inf hx hy, Set.disjoint_left.mpr fun x hax hxI ↦ haI (hDownI hxI hax)⟩,
        fun S hS ↦ by rw [hcEmpty] at hS; exact hS.elim⟩
  obtain ⟨M, ⟨⟨haM, hUpM, hInfM, hDisjM⟩, hMax⟩⟩ := hZorn
  have hPrime : ∀ x y : L, x ⊔ y ∈ M → x ∈ M ∨ y ∈ M := by
    intro x y hxy
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hxNot, hyNot⟩ := hNeither
    let extFilter (z : L) : Set L := { w | ∃ m ∈ M, m ⊓ z ≤ w }
    have hExtGood (z : L) (hzNot : z ∉ M) : ¬ Disjoint (extFilter z) I := by
      intro hDisj
      have hSub : M ⊆ extFilter z := fun m hm ↦ ⟨m, hm, inf_le_left⟩
      have hGood : IsGood (extFilter z) :=
        ⟨hSub haM,
         fun u v ⟨m, hm, hmu⟩ huv ↦ ⟨m, hm, hmu.trans huv⟩,
         fun u v ⟨m₁, hm₁, hu⟩ ⟨m₂, hm₂, hv⟩ ↦
           ⟨m₁ ⊓ m₂, hInfM hm₁ hm₂,
            le_inf ((inf_le_inf_right z inf_le_left).trans hu)
              ((inf_le_inf_right z inf_le_right).trans hv)⟩,
         hDisj⟩
      have hzMem : z ∈ extFilter z := ⟨a, haM, inf_le_right⟩
      exact hzNot (hMax hGood hSub hzMem)
    obtain ⟨u, ⟨m₁, hm₁, hm₁x⟩, huI⟩ := Set.not_disjoint_iff.mp (hExtGood x hxNot)
    obtain ⟨v, ⟨m₂, hm₂, hm₂y⟩, hvI⟩ := Set.not_disjoint_iff.mp (hExtGood y hyNot)
    have hm : m₁ ⊓ m₂ ∈ M := hInfM hm₁ hm₂
    have hInM : (m₁ ⊓ m₂) ⊓ (x ⊔ y) ∈ M := hInfM hm hxy
    have hLe : (m₁ ⊓ m₂) ⊓ (x ⊔ y) ≤ u ⊔ v := by
      rw [inf_sup_left]
      exact sup_le (((inf_le_inf_right x inf_le_left).trans hm₁x).trans le_sup_left)
        (((inf_le_inf_right y inf_le_right).trans hm₂y).trans le_sup_right)
    have huvI : (m₁ ⊓ m₂) ⊓ (x ⊔ y) ∈ I := hDownI (hSupI huI hvI) hLe
    exact Set.disjoint_left.mp hDisjM hInM huvI
  refine ⟨⟨M, hUpM haM le_top, fun hBot ↦ Set.disjoint_left.mp hDisjM hBot hBotI,
    hUpM, hInfM, hPrime⟩, haM, fun x hxI hxM ↦ Set.disjoint_left.mp hDisjM hxM hxI⟩

/-- Prime filters separate elements of a Heyting algebra. -/
theorem exists_primeFilter_separating {a b : L} (hab : ¬ a ≤ b) :
    ∃ F : HeytingSpectrum L, a ∈ F ∧ b ∉ F := by
  obtain ⟨F, haF, hDisj⟩ := exists_primeFilter_disjoint (a := a) (I := Set.Iic b)
    bot_le (fun _ _ hy hxy ↦ hxy.trans hy) (fun _ _ hx hy ↦ sup_le hx hy) hab
  exact ⟨F, haF, hDisj b le_rfl⟩

/-- Basic open set `D(a) = { F | a ∈ F }` in `HeytingSpectrum L`. -/
@[expose]
def basicOpen (a : L) : Set (HeytingSpectrum L) :=
  { F | a ∈ F }

@[simp]
theorem mem_basicOpen (a : L) (F : HeytingSpectrum L) : F ∈ basicOpen a ↔ a ∈ F :=
  Iff.rfl

theorem basicOpen_top : basicOpen (⊤ : L) = Set.univ := by
  ext F; simp [top_mem]

theorem basicOpen_bot : basicOpen (⊥ : L) = ∅ := by
  ext F; simp [not_bot_mem]

theorem basicOpen_inter (a b : L) : basicOpen a ∩ basicOpen b = basicOpen (a ⊓ b) := by
  ext F; simp [inf_mem_iff]

theorem basicOpen_union (a b : L) : basicOpen a ∪ basicOpen b = basicOpen (a ⊔ b) := by
  ext F; simp [sup_mem_iff]

theorem basicOpen_subset_iff (a b : L) : basicOpen a ⊆ basicOpen b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hNot
    obtain ⟨F, haF, hbF⟩ := exists_primeFilter_separating hNot
    exact hbF (h haF)
  · intro hab F haF
    exact F.upward_closed haF hab

theorem basicOpen_injective : Function.Injective (basicOpen (L := L)) := fun a b h ↦
  le_antisymm ((basicOpen_subset_iff a b).1 h.subset) ((basicOpen_subset_iff b a).1 h.symm.subset)

/-- Spectral topology on `HeytingSpectrum L`, generated by `{ basicOpen a | a : L }`. -/
instance : TopologicalSpace (HeytingSpectrum L) :=
  TopologicalSpace.generateFrom (Set.range (basicOpen (L := L)))

theorem isTopologicalBasis_basicOpen :
    IsTopologicalBasis (Set.range (basicOpen (L := L))) :=
  ⟨by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ F ⟨haF, hbF⟩
    exact ⟨basicOpen (a ⊓ b), ⟨a ⊓ b, rfl⟩, F.inf_mem haF hbF,
      by rw [basicOpen_inter]⟩,
   by
    rw [Set.sUnion_eq_univ_iff]
    intro F
    exact ⟨basicOpen ⊤, ⟨⊤, rfl⟩, F.top_mem⟩,
   rfl⟩

theorem isOpen_basicOpen (a : L) : IsOpen (basicOpen a) :=
  isTopologicalBasis_basicOpen.isOpen ⟨a, rfl⟩

/-- Every basic open `basicOpen a` is compact in `HeytingSpectrum L`. -/
theorem isCompact_basicOpen (a : L) : IsCompact (basicOpen a) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hCover
  -- Express each `U i` as a union of basic opens; let `S` be the set of all `b : L` with
  -- `basicOpen b ⊆ U i` for some `i`.
  let S : Set L := { b | ∃ i : ι, basicOpen b ⊆ U i }
  let I : Set L := { x | ∃ t : Finset L, (↑t : Set L) ⊆ S ∧ x ≤ t.sup id }
  have hBotI : (⊥ : L) ∈ I := ⟨∅, by simp, by simp⟩
  have hDownI : ∀ ⦃x y : L⦄, y ∈ I → x ≤ y → x ∈ I := fun x y ⟨t, ht, hyt⟩ hxy ↦
    ⟨t, ht, hxy.trans hyt⟩
  have hSupI : ∀ ⦃x y : L⦄, x ∈ I → y ∈ I → x ⊔ y ∈ I := by
    rintro x y ⟨t₁, ht₁, hx⟩ ⟨t₂, ht₂, hy⟩
    classical
    refine ⟨t₁ ∪ t₂, by intro z hz; simp only [Finset.coe_union, Set.mem_union] at hz; exact hz.elim (ht₁ ·) (ht₂ ·), ?_⟩
    rw [Finset.sup_union]
    exact sup_le_sup hx hy
  have haI : a ∈ I := by
    by_contra haNot
    obtain ⟨F, haF, hDisj⟩ := exists_primeFilter_disjoint hBotI hDownI hSupI haNot
    obtain ⟨i, hFi⟩ := Set.mem_iUnion.mp (hCover haF)
    obtain ⟨_, ⟨b, rfl⟩, hbF, hbSub⟩ :=
      isTopologicalBasis_basicOpen.isOpen_iff.mp (hUo i) F hFi
    have hbI : b ∈ I := ⟨{b}, by intro z hz; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz; exact ⟨i, hbSub⟩, by simp⟩
    exact hDisj b hbI hbF
  obtain ⟨t, htS, hat⟩ := haI
  classical
  let pick (b : L) : ι → Prop := fun i ↦ basicOpen b ⊆ U i
  have hPick : ∀ b ∈ t, ∃ i : ι, basicOpen b ⊆ U i := fun b hb ↦ htS hb
  let s : Finset ι := t.attach.image fun b ↦ (hPick b.1 b.2).choose
  refine ⟨s, fun F haF ↦ ?_⟩
  have hSupF : t.sup id ∈ F := F.upward_closed haF hat
  have hEx : ∃ b ∈ t, b ∈ F := by
    clear hPick s htS hat haF
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty] at hSupF
      exact (F.not_bot_mem hSupF).elim
    | @insert b t' hbNot ih =>
      rw [Finset.sup_insert] at hSupF
      rcases F.sup_mem hSupF with hbF | htF
      · exact ⟨b, Finset.mem_insert_self b t', hbF⟩
      · obtain ⟨c, hc, hcF⟩ := ih htF
        exact ⟨c, Finset.mem_insert_of_mem hc, hcF⟩
  obtain ⟨b, hbt, hbF⟩ := hEx
  have hiMem : (hPick b hbt).choose ∈ s :=
    Finset.mem_image.mpr ⟨⟨b, hbt⟩, Finset.mem_attach _ _, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨(hPick b hbt).choose, hiMem, (hPick b hbt).choose_spec hbF⟩

/-- Every compact open subset of `HeytingSpectrum L` is a basic open `basicOpen a`. -/
theorem exists_eq_basicOpen_of_isOpen_isCompact {W : Set (HeytingSpectrum L)}
    (hWo : IsOpen W) (hWc : IsCompact W) :
    ∃ a : L, W = basicOpen a := by
  have hCover : W ⊆ ⋃ (b : { b : L // basicOpen b ⊆ W }), basicOpen b.1 := by
    intro F hFW
    obtain ⟨_, ⟨b, rfl⟩, hbF, hbSub⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hWo F hFW
    exact Set.mem_iUnion.mpr ⟨⟨b, hbSub⟩, hbF⟩
  obtain ⟨t, ht⟩ := hWc.elim_finite_subcover (fun b : { b : L // basicOpen b ⊆ W } ↦ basicOpen b.1)
    (fun b ↦ isOpen_basicOpen b.1) hCover
  refine ⟨t.sup (fun b ↦ b.1), ?_⟩
  ext F
  constructor
  · intro hFW
    obtain ⟨b, hbt, hbF⟩ := Set.mem_iUnion₂.mp (ht hFW)
    exact F.upward_closed hbF (Finset.le_sup (f := fun b : { b : L // basicOpen b ⊆ W } ↦ b.1) hbt)
  · intro hSupF
    classical
    have hEx : ∃ b ∈ t, b.1 ∈ F := by
      clear ht
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sup_empty] at hSupF
        exact (F.not_bot_mem hSupF).elim
      | @insert b t' hbNot ih =>
        rw [Finset.sup_insert] at hSupF
        rcases F.sup_mem hSupF with hbF | htF
        · exact ⟨b, Finset.mem_insert_self b t', hbF⟩
        · obtain ⟨c, hc, hcF⟩ := ih htF
          exact ⟨c, Finset.mem_insert_of_mem hc, hcF⟩
    obtain ⟨b, _, hbF⟩ := hEx
    exact b.2 hbF

/-- Heyting implication computes `interior (basicOpen a ∪ (basicOpen b)ᶜ) = basicOpen (b ⇨ a)`. -/
theorem interior_basicOpen_union_compl (a b : L) :
    interior (basicOpen a ∪ (basicOpen b)ᶜ) = basicOpen (b ⇨ a) := by
  apply Set.Subset.antisymm
  · intro F hF
    obtain ⟨_, ⟨c, rfl⟩, hcF, hcSub⟩ :=
      isTopologicalBasis_basicOpen.isOpen_iff.mp isOpen_interior F hF
    have hLe : c ⊓ b ≤ a := by
      rw [← basicOpen_subset_iff]
      intro G hG
      rw [← basicOpen_inter] at hG
      rcases interior_subset (hcSub hG.1) with hGa | hNotGb
      · exact hGa
      · exact (hNotGb hG.2).elim
    exact F.upward_closed hcF (le_himp_iff.mpr hLe)
  · refine interior_maximal (fun F hF ↦ ?_) (isOpen_basicOpen (b ⇨ a))
    by_cases hbF : b ∈ F
    · exact Or.inl (F.upward_closed (F.inf_mem hF hbF) himp_inf_le)
    · exact Or.inr hbF

/-- **HTT Remark 7.2.4.1 (part 2).** The prime-filter spectrum `HeytingSpectrum L` of any Heyting
algebra `L` is a Heyting space. -/
instance isHeytingSpace_heytingSpectrum : IsHeytingSpace (HeytingSpectrum L) where
  isTopologicalBasis_compactOpen := by
    have hEq : { U : Set (HeytingSpectrum L) | IsOpen U ∧ IsCompact U } =
        Set.range (basicOpen (L := L)) := by
      ext U
      constructor
      · rintro ⟨hUo, hUc⟩
        obtain ⟨a, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hUo hUc
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨isOpen_basicOpen a, isCompact_basicOpen a⟩
    rw [hEq]
    exact isTopologicalBasis_basicOpen
  compactSpace := ⟨by rw [← basicOpen_top]; exact isCompact_basicOpen (⊤ : L)⟩
  isCompact_inter_of_isOpen U V hUo hUc hVo hVc := by
    obtain ⟨a, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hUo hUc
    obtain ⟨b, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hVo hVc
    rw [basicOpen_inter]
    exact isCompact_basicOpen (a ⊓ b)
  isCompact_interior_union_compl U V hUo hUc hVo hVc := by
    obtain ⟨a, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hUo hUc
    obtain ⟨b, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hVo hVc
    rw [interior_basicOpen_union_compl]
    exact isCompact_basicOpen (b ⇨ a)

/-- `HeytingSpectrum L` is always a `T0Space`. -/
instance : T0Space (HeytingSpectrum L) where
  t0 F G h := by
    rw [inseparable_iff_forall_isOpen] at h
    ext a
    exact h (basicOpen a) (isOpen_basicOpen a)

/-- `HeytingSpectrum L` is always `QuasiSober`. -/
instance : QuasiSober (HeytingSpectrum L) where
  sober {Z} hIrr hClosed := by
    let F : HeytingSpectrum L :=
      { carrier := { a | (Z ∩ basicOpen a).Nonempty }
        top_mem' := by simp [basicOpen_top, hIrr.nonempty]
        not_bot_mem' := by simp [basicOpen_bot]
        upward_closed' := fun a b ⟨G, hGZ, hGa⟩ hab ↦ ⟨G, hGZ, G.upward_closed hGa hab⟩
        inf_mem' := fun a b ha hb ↦ by
          change (Z ∩ basicOpen (a ⊓ b)).Nonempty
          rw [← basicOpen_inter]
          exact hIrr.isPreirreducible (basicOpen a) (basicOpen b)
            (isOpen_basicOpen a) (isOpen_basicOpen b) ha hb
        sup_mem' := fun a b ⟨G, hGZ, hGab⟩ ↦ by
          rcases G.sup_mem hGab with hGa | hGb
          · exact Or.inl ⟨G, hGZ, hGa⟩
          · exact Or.inr ⟨G, hGZ, hGb⟩ }
    refine ⟨F, ?_⟩
    show closure {F} = Z
    apply Set.Subset.antisymm
    · rw [hClosed.closure_subset_iff, Set.singleton_subset_iff]
      by_contra hFZ
      obtain ⟨_, ⟨a, rfl⟩, hFa, hSub⟩ :=
        isTopologicalBasis_basicOpen.isOpen_iff.mp hClosed.isOpen_compl F hFZ
      obtain ⟨G, hGZ, hGa⟩ := hFa
      exact hSub hGa hGZ
    · intro G hGZ
      rw [mem_closure_iff]
      intro U hUo hGU
      obtain ⟨_, ⟨a, rfl⟩, hGa, haSub⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hUo G hGU
      exact ⟨F, haSub ⟨G, hGZ, hGa⟩, rfl⟩

/-- **HTT Remark 7.2.4.1 (algebraic recovery).** The Heyting algebra of compact opens of
`HeytingSpectrum L` is order-isomorphic (hence Heyting-algebra isomorphic) to `L`. -/
@[expose]
def compactOpensOrderIso (L : Type u) [HeytingAlgebra L] :
    L ≃o CompactOpens (HeytingSpectrum L) where
  toFun a := ⟨basicOpen a, isOpen_basicOpen a, isCompact_basicOpen a⟩
  invFun W := (exists_eq_basicOpen_of_isOpen_isCompact W.isOpen W.isCompact).choose
  left_inv a := basicOpen_injective
    (exists_eq_basicOpen_of_isOpen_isCompact (isOpen_basicOpen a) (isCompact_basicOpen a)).choose_spec.symm
  right_inv W := CompactOpens.ext
    (exists_eq_basicOpen_of_isOpen_isCompact W.isOpen W.isCompact).choose_spec.symm
  map_rel_iff' := fun {a b} ↦ basicOpen_subset_iff a b

/-- The neighborhood prime filter of a point `x` in a Heyting space `X`. -/
@[expose]
def nhdsFilter {X : Type u} [TopologicalSpace X] [IsHeytingSpace X] (x : X) :
    HeytingSpectrum (CompactOpens X) where
  carrier := { U | x ∈ U }
  top_mem' := trivial
  not_bot_mem' := Set.notMem_empty x
  upward_closed' _ _ hx hle := hle hx
  inf_mem' _ _ ha hb := ⟨ha, hb⟩
  sup_mem' _ _ hab := hab

/-- **HTT Remark 7.2.4.1 (spatial recovery).** Every sober (`QuasiSober` and `T0Space`) Heyting
space `X` is homeomorphic to the prime-filter spectrum `HeytingSpectrum (CompactOpens X)`. -/
@[expose]
def soberHeytingHomeoSpectrum (X : Type u) [TopologicalSpace X]
    [hX : IsHeytingSpace X] [QuasiSober X] [T0Space X] :
    X ≃ₜ HeytingSpectrum (CompactOpens X) := by
  have hCont : Continuous (nhdsFilter (X := X)) := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, rfl⟩
    exact U.isOpen
  have hInj : Function.Injective (nhdsFilter (X := X)) := by
    intro x y hxy
    apply T0Space.t0
    rw [inseparable_iff_forall_isOpen]
    intro W hWo
    constructor
    · intro hxW
      obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUW⟩ := hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hWo x hxW
      have hyU : y ∈ (⟨U, hUo, hUc⟩ : CompactOpens X) := by
        change (⟨U, hUo, hUc⟩ : CompactOpens X) ∈ nhdsFilter y
        rw [← hxy]
        exact hxU
      exact hUW hyU
    · intro hyW
      obtain ⟨U, ⟨hUo, hUc⟩, hyU, hUW⟩ := hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hWo y hyW
      have hxU : x ∈ (⟨U, hUo, hUc⟩ : CompactOpens X) := by
        change (⟨U, hUo, hUc⟩ : CompactOpens X) ∈ nhdsFilter x
        rw [hxy]
        exact hyU
      exact hUW hxU
  have hSurj : Function.Surjective (nhdsFilter (X := X)) := by
    intro F
    let W : Set X := ⋃ (U : CompactOpens X) (_ : U ∉ F), (U : Set X)
    have hWo : IsOpen W := isOpen_iUnion fun (U : CompactOpens X) ↦ isOpen_iUnion fun _ ↦ U.isOpen
    let Z : Set X := Wᶜ
    have hZClosed : IsClosed Z := hWo.isClosed_compl
    have hDisj (U : CompactOpens X) (hUF : U ∈ F) : (Z ∩ (U : Set X)).Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hSub : (U : Set X) ⊆ W := fun x hxU ↦ by
        by_contra hxW
        have : x ∈ Z ∩ (U : Set X) := ⟨hxW, hxU⟩
        rw [hEmpty] at this
        exact this
      obtain ⟨t, ht⟩ := U.isCompact.elim_finite_subcover
        (fun V : { V : CompactOpens X // V ∉ F } ↦ (V.1 : Set X))
        (fun V ↦ V.1.isOpen) (by simpa only [Set.iUnion_subtype] using hSub)
      have hLe : U ≤ t.sup (fun V ↦ V.1) := fun x hxU ↦ by
        obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (ht hxU)
        exact Finset.le_sup (f := fun V : { V : CompactOpens X // V ∉ F } ↦ V.1) hVt hxV
      have hSupF : t.sup (fun V ↦ V.1) ∈ F := F.upward_closed hUF hLe
      classical
      have hEx : ∃ V ∈ t, V.1 ∈ F := by
        clear ht hLe
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sup_empty] at hSupF
          exact (F.not_bot_mem hSupF).elim
        | @insert V t' _ ih =>
          rw [Finset.sup_insert] at hSupF
          rcases F.sup_mem hSupF with hVF | htF
          · exact ⟨V, Finset.mem_insert_self V t', hVF⟩
          · obtain ⟨V', hV', hV'F⟩ := ih htF
            exact ⟨V', Finset.mem_insert_of_mem hV', hV'F⟩
      obtain ⟨V, _, hVF⟩ := hEx
      exact V.2 hVF
    have hZNonempty : Z.Nonempty := by
      obtain ⟨x, hxZ, _⟩ := hDisj ⊤ F.top_mem
      exact ⟨x, hxZ⟩
    have hZIrr : IsIrreducible Z := by
      refine ⟨hZNonempty, fun O₁ O₂ hO₁ hO₂ ⟨x₁, hx₁Z, hx₁O₁⟩ ⟨x₂, hx₂Z, hx₂O₂⟩ ↦ ?_⟩
      obtain ⟨U₁, ⟨hU₁o, hU₁c⟩, hx₁U₁, hU₁Sub⟩ :=
        hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hO₁ x₁ hx₁O₁
      obtain ⟨U₂, ⟨hU₂o, hU₂c⟩, hx₂U₂, hU₂Sub⟩ :=
        hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hO₂ x₂ hx₂O₂
      have hU₁F : (⟨U₁, hU₁o, hU₁c⟩ : CompactOpens X) ∈ F := by
        by_contra hNot
        exact hx₁Z (Set.mem_iUnion₂.mpr ⟨⟨U₁, hU₁o, hU₁c⟩, hNot, hx₁U₁⟩)
      have hU₂F : (⟨U₂, hU₂o, hU₂c⟩ : CompactOpens X) ∈ F := by
        by_contra hNot
        exact hx₂Z (Set.mem_iUnion₂.mpr ⟨⟨U₂, hU₂o, hU₂c⟩, hNot, hx₂U₂⟩)
      obtain ⟨x, hxZ, hxU₁, hxU₂⟩ := hDisj ((⟨U₁, hU₁o, hU₁c⟩ : CompactOpens X) ⊓ ⟨U₂, hU₂o, hU₂c⟩)
        (F.inf_mem hU₁F hU₂F)
      exact ⟨x, hxZ, hU₁Sub hxU₁, hU₂Sub hxU₂⟩
    obtain ⟨x, hxGen⟩ := QuasiSober.sober hZIrr hZClosed
    refine ⟨x, ext fun U ↦ ?_⟩
    change x ∈ (U : Set X) ↔ U ∈ F
    rw [hxGen.mem_open_set_iff U.isOpen]
    constructor
    · rintro ⟨y, hyZ, hyU⟩
      by_contra hNot
      exact hyZ (Set.mem_iUnion₂.mpr ⟨U, hNot, hyU⟩)
    · exact hDisj U
  let eEquiv := Equiv.ofBijective (nhdsFilter (X := X)) ⟨hInj, hSurj⟩
  have hOpen : IsOpenMap eEquiv := by
    intro O hO
    rw [isTopologicalBasis_basicOpen.isOpen_iff]
    rintro F ⟨x, hxO, rfl⟩
    obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUO⟩ := hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hO x hxO
    refine ⟨basicOpen ⟨U, hUo, hUc⟩, ⟨⟨U, hUo, hUc⟩, rfl⟩, hxU, ?_⟩
    intro G hGU
    obtain ⟨y, rfl⟩ := hSurj G
    exact ⟨y, hUO hGU, rfl⟩
  exact
    { toEquiv := eEquiv
      continuous_toFun := hCont
      continuous_invFun := by
        rw [continuous_def]
        intro O hO
        have hPre : eEquiv.symm ⁻¹' O = eEquiv '' O := by ext F; simp [Set.mem_preimage]
        change IsOpen (eEquiv.symm ⁻¹' O)
        rw [hPre]
        exact hOpen O hO }

end HeytingSpectrum

/-! ### Section 2: Noetherian spaces and subspaces of Heyting spaces (HTT Remarks 7.2.4.2–7.2.4.3) -/

/-- **HTT Remark 7.2.4.2.** Every Noetherian topological space is a Heyting space (since every
subset, in particular every open subset, is compact). -/
instance (priority := low) IsHeytingSpace.of_noetherianSpace (X : Type u) [TopologicalSpace X]
    [NoetherianSpace X] : IsHeytingSpace X where
  isTopologicalBasis_compactOpen :=
    isTopologicalBasis_opens.of_isOpen_of_subset (fun _ h ↦ h.1)
      (fun U hU ↦ ⟨hU, NoetherianSpace.isCompact U⟩)
  compactSpace := inferInstance
  isCompact_inter_of_isOpen _ _ _ _ _ _ := NoetherianSpace.isCompact _
  isCompact_interior_union_compl _ _ _ _ _ _ := NoetherianSpace.isCompact _

/-- **HTT Remark 7.2.4.3 (compact open subspace).** Every compact open subspace `U` of a Heyting
space `X` is a Heyting space. -/
theorem IsHeytingSpace.of_compactOpen {X : Type u} [TopologicalSpace X] [hX : IsHeytingSpace X]
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) :
    IsHeytingSpace U where
  isTopologicalBasis_compactOpen :=
    (hUo.isOpenEmbedding_subtypeVal.prespectralSpace).isTopologicalBasis
  compactSpace := isCompact_iff_compactSpace.mp hUc
  isCompact_inter_of_isOpen A B hAo hAc hBo hBc := by
    have hA' : IsOpen ((↑) '' A : Set X) ∧ IsCompact ((↑) '' A : Set X) :=
      ⟨hUo.isOpenEmbedding_subtypeVal.isOpenMap A hAo, hAc.image continuous_subtype_val⟩
    have hB' : IsOpen ((↑) '' B : Set X) ∧ IsCompact ((↑) '' B : Set X) :=
      ⟨hUo.isOpenEmbedding_subtypeVal.isOpenMap B hBo, hBc.image continuous_subtype_val⟩
    have hInt := hX.isCompact_inter_of_isOpen hA'.1 hA'.2 hB'.1 hB'.2
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    rwa [Set.image_inter Subtype.val_injective]
  isCompact_interior_union_compl A B hAo hAc hBo hBc := by
    have hA' : IsOpen ((↑) '' A : Set X) ∧ IsCompact ((↑) '' A : Set X) :=
      ⟨hUo.isOpenEmbedding_subtypeVal.isOpenMap A hAo, hAc.image continuous_subtype_val⟩
    have hB' : IsOpen ((↑) '' B : Set X) ∧ IsCompact ((↑) '' B : Set X) :=
      ⟨hUo.isOpenEmbedding_subtypeVal.isOpenMap B hBo, hBc.image continuous_subtype_val⟩
    have hH := hX.isCompact_interior_union_compl hA'.1 hA'.2 hB'.1 hB'.2
    have hInt := hX.isCompact_inter_of_isOpen isOpen_interior hH hUo hUc
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : ((↑) '' interior (A ∪ Bᶜ) : Set X) = interior (((↑) '' A : Set X) ∪ ((↑) '' B)ᶜ) ∩ U := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, x.2⟩
        have hOpenImg : IsOpen ((↑) '' interior (A ∪ Bᶜ) : Set X) :=
          hUo.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
        refine interior_maximal (fun y hy ↦ ?_) hOpenImg ⟨x, hx, rfl⟩
        rcases hy with ⟨z, hz, rfl⟩
        rcases interior_subset hz with hzA | hzNotB
        · exact Or.inl ⟨z, hzA, rfl⟩
        · exact Or.inr fun ⟨w, hwB, hwz⟩ ↦ hzNotB (Subtype.ext hwz ▸ hwB)
      · rintro x ⟨hxInt, hxU⟩
        refine ⟨⟨x, hxU⟩, ?_, rfl⟩
        let W : Set U := (↑) ⁻¹' interior (((↑) '' A : Set X) ∪ ((↑) '' B)ᶜ)
        have hWo : IsOpen W := isOpen_interior.preimage continuous_subtype_val
        refine interior_maximal (fun z hzW ↦ ?_) hWo hxInt
        rcases interior_subset hzW with ⟨w, hwA, hwz⟩ | hNotB
        · exact Or.inl (Subtype.ext hwz ▸ hwA)
        · exact Or.inr fun hzB ↦ hNotB ⟨z, hzB, rfl⟩
    rw [hEq]
    exact hInt

/-- Helper: every compact open subset `W` of a subspace `K` of a Heyting space `X` lifts to
a compact open subset `W'` of `X` with `(↑) ⁻¹' W' = W`. -/
theorem exists_compactOpen_preimage_eq {X : Type u} [TopologicalSpace X]
    [hX : IsHeytingSpace X] {K : Set X}
    {W : Set K} (hWo : IsOpen W) (hWc : IsCompact W) :
    ∃ W' : Set X, IsOpen W' ∧ IsCompact W' ∧ (↑) ⁻¹' W' = W := by
  rw [isOpen_induced_iff] at hWo
  obtain ⟨V, hVo, hVW⟩ := hWo
  have hCover : ((↑) '' W : Set X) ⊆ ⋃ (B : { B : CompactOpens X // (B : Set X) ⊆ V }), (B.1 : Set X) := by
    rintro _ ⟨x, hxW, rfl⟩
    have hxV : (x : X) ∈ V := by rw [← hVW] at hxW; exact hxW
    obtain ⟨B, ⟨hBo, hBc⟩, hxB, hBV⟩ := hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hVo x hxV
    exact Set.mem_iUnion.mpr ⟨⟨⟨B, hBo, hBc⟩, hBV⟩, hxB⟩
  obtain ⟨t, ht⟩ := (hWc.image continuous_subtype_val).elim_finite_subcover
    (fun B : { B : CompactOpens X // (B : Set X) ⊆ V } ↦ (B.1 : Set X))
    (fun B ↦ B.1.isOpen) hCover
  refine ⟨⋃ B ∈ t, (B.1 : Set X), isOpen_biUnion fun B _ ↦ B.1.isOpen,
    t.isCompact_biUnion fun B _ ↦ B.1.isCompact, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨B, _, hxB⟩
    rw [← hVW]
    exact B.2 hxB
  · intro hxW
    exact Set.mem_iUnion₂.mp (ht ⟨x, hxW, rfl⟩)

/-- **HTT Remark 7.2.4.3 (cocompact closed subspace).** Every cocompact closed subspace `K` of a
Heyting space `X` is a Heyting space. -/
theorem IsHeytingSpace.of_cocompactClosed {X : Type u} [TopologicalSpace X] [hX : IsHeytingSpace X]
    {K : Set X} (hK : IsCocompactClosed K) :
    IsHeytingSpace K where
  isTopologicalBasis_compactOpen :=
    (PrespectralSpace.of_isClosedEmbedding _ hK.isClosed.isClosedEmbedding_subtypeVal).isTopologicalBasis
  compactSpace := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  isCompact_inter_of_isOpen A B hAo hAc hBo hBc := by
    obtain ⟨A', hA'o, hA'c, rfl⟩ := exists_compactOpen_preimage_eq hAo hAc
    obtain ⟨B', hB'o, hB'c, rfl⟩ := exists_compactOpen_preimage_eq hBo hBc
    have hInt := hX.isCompact_inter_of_isOpen hA'o hA'c hB'o hB'c
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : ((↑) '' ((↑) ⁻¹' A' ∩ (↑) ⁻¹' B' : Set K) : Set X) = (A' ∩ B') ∩ K := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Subtype.exists,
        exists_and_right, exists_eq_right]
      tauto
    rw [hEq]
    exact hInt.inter_right hK.isClosed
  isCompact_interior_union_compl A B hAo hAc hBo hBc := by
    obtain ⟨A', hA'o, hA'c, rfl⟩ := exists_compactOpen_preimage_eq hAo hAc
    obtain ⟨B', hB'o, hB'c, rfl⟩ := exists_compactOpen_preimage_eq hBo hBc
    have hA''o : IsOpen (A' ∪ Kᶜ) := hA'o.union hK.1
    have hA''c : IsCompact (A' ∪ Kᶜ) := hA'c.union hK.2
    have hH := hX.isCompact_interior_union_compl hA''o hA''c hB'o hB'c
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : ((↑) '' interior (((↑) ⁻¹' A' : Set K) ∪ ((↑) ⁻¹' B')ᶜ) : Set X) =
        interior ((A' ∪ Kᶜ) ∪ B'ᶜ) ∩ K := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, x.2⟩
        have hOpenSub : IsOpen (interior (((↑) ⁻¹' A' : Set K) ∪ ((↑) ⁻¹' B')ᶜ)) := isOpen_interior
        rw [isOpen_induced_iff] at hOpenSub
        obtain ⟨W, hWo, hW⟩ := hOpenSub
        have hWOpen : IsOpen (W ∪ Kᶜ) := hWo.union hK.1
        refine interior_maximal (fun y hy ↦ ?_) hWOpen (Or.inl (hW.symm.subset hx))
        rcases hy with hyW | hyNotK
        · by_cases hyK : y ∈ K
          · have hyMem : (⟨y, hyK⟩ : K) ∈ ((↑) ⁻¹' A' : Set K) ∪ ((↑) ⁻¹' B')ᶜ :=
              interior_subset (hW.subset hyW)
            rcases hyMem with hyA | hyNotB
            · exact Or.inl (Or.inl hyA)
            · exact Or.inr hyNotB
          · exact Or.inl (Or.inr hyK)
        · exact Or.inl (Or.inr hyNotK)
      · rintro x ⟨hxInt, hxK⟩
        refine ⟨⟨x, hxK⟩, ?_, rfl⟩
        let W : Set K := (↑) ⁻¹' interior ((A' ∪ Kᶜ) ∪ B'ᶜ)
        refine interior_maximal (fun z hzW ↦ ?_) (isOpen_interior.preimage continuous_subtype_val) hxInt
        rcases interior_subset hzW with (hzA | hzNotK) | hzNotB
        · exact Or.inl hzA
        · exact (hzNotK z.2).elim
        · exact Or.inr hzNotB
    rw [hEq]
    exact hH.inter_right hK.isClosed

/-- In any Heyting space `X`, the boundary `frontier U` of any compact open subset `U ⊆ X` is
cocompact closed (hence itself a Heyting space). -/
theorem isCocompactClosed_frontier_of_isOpen_isCompact {X : Type u} [TopologicalSpace X]
    [hX : IsHeytingSpace X] {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) :
    IsCocompactClosed (frontier U) := by
  have hCompl : (frontier U)ᶜ = U ∪ interior Uᶜ := by
    rw [frontier, hUo.interior_eq, Set.sdiff_eq, Set.compl_inter, compl_compl,
      ← interior_compl, Set.union_comm]
  rw [IsCocompactClosed, hCompl]
  have hIntC : IsCompact (interior Uᶜ) := by
    have h := hX.isCompact_interior_union_compl isOpen_empty isCompact_empty hUo hUc
    simpa only [Set.empty_union] using h
  exact ⟨hUo.union isOpen_interior, hUc.union hIntC⟩

/-- The boundary `frontier U` of any compact open subset `U` of a Heyting space `X` is a Heyting
space. -/
theorem IsHeytingSpace.of_frontier_compactOpen {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) :
    IsHeytingSpace (frontier U) :=
  IsHeytingSpace.of_cocompactClosed (isCocompactClosed_frontier_of_isOpen_isCompact hUo hUc)

/-! ### Section 3: Heyting dimension and Remark 7.2.4.4 -/

/-- **HTT §7.2.4 (recursive ordinal Heyting dimension).**
A topological space `X` has Heyting dimension `≤ α` (for `α : WithBot Ordinal.{u}`):
- for `α = ⊥` (representing `< 0`), iff `X` is empty (`IsEmpty X`);
- for `α = ↑β` (`β : Ordinal.{u}`), iff for every compact open subset `U ⊆ X`, its boundary
  `frontier U` has Heyting dimension `≤ γ` for some `γ < ↑β`. -/
@[expose]
def HasHeytingDimLE (X : Type u) [TopologicalSpace X] (α : WithBot Ordinal.{u}) : Prop :=
  WellFounded.fix (r := (· < · : WithBot Ordinal.{u} → WithBot Ordinal.{u} → Prop))
    wellFounded_lt
    (fun α ih ↦ fun (Y : Type u) (_ : TopologicalSpace Y) ↦
      match α with
      | ⊥ => IsEmpty Y
      | (β : Ordinal.{u}) =>
          ∀ U : Set Y, IsOpen U → IsCompact U →
            ∃ γ : WithBot Ordinal.{u}, ∃ hγ : γ < (β : WithBot Ordinal.{u}),
              ih γ hγ (frontier U) inferInstance)
    α X inferInstance

theorem hasHeytingDimLE_bot_iff (X : Type u) [TopologicalSpace X] :
    HasHeytingDimLE X ⊥ ↔ IsEmpty X := by
  unfold HasHeytingDimLE
  rw [WellFounded.fix_eq]

theorem hasHeytingDimLE_coe_iff (X : Type u) [TopologicalSpace X] (β : Ordinal.{u}) :
    HasHeytingDimLE X (β : WithBot Ordinal.{u}) ↔
      ∀ U : Set X, IsOpen U → IsCompact U →
        ∃ γ : WithBot Ordinal.{u}, γ < (β : WithBot Ordinal.{u}) ∧
          HasHeytingDimLE (frontier U) γ := by
  unfold HasHeytingDimLE
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

/-- Heyting dimension `≤ 0` means every compact open subset has empty boundary (i.e., is clopen). -/
theorem hasHeytingDimLE_zero_iff (X : Type u) [TopologicalSpace X] :
    HasHeytingDimLE X ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) ↔
      ∀ U : Set X, IsOpen U → IsCompact U → IsClopen U := by
  rw [hasHeytingDimLE_coe_iff]
  constructor
  · intro h U hUo hUc
    obtain ⟨γ, hγ, hDim⟩ := h U hUo hUc
    have hBot : γ = ⊥ := by
      cases γ with
      | bot => rfl
      | coe δ =>
        exact absurd (WithBot.coe_lt_coe.mp hγ) (not_lt.mpr zero_le)
    subst hBot
    rw [hasHeytingDimLE_bot_iff, Set.isEmpty_coe_sort] at hDim
    refine ⟨?_, hUo⟩
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro x hx
    by_contra hxU
    have hxFr : x ∈ frontier U := ⟨hx, by rwa [hUo.interior_eq]⟩
    rw [hDim] at hxFr
    exact hxFr
  · intro h U hUo hUc
    refine ⟨⊥, WithBot.bot_lt_coe 0, ?_⟩
    rw [hasHeytingDimLE_bot_iff, Set.isEmpty_coe_sort]
    exact (h U hUo hUc).frontier_eq

/-- Monotonicity of `HasHeytingDimLE` in the ordinal bound `α`. -/
theorem HasHeytingDimLE.mono {X : Type u} [TopologicalSpace X] {α α' : WithBot Ordinal.{u}}
    (h : HasHeytingDimLE X α) (hle : α ≤ α') :
    HasHeytingDimLE X α' := by
  cases α with
  | bot =>
    rw [hasHeytingDimLE_bot_iff] at h
    cases α' with
    | bot => rwa [hasHeytingDimLE_bot_iff]
    | coe β =>
      rw [hasHeytingDimLE_coe_iff]
      intro U _ _
      refine ⟨⊥, WithBot.bot_lt_coe β, ?_⟩
      rw [hasHeytingDimLE_bot_iff]
      exact ⟨fun x ↦ h.false x.1⟩
  | coe β =>
    cases α' with
    | bot => exact absurd hle (not_le.mpr (WithBot.bot_lt_coe β))
    | coe β' =>
      rw [hasHeytingDimLE_coe_iff] at h ⊢
      intro U hUo hUc
      obtain ⟨γ, hγ, hDim⟩ := h U hUo hUc
      exact ⟨γ, lt_of_lt_of_le hγ hle, hDim⟩

/-- Any empty space has Heyting dimension `≤ α` for every `α`. -/
theorem hasHeytingDimLE_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X]
    (α : WithBot Ordinal.{u}) : HasHeytingDimLE X α :=
  ((hasHeytingDimLE_bot_iff X).2 inferInstance).mono bot_le

/-- Invariance of `HasHeytingDimLE` under homeomorphism (in the same universe `u`). -/
theorem HasHeytingDimLE.of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {α : WithBot Ordinal.{u}} (hX : HasHeytingDimLE X α) (e : X ≃ₜ Y) :
    HasHeytingDimLE Y α := by
  induction α using WellFoundedLT.induction generalizing X Y with
  | ind α ih =>
    cases α with
    | bot =>
      rw [hasHeytingDimLE_bot_iff] at hX ⊢
      exact ⟨fun y ↦ hX.false (e.symm y)⟩
    | coe β =>
      rw [hasHeytingDimLE_coe_iff] at hX ⊢
      intro U hUo hUc
      have hPreO : IsOpen (e ⁻¹' U) := hUo.preimage e.continuous
      have hPreC : IsCompact (e ⁻¹' U) := by
        have hEq : e ⁻¹' U = e.symm '' U := by
          ext x
          exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [Set.mem_preimage, ← hyx, e.apply_symm_apply]; exact hy⟩
        rw [hEq]; exact hUc.image e.symm.continuous
      obtain ⟨γ, hγ, hDim⟩ := hX (e ⁻¹' U) hPreO hPreC
      have hFr : frontier (e ⁻¹' U) = e ⁻¹' frontier U := e.preimage_frontier U |>.symm
      let eFr : frontier (e ⁻¹' U) ≃ₜ frontier U :=
        { toFun := fun x ↦ ⟨e x.1, hFr.subset x.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            rw [hFr]; change e (e.symm y.1) ∈ frontier U; rw [e.apply_symm_apply]; exact y.2⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
          continuous_toFun := by
            rw [continuous_induced_rng]
            exact e.continuous.comp continuous_subtype_val
          continuous_invFun := by
            rw [continuous_induced_rng]
            exact e.symm.continuous.comp continuous_subtype_val }
      exact ⟨γ, hγ, ih γ hγ hDim eFr⟩

open Classical in
/-- The ordinal Heyting dimension `heytingDim X : WithTop (WithBot Ordinal.{u})`, defined as the
minimum `α : WithBot Ordinal.{u}` such that `HasHeytingDimLE X α` (or `⊤` if none exists). -/
@[expose]
def heytingDim (X : Type u) [TopologicalSpace X] : WithTop (WithBot Ordinal.{u}) :=
  if h : ({ α : WithBot Ordinal.{u} | HasHeytingDimLE X α }).Nonempty then
    (WellFounded.min (wellFounded_lt (α := WithBot Ordinal.{u}))
      { α : WithBot Ordinal.{u} | HasHeytingDimLE X α } h : WithBot Ordinal.{u})
  else
    ⊤

theorem heytingDim_le_iff (X : Type u) [TopologicalSpace X] (α : WithBot Ordinal.{u}) :
    heytingDim X ≤ (α : WithTop (WithBot Ordinal.{u})) ↔ HasHeytingDimLE X α := by
  unfold heytingDim
  split_ifs with h
  · constructor
    · intro hLe
      have hMin : HasHeytingDimLE X (WellFounded.min (wellFounded_lt (α := WithBot Ordinal.{u}))
          { α : WithBot Ordinal.{u} | HasHeytingDimLE X α } h) :=
        WellFounded.min_mem (wellFounded_lt (α := WithBot Ordinal.{u}))
          { α : WithBot Ordinal.{u} | HasHeytingDimLE X α } h
      exact hMin.mono (WithTop.coe_le_coe.mp hLe)
    · intro hDim
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (WellFounded.not_lt_min
        (wellFounded_lt (α := WithBot Ordinal.{u}))
        { α : WithBot Ordinal.{u} | HasHeytingDimLE X α } hDim))
  · constructor
    · intro hLe
      exact (not_le.mpr (WithTop.coe_lt_top α) hLe).elim
    · intro hDim
      exact (h ⟨α, hDim⟩).elim

/-- **HTT Remark 7.2.4.4 (Hausdorff characterization).** A `T0Space` Heyting space `X` has Heyting
dimension `≤ 0` if and only if `X` is Hausdorff (`T2Space X`). (The `T0Space` assumption is
necessary for `→`, as shown by the 2-point indiscrete space.) -/
theorem hasHeytingDimLE_zero_iff_t2Space (X : Type u) [TopologicalSpace X]
    [hX : IsHeytingSpace X] [T0Space X] :
    HasHeytingDimLE X ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) ↔ T2Space X := by
  rw [hasHeytingDimLE_zero_iff]
  constructor
  · intro hClopen
    refine ⟨fun x y hxy ↦ ?_⟩
    have hNotInsep : ¬ Inseparable x y := fun h ↦ hxy (T0Space.t0 h)
    rw [inseparable_iff_forall_isOpen] at hNotInsep
    push Not at hNotInsep
    obtain ⟨W, hWo, hDiff⟩ := hNotInsep
    rcases hDiff with ⟨hxW, hyW⟩ | ⟨hxW, hyW⟩
    · obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUW⟩ := hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hWo x hxW
      have hUCl := hClopen U hUo hUc
      exact ⟨U, Uᶜ, hUo, hUCl.isClosed.isOpen_compl, hxU, fun hyU ↦ hyW (hUW hyU),
        disjoint_compl_right⟩
    · obtain ⟨U, ⟨hUo, hUc⟩, hyU, hUW⟩ := hX.isTopologicalBasis_compactOpen.isOpen_iff.mp hWo y hyW
      have hUCl := hClopen U hUo hUc
      exact ⟨Uᶜ, U, hUCl.isClosed.isOpen_compl, hUo, fun hxU ↦ hxW (hUW hxU), hyU,
        disjoint_compl_left⟩
  · intro hT2 U hUo hUc
    exact ⟨hUc.isClosed, hUo⟩

/-- **HTT Remark 7.2.4.4 (compact totally disconnected Hausdorff characterization).**
The `T0Space` Heyting spaces of Heyting dimension `≤ 0` are precisely the compact totally
disconnected Hausdorff spaces. -/
theorem isHeytingSpace_t0_dimZero_iff_compact_t2_totallyDisconnected (X : Type u)
    [TopologicalSpace X] :
    (IsHeytingSpace X ∧ T0Space X ∧ HasHeytingDimLE X ((0 : Ordinal.{u}) : WithBot Ordinal.{u})) ↔
      (CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X) := by
  constructor
  · rintro ⟨hHeyt, hT0, hDim0⟩
    have hT2 : T2Space X := (hasHeytingDimLE_zero_iff_t2Space X).1 hDim0
    have hTotSep : TotallySeparatedSpace X := inferInstance
    exact ⟨hHeyt.compactSpace, hT2, hTotSep.totallyDisconnectedSpace⟩
  · rintro ⟨hComp, hT2, hTD⟩
    have hZeroDim : ZeroDimensionalSpace X := inferInstance
    have hClopenCompact : ∀ U : Set X, IsOpen U ∧ IsCompact U ↔ IsClopen U := fun U ↦
      ⟨fun ⟨hUo, hUc⟩ ↦ ⟨hUc.isClosed, hUo⟩, fun hCl ↦ ⟨hCl.isOpen, hCl.isClosed.isCompact⟩⟩
    have hHeyt : IsHeytingSpace X :=
      { isTopologicalBasis_compactOpen := by
          have hEq : { U : Set X | IsOpen U ∧ IsCompact U } = { U : Set X | IsClopen U } := by
            ext U; exact hClopenCompact U
          rw [hEq]
          exact isTopologicalBasis_isClopen
        compactSpace := hComp
        isCompact_inter_of_isOpen U V _ hUc _ hVc := hUc.inter hVc
        isCompact_interior_union_compl U V hUo hUc hVo hVc := by
          have hVCl : IsClosed V := hVc.isClosed
          have hOpen : IsOpen (U ∪ Vᶜ) := hUo.union hVCl.isOpen_compl
          rw [hOpen.interior_eq]
          exact (hUc.isClosed.union hVo.isClosed_compl).isCompact }
    exact ⟨hHeyt, inferInstance, (hasHeytingDimLE_zero_iff_t2Space X).2 hT2⟩

/-- **HTT Remark 7.2.4.4 (paracompactness and covering dimension `≤ 0`).** Every compact totally
disconnected Hausdorff space is paracompact and every open cover has a pairwise-disjoint finite
clopen refinement (covering dimension `≤ 0`). -/
theorem paracompact_and_coveringDim_zero_of_compact_t2_totallyDisconnected (X : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    ParacompactSpace X ∧
      ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
        ∃ (n : ℕ) (V : Fin n → Set X) (r : Fin n → ι),
          (∀ k, IsClopen (V k)) ∧ (∀ k, V k ⊆ U (r k)) ∧ (⋃ k, V k) = Set.univ ∧
            Pairwise (fun k l ↦ Disjoint (V k) (V l)) := by
  refine ⟨inferInstance, fun ι U hUo hCover ↦ ?_⟩
  have hZeroDim : ZeroDimensionalSpace X := inferInstance
  have hEx : ∀ x : X, ∃ (i : ι) (W : Set X), IsClopen W ∧ x ∈ W ∧ W ⊆ U i := by
    intro x
    have hx : x ∈ ⋃ i, U i := by rw [hCover]; trivial
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨W, hWCl, hxW, hWU⟩ := exists_isClopen_mem_of_isOpen (hUo i) hxi
    exact ⟨i, W, hWCl, hxW, hWU⟩
  choose idx W hWCl hxW hWU using hEx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun x ↦ (hWCl x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  classical
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let W' : Fin t.card → Set X := fun k ↦ W (e k).1
  let r : Fin t.card → ι := fun k ↦ idx (e k).1
  let V : Fin t.card → Set X := fun k ↦ W' k \ ⋃ (j : Fin t.card) (_ : j < k), W' j
  refine ⟨t.card, V, r, ?_, ?_, ?_, ?_⟩
  · intro k
    have hUnionCl : IsClopen (⋃ (j : Fin t.card) (_ : j < k), W' j) :=
      ⟨isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ (hWCl (e j).1).isClosed,
       isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hWCl (e j).1).isOpen⟩
    exact (hWCl (e k).1).diff hUnionCl
  · intro k
    exact Set.sdiff_subset.trans (hWU (e k).1)
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hxMem : ∃ k : Fin t.card, x ∈ W' k := by
      obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      refine ⟨e.symm ⟨y, hyt⟩, ?_⟩
      simpa only [W', Equiv.apply_symm_apply] using hxy
    let k₀ : Fin t.card := WellFounded.min wellFounded_lt { k | x ∈ W' k } hxMem
    have hk₀Mem : x ∈ W' k₀ := WellFounded.min_mem wellFounded_lt { k | x ∈ W' k } hxMem
    refine Set.mem_iUnion.mpr ⟨k₀, hk₀Mem, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hjk hxj
    exact WellFounded.not_lt_min wellFounded_lt { k | x ∈ W' k } hxj hjk
  · intro k l hkl
    rw [Set.disjoint_left]
    intro x hxk hxl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact hxl.2 (Set.mem_iUnion₂.mpr ⟨k, hlt, hxk.1⟩)
    · exact hxk.2 (Set.mem_iUnion₂.mpr ⟨l, hgt, hxl.1⟩)

/-! ### Section 4: Hereditary and finite-union properties (HTT Proposition 7.2.4.5) -/

/-- Helper: finite supremum in `WithBot Ordinal.{u}` of elements strictly below `↑β` stays strictly
below `↑β`. -/
private theorem finset_sup_lt_coe {ι : Type*} (s : Finset ι) (f : ι → WithBot Ordinal.{u})
    {β : Ordinal.{u}} (hf : ∀ i ∈ s, f i < (β : WithBot Ordinal.{u})) :
    s.sup f < (β : WithBot Ordinal.{u}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact WithBot.bot_lt_coe β
  | @insert a t _ ih =>
    rw [Finset.sup_insert]
    exact max_lt (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **HTT Proposition 7.2.4.5 (part 1a: compact open subspaces).** If `X` is a Heyting space of
Heyting dimension `≤ α` and `U ⊆ X` is compact open, then `U` has Heyting dimension `≤ α`. -/
theorem HasHeytingDimLE.of_compactOpen {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {α : WithBot Ordinal.{u}} (hX : HasHeytingDimLE X α)
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) :
    HasHeytingDimLE U α := by
  induction α using WellFoundedLT.induction generalizing X with
  | ind α ih =>
    cases α with
    | bot =>
      rw [hasHeytingDimLE_bot_iff] at hX ⊢
      exact ⟨fun x ↦ hX.false x.1⟩
    | coe β =>
      rw [hasHeytingDimLE_coe_iff] at hX ⊢
      intro W hWo hWc
      let W' : Set X := (↑) '' W
      have hW'o : IsOpen W' := hUo.isOpenEmbedding_subtypeVal.isOpenMap W hWo
      have hW'c : IsCompact W' := hWc.image continuous_subtype_val
      obtain ⟨γ, hγ, hDimFr⟩ := hX W' hW'o hW'c
      have : IsHeytingSpace (frontier W') := IsHeytingSpace.of_frontier_compactOpen hW'o hW'c
      let V : Set (frontier W') := (↑) ⁻¹' U
      have hVo : IsOpen V := hUo.preimage continuous_subtype_val
      have hVc : IsCompact V := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hEq : ((↑) '' V : Set X) = U ∩ frontier W' := by ext x; simp [V, and_comm]
        rw [hEq]
        exact hUc.inter_right isClosed_frontier
      have hDimV : HasHeytingDimLE V γ := ih γ hγ hDimFr hVo hVc
      -- Homeomorphism `V ≃ₜ frontier W`:
      have hFrEq : ((↑) '' frontier W : Set X) = U ∩ frontier W' := by
        apply Set.Subset.antisymm
        · rintro _ ⟨x, ⟨hxCl, hxNotInt⟩, rfl⟩
          refine ⟨x.2, ?_, ?_⟩
          · rw [mem_closure_iff]
            intro O hOo hxO
            rw [mem_closure_iff] at hxCl
            obtain ⟨z, hzO, hzW⟩ := hxCl (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val) hxO
            exact ⟨z.1, hzO, ⟨z, hzW, rfl⟩⟩
          · rw [hW'o.interior_eq]
            rintro ⟨z, hzW, hzx⟩
            rw [hWo.interior_eq] at hxNotInt
            exact hxNotInt (Subtype.ext hzx ▸ hzW)
        · rintro x ⟨hxU, hxCl, hxNotInt⟩
          refine ⟨⟨x, hxU⟩, ⟨?_, ?_⟩, rfl⟩
          · rw [mem_closure_iff]
            intro O hOo hxO
            let O' : Set X := (↑) '' O
            have hO'o : IsOpen O' := hUo.isOpenEmbedding_subtypeVal.isOpenMap O hOo
            rw [mem_closure_iff] at hxCl
            obtain ⟨y, hyO', ⟨z, hzW, rfl⟩⟩ := hxCl O' hO'o ⟨⟨x, hxU⟩, hxO, rfl⟩
            rcases hyO' with ⟨w, hwO, hwz⟩
            exact ⟨z, Subtype.ext hwz ▸ hwO, hzW⟩
          · rw [hWo.interior_eq]
            intro hxW
            rw [hW'o.interior_eq] at hxNotInt
            exact hxNotInt ⟨⟨x, hxU⟩, hxW, rfl⟩
      let eFr : V ≃ₜ frontier W :=
        { toFun := fun v ↦
            ⟨⟨v.1.1, v.2⟩, by
              have hMem : v.1.1 ∈ ((↑) '' frontier W : Set X) := hFrEq ▸ ⟨v.2, v.1.2⟩
              rcases hMem with ⟨z, hz, hzv⟩
              exact (Subtype.ext hzv : z = ⟨v.1.1, v.2⟩) ▸ hz⟩
          invFun := fun w ↦
            ⟨⟨w.1.1, (hFrEq.subset ⟨w.1, w.2, rfl⟩).2⟩, w.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := by
            simp only [continuous_induced_rng, Function.comp_def]
            exact continuous_subtype_val.comp continuous_subtype_val
          continuous_invFun := by
            simp only [continuous_induced_rng, Function.comp_def]
            exact continuous_subtype_val.comp continuous_subtype_val }
      exact ⟨γ, hγ, hDimV.of_homeomorph eFr⟩

/-- **HTT Proposition 7.2.4.5 (part 1b: cocompact closed subspaces).** If `X` is a Heyting space of
Heyting dimension `≤ α` and `K ⊆ X` is cocompact closed, then `K` has Heyting dimension `≤ α`. -/
theorem HasHeytingDimLE.of_cocompactClosed {X : Type u} [TopologicalSpace X] [hX : IsHeytingSpace X]
    {α : WithBot Ordinal.{u}} (hXDim : HasHeytingDimLE X α)
    {K : Set X} (hK : IsCocompactClosed K) :
    HasHeytingDimLE K α := by
  induction α using WellFoundedLT.induction generalizing X with
  | ind α ih =>
    cases α with
    | bot =>
      rw [hasHeytingDimLE_bot_iff] at hXDim ⊢
      exact ⟨fun x ↦ hXDim.false x.1⟩
    | coe β =>
      rw [hasHeytingDimLE_coe_iff] at hXDim ⊢
      intro W hWo hWc
      obtain ⟨W', hW'o, hW'c, hW'Eq⟩ := exists_compactOpen_preimage_eq hWo hWc
      let V : Set X := W' ∪ Kᶜ
      have hVo : IsOpen V := hW'o.union hK.1
      have hVc : IsCompact V := hW'c.union hK.2
      obtain ⟨γ, hγ, hDimFr⟩ := hXDim V hVo hVc
      have : IsHeytingSpace (frontier V) := IsHeytingSpace.of_frontier_compactOpen hVo hVc
      have : IsHeytingSpace K := IsHeytingSpace.of_cocompactClosed hK
      have hFrSub : ((↑) '' frontier W : Set X) ⊆ frontier V := by
        rintro _ ⟨x, ⟨hxCl, hxNotInt⟩, rfl⟩
        rw [hWo.interior_eq] at hxNotInt
        refine ⟨?_, ?_⟩
        · rw [mem_closure_iff]
          intro O hOo hxO
          rw [mem_closure_iff] at hxCl
          obtain ⟨z, hzO, hzW⟩ := hxCl (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val) hxO
          refine ⟨z.1, hzO, Or.inl ?_⟩
          rw [← hW'Eq] at hzW
          exact hzW
        · rw [hVo.interior_eq]
          rintro (hxW' | hxNotK)
          · exact hxNotInt (hW'Eq ▸ hxW')
          · exact hxNotK x.2
      have hFrVSubK : frontier V ⊆ K := fun x ⟨_, hxNotInt⟩ ↦ by
        rw [hVo.interior_eq] at hxNotInt
        by_contra hxNotK
        exact hxNotInt (Or.inr hxNotK)
      let B₀ : Set (frontier V) := (↑) ⁻¹' ((↑) '' frontier W : Set X)
      have hB₀Closed : IsClosed B₀ := by
        have hClosedInX : IsClosed ((↑) '' frontier W : Set X) :=
          hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_frontier
        exact hClosedInX.preimage continuous_subtype_val
      have hB₀Cocomp : IsCocompactClosed B₀ := by
        refine ⟨hB₀Closed.isOpen_compl, ?_⟩
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hFrWCocomp : IsCocompactClosed (frontier W) :=
          isCocompactClosed_frontier_of_isOpen_isCompact hWo hWc
        have hEq : ((↑) '' B₀ᶜ : Set X) = ((↑) '' (frontier W)ᶜ : Set X) ∩ frontier V := by
          ext x
          constructor
          · rintro ⟨⟨x, hxV⟩, hxNotB₀, rfl⟩
            refine ⟨⟨⟨x, hFrVSubK hxV⟩, fun hxFrW ↦ hxNotB₀ ⟨⟨x, hFrVSubK hxV⟩, hxFrW, rfl⟩, rfl⟩, hxV⟩
          · rintro ⟨⟨⟨x, hxK⟩, hxNotFrW, rfl⟩, hxV⟩
            refine ⟨⟨x, hxV⟩, ?_, rfl⟩
            rintro ⟨⟨y, hyK⟩, hyFrW, hyx⟩
            have hyEq : (⟨y, hyK⟩ : K) = ⟨x, hxK⟩ := Subtype.ext hyx
            exact hxNotFrW (hyEq ▸ hyFrW)
        rw [hEq]
        exact (hFrWCocomp.2.image continuous_subtype_val).inter_right isClosed_frontier
      have hDimB₀ : HasHeytingDimLE B₀ γ := ih γ hγ hDimFr hB₀Cocomp
      let eB₀ : B₀ ≃ₜ frontier W :=
        { toFun := fun b ↦
            ⟨⟨b.1.1, hFrVSubK b.1.2⟩, by
              rcases b.2 with ⟨z, hz, hzb⟩
              exact (Subtype.ext hzb : z = ⟨b.1.1, hFrVSubK b.1.2⟩) ▸ hz⟩
          invFun := fun w ↦
            ⟨⟨w.1.1, hFrSub ⟨w.1, w.2, rfl⟩⟩, ⟨w.1, w.2, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := by
            simp only [continuous_induced_rng, Function.comp_def]
            exact continuous_subtype_val.comp continuous_subtype_val
          continuous_invFun := by
            simp only [continuous_induced_rng, Function.comp_def]
            exact continuous_subtype_val.comp continuous_subtype_val }
      exact ⟨γ, hγ, hDimB₀.of_homeomorph eB₀⟩

/-- **HTT Proposition 7.2.4.5 (part 2: finite union of compact open subspaces).** If a Heyting space
`X` is a finite union of compact open subsets `U i` each of Heyting dimension `≤ α`, then `X` has
Heyting dimension `≤ α`. -/
theorem HasHeytingDimLE.of_finite_iUnion_compactOpen {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {α : WithBot Ordinal.{u}}
    {ι : Type*} [Fintype ι] {U : ι → Set X}
    (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, IsCompact (U i))
    (hCover : (⋃ i, U i) = Set.univ)
    (hDim : ∀ i, HasHeytingDimLE (U i) α) :
    HasHeytingDimLE X α := by
  induction α using WellFoundedLT.induction generalizing X with
  | ind α ih =>
    cases α with
    | bot =>
      rw [hasHeytingDimLE_bot_iff]
      refine ⟨fun x ↦ ?_⟩
      have hx : x ∈ ⋃ i, U i := by rw [hCover]; trivial
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact ((hasHeytingDimLE_bot_iff (U i)).1 (hDim i)).false ⟨x, hxi⟩
    | coe β =>
      rw [hasHeytingDimLE_coe_iff]
      intro W hWo hWc
      have : IsHeytingSpace (frontier W) := IsHeytingSpace.of_frontier_compactOpen hWo hWc
      have hStep : ∀ i : ι, ∃ γ : WithBot Ordinal.{u}, γ < (β : WithBot Ordinal.{u}) ∧
          HasHeytingDimLE (((↑) ⁻¹' (U i) : Set (frontier W))) γ := by
        intro i
        have hDimI := (hasHeytingDimLE_coe_iff (U i) β).1 (hDim i)
        let Wi : Set (U i) := (↑) ⁻¹' W
        have hWio : IsOpen Wi := hWo.preimage continuous_subtype_val
        have hWic : IsCompact Wi := by
          rw [Topology.IsInducing.subtypeVal.isCompact_iff]
          have hEq : ((↑) '' Wi : Set X) = W ∩ U i := by ext x; simp [Wi, and_comm]
          rw [hEq]
          exact IsHeytingSpace.isCompact_inter_of_isOpen hWo hWc (hUo i) (hUc i)
        obtain ⟨γ, hγ, hFrDim⟩ := hDimI Wi hWio hWic
        -- Identify `frontier Wi ≃ₜ ((↑) ⁻¹' U i : Set (frontier W))`:
        have hFrEq : ((↑) '' frontier Wi : Set X) = frontier W ∩ U i := by
          apply Set.Subset.antisymm
          · rintro _ ⟨x, ⟨hxCl, hxNotInt⟩, rfl⟩
            refine ⟨⟨?_, ?_⟩, x.2⟩
            · rw [mem_closure_iff]
              intro O hOo hxO
              rw [mem_closure_iff] at hxCl
              obtain ⟨z, hzO, hzW⟩ := hxCl (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val) hxO
              exact ⟨z.1, hzO, hzW⟩
            · rw [hWo.interior_eq]
              intro hxW
              rw [hWio.interior_eq] at hxNotInt
              exact hxNotInt hxW
          · rintro x ⟨⟨hxCl, hxNotInt⟩, hxUi⟩
            refine ⟨⟨x, hxUi⟩, ⟨?_, ?_⟩, rfl⟩
            · rw [mem_closure_iff]
              intro O hOo hxO
              let O' : Set X := (↑) '' O
              have hO'o : IsOpen O' := (hUo i).isOpenEmbedding_subtypeVal.isOpenMap O hOo
              rw [mem_closure_iff] at hxCl
              obtain ⟨y, ⟨z, hzO, rfl⟩, hzW⟩ := hxCl O' hO'o ⟨⟨x, hxUi⟩, hxO, rfl⟩
              exact ⟨z, hzO, hzW⟩
            · rw [hWio.interior_eq]
              intro hxW
              rw [hWo.interior_eq] at hxNotInt
              exact hxNotInt hxW
        let eFr : frontier Wi ≃ₜ ((↑) ⁻¹' (U i) : Set (frontier W)) :=
          { toFun := fun w ↦ ⟨⟨w.1.1, (hFrEq.subset ⟨w.1, w.2, rfl⟩).1⟩, w.1.2⟩
            invFun := fun v ↦
              ⟨⟨v.1.1, v.2⟩, by
                rcases hFrEq.symm.subset ⟨v.1.2, v.2⟩ with ⟨z, hz, hzv⟩
                exact (Subtype.ext hzv : z = ⟨v.1.1, v.2⟩) ▸ hz⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := by
              simp only [continuous_induced_rng, Function.comp_def]
              exact continuous_subtype_val.comp continuous_subtype_val
            continuous_invFun := by
              simp only [continuous_induced_rng, Function.comp_def]
              exact continuous_subtype_val.comp continuous_subtype_val }
        exact ⟨γ, hγ, hFrDim.of_homeomorph eFr⟩
      choose γFun hγLt hγDim using hStep
      let γSup : WithBot Ordinal.{u} := Finset.univ.sup γFun
      have hγSupLt : γSup < (β : WithBot Ordinal.{u}) :=
        finset_sup_lt_coe Finset.univ γFun fun i _ ↦ hγLt i
      refine ⟨γSup, hγSupLt, ih γSup hγSupLt (U := fun i ↦ (↑) ⁻¹' (U i))
        (fun i ↦ (hUo i).preimage continuous_subtype_val)
        (fun i ↦ by
          rw [Topology.IsInducing.subtypeVal.isCompact_iff]
          have hEq : ((↑) '' ((↑) ⁻¹' (U i) : Set (frontier W)) : Set X) = U i ∩ frontier W := by
            ext x; simp [and_comm]
          rw [hEq]
          exact (hUc i).inter_right isClosed_frontier)
        (by
          ext x
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          have hx : x.1 ∈ ⋃ i, U i := by rw [hCover]; trivial
          exact Set.mem_iUnion.mp hx)
        (fun i ↦ (hγDim i).mono (Finset.le_sup (Finset.mem_univ i)))⟩

/-- **HTT Proposition 7.2.4.5 (part 3: finite union of cocompact closed subspaces).** If a Heyting
space `X` is a finite union of cocompact closed subsets `K i` each of Heyting dimension `≤ α`,
then `X` has Heyting dimension `≤ α`. -/
theorem HasHeytingDimLE.of_finite_iUnion_cocompactClosed {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {α : WithBot Ordinal.{u}}
    {ι : Type*} [Fintype ι] {K : ι → Set X}
    (hK : ∀ i, IsCocompactClosed (K i))
    (hCover : (⋃ i, K i) = Set.univ)
    (hDim : ∀ i, HasHeytingDimLE (K i) α) :
    HasHeytingDimLE X α := by
  induction α using WellFoundedLT.induction generalizing X with
  | ind α ih =>
    cases α with
    | bot =>
      rw [hasHeytingDimLE_bot_iff]
      refine ⟨fun x ↦ ?_⟩
      have hx : x ∈ ⋃ i, K i := by rw [hCover]; trivial
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact ((hasHeytingDimLE_bot_iff (K i)).1 (hDim i)).false ⟨x, hxi⟩
    | coe β =>
      rw [hasHeytingDimLE_coe_iff]
      intro U hUo hUc
      have : IsHeytingSpace (frontier U) := IsHeytingSpace.of_frontier_compactOpen hUo hUc
      let Ui (i : ι) : Set (K i) := (↑) ⁻¹' U
      have hUio (i : ι) : IsOpen (Ui i) := hUo.preimage continuous_subtype_val
      have hUic (i : ι) : IsCompact (Ui i) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hEq : ((↑) '' Ui i : Set X) = U ∩ K i := by ext x; simp [Ui, and_comm]
        rw [hEq]
        exact hUc.inter_right (hK i).isClosed
      -- `Bᵢ` as a subset of `X` and pulled back to `frontier U`:
      have hBiSub (i : ι) : ((↑) '' frontier (Ui i) : Set X) ⊆ frontier U := by
        rintro _ ⟨x, ⟨hxCl, hxNotInt⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mem_closure_iff]
          intro O hOo hxO
          rw [mem_closure_iff] at hxCl
          obtain ⟨z, hzO, hzU⟩ := hxCl (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val) hxO
          exact ⟨z.1, hzO, hzU⟩
        · rw [hUo.interior_eq]
          intro hxU
          rw [(hUio i).interior_eq] at hxNotInt
          exact hxNotInt hxU
      let Bi (i : ι) : Set (frontier U) := (↑) ⁻¹' ((↑) '' frontier (Ui i) : Set X)
      -- Lurie's key identity: `frontier U = ⋃ i, Bᵢ`:
      have hBiCover : (⋃ i, Bi i) = Set.univ := by
        ext ⟨b, hbFr⟩
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, Bi]
        by_contra hNotMem
        push Not at hNotMem
        have hNbhd : ∀ i : ι, b ∈ K i → ∃ V : Set X, IsOpen V ∧ b ∈ V ∧ Disjoint (V ∩ K i) U := by
          intro i hbi
          have hbNotFr : (⟨b, hbi⟩ : K i) ∉ frontier (Ui i) := fun h ↦ hNotMem i ⟨⟨b, hbi⟩, h, rfl⟩
          have hbNotU : b ∉ U := by
            have := hbFr.2; rwa [hUo.interior_eq] at this
          have hbNotCl : (⟨b, hbi⟩ : K i) ∉ closure (Ui i) := fun hCl ↦
            hbNotFr ⟨hCl, by rw [(hUio i).interior_eq]; exact hbNotU⟩
          rw [mem_closure_iff] at hbNotCl
          push Not at hbNotCl
          obtain ⟨O, hOo, hbO, hEmpty⟩ := hbNotCl
          rw [isOpen_induced_iff] at hOo
          obtain ⟨V, hVo, rfl⟩ := hOo
          refine ⟨V, hVo, hbO, Set.disjoint_left.mpr fun x ⟨hxV, hxK⟩ hxU ↦ ?_⟩
          have : (⟨x, hxK⟩ : K i) ∈ ((↑) ⁻¹' V : Set (K i)) ∩ Ui i := ⟨hxV, hxU⟩
          rw [hEmpty] at this
          exact this
        classical
        let S : Finset ι := Finset.univ.filter fun i ↦ b ∈ K i
        let T : Finset ι := Finset.univ.filter fun i ↦ b ∉ K i
        let V : Set X := ⋂ i : S, (hNbhd i.1 (Finset.mem_filter.mp i.2).2).choose
        have hVo : IsOpen V := isOpen_iInter_of_finite fun i : S ↦
          (hNbhd i.1 (Finset.mem_filter.mp i.2).2).choose_spec.1
        have hbV : b ∈ V := Set.mem_iInter.mpr fun i : S ↦
          (hNbhd i.1 (Finset.mem_filter.mp i.2).2).choose_spec.2.1
        let W : Set X := V \ ⋃ j ∈ T, K j
        have hWo : IsOpen W :=
          hVo.sdiff (isClosed_biUnion_finset fun j _ ↦ (hK j).isClosed)
        have hbW : b ∈ W := ⟨hbV, by
          simp only [Set.mem_iUnion, not_exists]
          intro j hj hbj
          exact (Finset.mem_filter.mp hj).2 hbj⟩
        have hDisjWU : Disjoint W U := by
          rw [Set.disjoint_left]
          intro x ⟨hxV, hxNotT⟩ hxU
          have hxCov : x ∈ ⋃ i, K i := by rw [hCover]; trivial
          obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxCov
          by_cases hbi : b ∈ K i
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
            have hxVi := Set.mem_iInter.mp hxV ⟨i, hiS⟩
            exact Set.disjoint_left.mp (hNbhd i hbi).choose_spec.2.2 ⟨hxVi, hxi⟩ hxU
          · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
            exact hxNotT (Set.mem_iUnion₂.mpr ⟨i, hiT, hxi⟩)
        obtain ⟨x, hxW, hxU⟩ := mem_closure_iff.mp hbFr.1 W hWo hbW
        exact Set.disjoint_left.mp hDisjWU hxW hxU
      -- Each `Bᵢ` is cocompact closed in `frontier U`:
      have hBiCocomp (i : ι) : IsCocompactClosed (Bi i) := by
        have : IsHeytingSpace (K i) := IsHeytingSpace.of_cocompactClosed (hK i)
        have hClosedInX : IsClosed ((↑) '' frontier (Ui i) : Set X) :=
          (hK i).isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_frontier
        have hClosedBi : IsClosed (Bi i) := hClosedInX.preimage continuous_subtype_val
        refine ⟨hClosedBi.isOpen_compl, ?_⟩
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hFrUiCocomp : IsCocompactClosed (frontier (Ui i)) :=
          isCocompactClosed_frontier_of_isOpen_isCompact (hUio i) (hUic i)
        have hEq : ((↑) '' (Bi i)ᶜ : Set X) =
            (frontier U ∩ (K i)ᶜ) ∪ (frontier U ∩ ((↑) '' (frontier (Ui i))ᶜ : Set X)) := by
          ext x
          constructor
          · rintro ⟨⟨x, hxFr⟩, hxNotBi, rfl⟩
            by_cases hxK : x ∈ K i
            · exact Or.inr ⟨hxFr, ⟨⟨x, hxK⟩, fun hxFrUi ↦ hxNotBi ⟨⟨x, hxK⟩, hxFrUi, rfl⟩, rfl⟩⟩
            · exact Or.inl ⟨hxFr, hxK⟩
          · rintro (⟨hxFr, hxNotK⟩ | ⟨hxFr, ⟨⟨x, hxK⟩, hxNotFrUi, rfl⟩⟩)
            · refine ⟨⟨x, hxFr⟩, ?_, rfl⟩
              rintro ⟨⟨y, hyK⟩, _, hyx⟩
              change y = x at hyx
              exact hxNotK (hyx ▸ hyK)
            · refine ⟨⟨x, hxFr⟩, ?_, rfl⟩
              rintro ⟨⟨y, hyK⟩, hyFrUi, hyx⟩
              have hyEq : (⟨y, hyK⟩ : K i) = ⟨x, hxK⟩ := Subtype.ext hyx
              exact hxNotFrUi (hyEq ▸ hyFrUi)
        rw [hEq]
        exact ((hK i).2.inter_left isClosed_frontier).union
          ((hFrUiCocomp.2.image continuous_subtype_val).inter_left isClosed_frontier)
      have hStep : ∀ i : ι, ∃ γ : WithBot Ordinal.{u}, γ < (β : WithBot Ordinal.{u}) ∧
          HasHeytingDimLE (Bi i) γ := by
        intro i
        obtain ⟨γ, hγ, hFrDim⟩ := (hasHeytingDimLE_coe_iff (K i) β).1 (hDim i) (Ui i) (hUio i) (hUic i)
        let eBi : frontier (Ui i) ≃ₜ Bi i :=
          { toFun := fun w ↦ ⟨⟨w.1.1, hBiSub i ⟨w.1, w.2, rfl⟩⟩, ⟨w.1, w.2, rfl⟩⟩
            invFun := fun b ↦
              ⟨⟨b.1.1, by obtain ⟨z, _, hzb⟩ := b.2; exact hzb ▸ z.2⟩,
               by obtain ⟨z, hz, hzb⟩ := b.2; exact (Subtype.ext hzb : z = ⟨b.1.1, _⟩) ▸ hz⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := by
              simp only [continuous_induced_rng, Function.comp_def]
              exact continuous_subtype_val.comp continuous_subtype_val
            continuous_invFun := by
              simp only [continuous_induced_rng, Function.comp_def]
              exact continuous_subtype_val.comp continuous_subtype_val }
        exact ⟨γ, hγ, hFrDim.of_homeomorph eBi⟩
      choose γFun hγLt hγDim using hStep
      let γSup : WithBot Ordinal.{u} := Finset.univ.sup γFun
      have hγSupLt : γSup < (β : WithBot Ordinal.{u}) :=
        finset_sup_lt_coe Finset.univ γFun fun i _ ↦ hγLt i
      refine ⟨γSup, hγSupLt, ih γSup hγSupLt hBiCocomp hBiCover
        (fun i ↦ (hγDim i).mono (Finset.le_sup (Finset.mem_univ i)))⟩

/-! ### Section 5: Locally closed counterexample (HTT Remark 7.2.4.6) -/

/-- **HTT Remark 7.2.4.6.** The 2-point Sierpiński space (`false` = closed point, `true` = open
generic point). -/
@[expose]
def SierpinskiTwo : Type u := ULift.{u} Bool

namespace SierpinskiTwo

/-- The closed point `0` of `SierpinskiTwo`. -/
@[expose]
def closedPt : SierpinskiTwo.{u} := ULift.up false

/-- The open point `1` of `SierpinskiTwo`. -/
@[expose]
def openPt : SierpinskiTwo.{u} := ULift.up true

instance : TopologicalSpace SierpinskiTwo.{u} where
  IsOpen S := S = ∅ ∨ S = {openPt} ∨ S = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter _ _ := by
    rintro (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  isOpen_sUnion 𝒜 h𝒜 := by
    by_cases hU : Set.univ ∈ 𝒜
    · right; right
      exact Set.Subset.antisymm (Set.subset_univ _) (Set.subset_sUnion_of_mem hU)
    · by_cases hO : ({openPt} : Set SierpinskiTwo.{u}) ∈ 𝒜
      · right; left
        apply Set.Subset.antisymm
        · rintro x ⟨S, hS, hxS⟩
          rcases h𝒜 S hS with rfl | rfl | rfl
          · exact hxS.elim
          · exact hxS
          · exact (hU hS).elim
        · exact Set.subset_sUnion_of_mem hO
      · left
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨S, hS, hxS⟩
        rcases h𝒜 S hS with rfl | rfl | rfl
        · exact hxS
        · exact hO hS
        · exact hU hS

instance : Finite SierpinskiTwo.{u} :=
  Finite.of_equiv Bool Equiv.ulift.symm

instance : NoetherianSpace SierpinskiTwo.{u} :=
  noetherianSpace_iff_isCompact.2 fun s ↦ s.toFinite.isCompact

theorem isHeytingSpace : IsHeytingSpace SierpinskiTwo.{u} :=
  IsHeytingSpace.of_noetherianSpace SierpinskiTwo.{u}

theorem openPt_ne_closedPt : (openPt : SierpinskiTwo.{u}) ≠ closedPt :=
  fun h ↦ Bool.noConfusion (congrArg ULift.down h)

theorem eq_openPt_or_closedPt (x : SierpinskiTwo.{u}) : x = openPt ∨ x = closedPt := by
  rcases x with ⟨_ | _⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem frontier_openPt : frontier ({openPt} : Set SierpinskiTwo.{u}) = {closedPt} := by
  have hOpen : IsOpen ({openPt} : Set SierpinskiTwo.{u}) := Or.inr (Or.inl rfl)
  have hClosure : closure ({openPt} : Set SierpinskiTwo.{u}) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    rw [mem_closure_iff]
    rintro O (rfl | rfl | rfl) hxO
    · exact hxO.elim
    · exact ⟨openPt, rfl, rfl⟩
    · exact ⟨openPt, trivial, rfl⟩
  rw [frontier, hOpen.interior_eq, hClosure]
  ext x
  rcases eq_openPt_or_closedPt x with rfl | rfl <;>
    simp [openPt_ne_closedPt, openPt_ne_closedPt.symm]

/-- **HTT Remark 7.2.4.6.** `SierpinskiTwo` is a Heyting space with Heyting dimension `1` (not
`≤ 0`), yet is the union of two locally closed subspaces (`{openPt}` open, `{closedPt}` closed)
each of Heyting dimension `0`. -/
theorem sierpinskiTwo_heytingDim_counterexample :
    IsHeytingSpace SierpinskiTwo.{u} ∧
      HasHeytingDimLE SierpinskiTwo.{u} ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      ¬ HasHeytingDimLE SierpinskiTwo.{u} ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      IsOpen ({openPt} : Set SierpinskiTwo.{u}) ∧
      IsClosed ({closedPt} : Set SierpinskiTwo.{u}) ∧
      ({openPt} : Set SierpinskiTwo.{u}) ∪ {closedPt} = Set.univ ∧
      HasHeytingDimLE ({openPt} : Set SierpinskiTwo.{u}) ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) ∧
      HasHeytingDimLE ({closedPt} : Set SierpinskiTwo.{u}) ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  have hDimZeroSub (S : Set SierpinskiTwo.{u}) [Subsingleton S] :
      HasHeytingDimLE S ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
    rw [hasHeytingDimLE_zero_iff]
    intro W _ _
    rcases Set.eq_empty_or_nonempty W with rfl | ⟨x, hx⟩
    · exact isClopen_empty
    · have hUniv : W = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hUniv]
      exact isClopen_univ
  have hOpen1 : IsOpen ({openPt} : Set SierpinskiTwo.{u}) := Or.inr (Or.inl rfl)
  have hClosed0 : IsClosed ({closedPt} : Set SierpinskiTwo.{u}) := by
    rw [← isOpen_compl_iff]
    have hEq : ({closedPt} : Set SierpinskiTwo.{u})ᶜ = {openPt} := by
      ext x
      rcases eq_openPt_or_closedPt x with rfl | rfl <;>
        simp [openPt_ne_closedPt, openPt_ne_closedPt.symm]
    rw [hEq]
    exact hOpen1
  have hUnion : ({openPt} : Set SierpinskiTwo.{u}) ∪ {closedPt} = Set.univ := by
    ext x
    rcases eq_openPt_or_closedPt x with rfl | rfl <;> simp
  have hDim1 : HasHeytingDimLE SierpinskiTwo.{u} ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
    rw [hasHeytingDimLE_coe_iff]
    rintro U (rfl | rfl | rfl) _
    · exact ⟨⊥, WithBot.bot_lt_coe 1, by rw [frontier_empty]; exact hasHeytingDimLE_of_isEmpty _ _⟩
    · refine ⟨((0 : Ordinal.{u}) : WithBot Ordinal.{u}), WithBot.coe_lt_coe.mpr zero_lt_one, ?_⟩
      rw [hasHeytingDimLE_zero_iff]
      intro W _ _
      have : Subsingleton (frontier ({openPt} : Set SierpinskiTwo.{u})) := by
        rw [frontier_openPt]; infer_instance
      rcases Set.eq_empty_or_nonempty W with rfl | ⟨x, hx⟩
      · exact isClopen_empty
      · have hUniv : W = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        rw [hUniv]
        exact isClopen_univ
    · exact ⟨⊥, WithBot.bot_lt_coe 1, by rw [frontier_univ]; exact hasHeytingDimLE_of_isEmpty _ _⟩
  have hNotDim0 : ¬ HasHeytingDimLE SierpinskiTwo.{u} ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
    rw [hasHeytingDimLE_zero_iff]
    intro h
    have hFr := (h {openPt} hOpen1 (Set.finite_singleton openPt).isCompact).frontier_eq
    rw [frontier_openPt] at hFr
    exact Set.singleton_ne_empty closedPt hFr
  exact ⟨isHeytingSpace, hDim1, hNotDim0, hOpen1, hClosed0, hUnion,
    hDimZeroSub {openPt}, hDimZeroSub {closedPt}⟩

end SierpinskiTwo

/-! ### Section 6: Krull dimension and equality with Heyting dimension (HTT Proposition 7.2.4.7) -/

/-- Helper: if the image of `W : Set Z` under `Subtype.val : Z → X` is irreducible, then `W` is
irreducible in `Z`. -/
private theorem isIrreducible_of_image_subtypeVal {X : Type u} [TopologicalSpace X] {Z : Set X}
    {W : Set Z} (h : IsIrreducible (((↑) : Z → X) '' W)) : IsIrreducible W := by
  refine ⟨by obtain ⟨_, ⟨w, hw, rfl⟩⟩ := h.nonempty; exact ⟨w, hw⟩, ?_⟩
  intro U V hUo hVo ⟨u, huW, huU⟩ ⟨v, hvW, hvV⟩
  rw [isOpen_induced_iff] at hUo hVo
  obtain ⟨U', hU'o, rfl⟩ := hUo
  obtain ⟨V', hV'o, rfl⟩ := hVo
  obtain ⟨_, ⟨w, hwW, rfl⟩, hwU', hwV'⟩ :=
    h.isPreirreducible U' V' hU'o hV'o ⟨u.1, ⟨u, huW, rfl⟩, huU⟩ ⟨v.1, ⟨v, hvW, rfl⟩, hvV⟩
  exact ⟨w, hwW, hwU', hwV'⟩

/-- In a Noetherian space, `IrreducibleCloseds X` is well-founded under strict inclusion `<`. -/
instance wellFoundedLT_irreducibleCloseds (X : Type u) [TopologicalSpace X] [NoetherianSpace X] :
    WellFoundedLT (IrreducibleCloseds X) :=
  InvImage.wf (fun K : IrreducibleCloseds X ↦ (⟨K.1, K.isClosed⟩ : Closeds X)) wellFounded_lt

/-- **HTT §7.2.4 (ordinal Krull rank).** For a Noetherian topological space `X` and an irreducible
closed subset `K : IrreducibleCloseds X`, `krullRank K` is the smallest ordinal strictly larger
than `krullRank K'` for all proper irreducible closed subsets `K' ⊂ K`. -/
@[expose]
def krullRank {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    (K : IrreducibleCloseds X) : Ordinal.{u} :=
  WellFounded.rank (α := IrreducibleCloseds X) (· < ·) K

theorem krullRank_eq {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    (K : IrreducibleCloseds X) :
    krullRank K = ⨆ K' : { K' : IrreducibleCloseds X // K' < K }, Order.succ (krullRank K'.1) :=
  WellFounded.rank_eq (· < ·) K

theorem krullRank_lt_of_lt {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    {K₁ K₂ : IrreducibleCloseds X} (h : K₁ < K₂) :
    krullRank K₁ < krullRank K₂ :=
  WellFounded.rank_lt_of_rel h

theorem krullRank_le_iff {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    (K : IrreducibleCloseds X) (β : Ordinal.{u}) :
    krullRank K ≤ β ↔ ∀ K' : IrreducibleCloseds X, K' < K → krullRank K' < β := by
  rw [krullRank_eq]
  constructor
  · intro h K' hK'
    exact Order.succ_le_iff.mp ((Ordinal.le_iSup _ (⟨K', hK'⟩ : { K' // K' < K })).trans h)
  · intro h
    refine Ordinal.iSup_le fun ⟨K', hK'⟩ ↦ ?_
    exact Order.succ_le_iff.mpr (h K' hK')

open Classical in
/-- **HTT §7.2.4 (Krull dimension of a Noetherian space).** The supremum of `krullRank K` over all
irreducible closed subsets `K ⊆ X` (returning `⊥` if `X` is empty). -/
@[expose]
def krullDim (X : Type u) [TopologicalSpace X] [NoetherianSpace X] : WithBot Ordinal.{u} :=
  if IsEmpty (IrreducibleCloseds X) then
    ⊥
  else
    ((⨆ K : IrreducibleCloseds X, krullRank K : Ordinal.{u}) : WithBot Ordinal.{u})

theorem krullDim_le_bot_iff (X : Type u) [TopologicalSpace X] [NoetherianSpace X] :
    krullDim X ≤ ⊥ ↔ IsEmpty X := by
  unfold krullDim
  split_ifs with hE
  · exact ⟨fun _ ↦ ⟨fun x ↦ hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩,
      fun _ ↦ le_rfl⟩
  · constructor
    · intro h
      exact (not_le.mpr (WithBot.bot_lt_coe _) h).elim
    · intro h
      exact (hE ⟨fun K ↦ by obtain ⟨x, _⟩ := K.isIrreducible.nonempty; exact h.false x⟩).elim

theorem krullDim_le_coe_iff (X : Type u) [TopologicalSpace X] [NoetherianSpace X]
    (β : Ordinal.{u}) :
    krullDim X ≤ (β : WithBot Ordinal.{u}) ↔ ∀ K : IrreducibleCloseds X, krullRank K ≤ β := by
  unfold krullDim
  split_ifs with hE
  · exact ⟨fun _ K ↦ (hE.false K).elim, fun _ ↦ bot_le⟩
  · constructor
    · intro h K
      exact (Ordinal.le_iSup (krullRank (X := X)) K).trans (WithBot.coe_le_coe.mp h)
    · intro h
      exact WithBot.coe_le_coe.mpr (Ordinal.iSup_le h)

/-- For a closed subset `Z ⊆ X` of a Noetherian space `X`, pushing forward an irreducible closed
subset `W` of `Z` into `X` preserves `krullRank`. -/
private theorem krullRank_image_closed {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    {Z : Set X} (hZ : IsClosed Z) (W : IrreducibleCloseds Z) :
    krullRank W = krullRank (⟨(↑) '' (W : Set Z),
      W.isIrreducible.image _ continuous_subtype_val.continuousOn,
      hZ.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed⟩ : IrreducibleCloseds X) := by
  induction W using WellFoundedLT.induction with
  | ind W ih =>
    let W' : IrreducibleCloseds X :=
      ⟨(↑) '' (W : Set Z), W.isIrreducible.image _ continuous_subtype_val.continuousOn,
       hZ.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed⟩
    apply le_antisymm
    · rw [krullRank_le_iff]
      intro W₁ hW₁
      rw [ih W₁ hW₁]
      apply krullRank_lt_of_lt
      exact Set.ssubset_iff_subset_ne.mpr
        ⟨Set.image_mono hW₁.le, fun hEq ↦ hW₁.ne (IrreducibleCloseds.ext
          (Subtype.val_injective.image_injective hEq))⟩
    · rw [krullRank_le_iff]
      intro K hK
      have hKSubZ : (K : Set X) ⊆ Z := fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := hK.le hx
        exact z.2
      let W₁ : IrreducibleCloseds Z :=
        ⟨(↑) ⁻¹' (K : Set X),
         by
          have hImg : ((↑) '' ((↑) ⁻¹' (K : Set X) : Set Z) : Set X) = K :=
            Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hKSubZ)
          exact isIrreducible_of_image_subtypeVal (hImg.symm ▸ K.isIrreducible),
         K.isClosed.preimage continuous_subtype_val⟩
      have hW₁Eq : (⟨(↑) '' (W₁ : Set Z),
          W₁.isIrreducible.image _ continuous_subtype_val.continuousOn,
          hZ.isClosedEmbedding_subtypeVal.isClosedMap _ W₁.isClosed⟩ : IrreducibleCloseds X) = K := by
        apply IrreducibleCloseds.ext
        exact Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hKSubZ)
      have hW₁Lt : W₁ < W := by
        refine lt_of_le_of_ne (fun z hz ↦ ?_) (fun hEq ↦ hK.ne ?_)
        · obtain ⟨w, hw, hwz⟩ := hK.le hz
          exact Subtype.ext hwz ▸ hw
        · rw [← hW₁Eq]
          apply IrreducibleCloseds.ext
          exact congrArg (fun S : IrreducibleCloseds Z ↦ ((↑) '' (S : Set Z) : Set X)) hEq
      have hRankEq := ih W₁ hW₁Lt
      rw [hW₁Eq] at hRankEq
      rw [← hRankEq]
      exact krullRank_lt_of_lt hW₁Lt

/-- For an irreducible closed subset `Z : IrreducibleCloseds X` of a Noetherian space `X`,
`krullDim Z = krullRank Z`. -/
theorem krullDim_irreducibleClosed {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    (Z : IrreducibleCloseds X) :
    krullDim (Z : Set X) = (krullRank Z : WithBot Ordinal.{u}) := by
  apply le_antisymm
  · rw [krullDim_le_coe_iff]
    intro W
    rw [krullRank_image_closed Z.isClosed W]
    let W' : IrreducibleCloseds X :=
      ⟨(↑) '' (W : Set Z), W.isIrreducible.image _ continuous_subtype_val.continuousOn,
       Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed⟩
    have hLe : W' ≤ Z := by rintro _ ⟨z, _, rfl⟩; exact z.2
    rcases hLe.eq_or_lt with hEq | hLt
    · exact (congrArg krullRank hEq).le
    · exact (krullRank_lt_of_lt hLt).le
  · let topW : IrreducibleCloseds (Z : Set X) :=
      ⟨Set.univ,
       isIrreducible_of_image_subtypeVal (by
         simpa only [Set.image_univ, Subtype.range_coe] using Z.isIrreducible),
       isClosed_univ⟩
    have hEq : (⟨(↑) '' (topW : Set Z),
        topW.isIrreducible.image _ continuous_subtype_val.continuousOn,
        Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ topW.isClosed⟩ : IrreducibleCloseds X) = Z := by
      apply IrreducibleCloseds.ext
      simp [topW]
    have hRank : krullRank topW = krullRank Z :=
      (krullRank_image_closed Z.isClosed topW).trans (congrArg krullRank hEq)
    rw [← hRank]
    unfold krullDim
    split_ifs with hE
    · exact (hE.false topW).elim
    · exact WithBot.coe_le_coe.mpr (Ordinal.le_iSup (krullRank (X := (Z : Set X))) topW)

/-- **HTT Proposition 7.2.4.7 (predicate form).** For every Noetherian topological space `X` and
every `α : WithBot Ordinal.{u}`, `X` has Heyting dimension `≤ α` if and only if its Krull
dimension is `≤ α`. -/
theorem hasHeytingDimLE_iff_krullDim_le (X : Type u) [TopologicalSpace X] [NoetherianSpace X]
    (α : WithBot Ordinal.{u}) :
    HasHeytingDimLE X α ↔ krullDim X ≤ α := by
  induction α using WellFoundedLT.induction generalizing X with
  | ind α ih =>
    cases α with
    | bot =>
      rw [hasHeytingDimLE_bot_iff, krullDim_le_bot_iff]
    | coe β =>
      constructor
      · -- Reverse direction: `HasHeytingDimLE X ↑β → krullDim X ≤ ↑β`.
        intro hHeyt
        rw [krullDim_le_coe_iff]
        intro Z
        rw [krullRank_le_iff]
        intro K hKZ
        have hZCocomp : IsCocompactClosed (Z : Set X) :=
          ⟨Z.isClosed.isOpen_compl, NoetherianSpace.isCompact _⟩
        have hZHeyt : HasHeytingDimLE (Z : Set X) (β : WithBot Ordinal.{u}) :=
          hHeyt.of_cocompactClosed hZCocomp
        let KZ : Set (Z : Set X) := (↑) ⁻¹' (K : Set X)
        let U : Set (Z : Set X) := KZᶜ
        have hKZClosed : IsClosed KZ := K.isClosed.preimage continuous_subtype_val
        have hUo : IsOpen U := hKZClosed.isOpen_compl
        have hUc : IsCompact U := NoetherianSpace.isCompact U
        have hUNonempty : U.Nonempty := by
          obtain ⟨x, hxZ, hxNotK⟩ := Set.exists_of_ssubset hKZ
          exact ⟨⟨x, hxZ⟩, hxNotK⟩
        have hZIrr : IsIrreducible (Set.univ : Set (Z : Set X)) :=
          isIrreducible_of_image_subtypeVal (by
            simpa only [Set.image_univ, Subtype.range_coe] using Z.isIrreducible)
        have hUDense : closure U = Set.univ := by
          apply Set.Subset.antisymm (Set.subset_univ _)
          intro z _
          rw [mem_closure_iff]
          intro O hOo hzO
          have hInter := hZIrr.isPreirreducible O U hOo hUo ⟨z, trivial, hzO⟩
            ⟨hUNonempty.choose, trivial, hUNonempty.choose_spec⟩
          obtain ⟨w, _, hwO, hwU⟩ := hInter
          exact ⟨w, hwO, hwU⟩
        have hFrEq : frontier U = KZ := by
          rw [frontier, hUo.interior_eq, hUDense]
          ext z
          simp [U]
        obtain ⟨γ, hγLt, hFrDim⟩ := (hasHeytingDimLE_coe_iff (Z : Set X) β).1 hZHeyt U hUo hUc
        let eKZ : frontier U ≃ₜ (K : Set X) :=
          { toFun := fun x ↦ ⟨x.1.1, hFrEq.subset x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hKZ.le y.2⟩, by rw [hFrEq]; exact y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := by
              simp only [continuous_induced_rng, Function.comp_def]
              exact continuous_subtype_val.comp continuous_subtype_val
            continuous_invFun := by
              simp only [continuous_induced_rng, Function.comp_def]
              exact continuous_subtype_val }
        have hKDim : HasHeytingDimLE (K : Set X) γ := hFrDim.of_homeomorph eKZ
        have hKKrull : krullDim (K : Set X) ≤ γ := (ih γ hγLt (K : Set X)).1 hKDim
        rw [krullDim_irreducibleClosed K] at hKKrull
        exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt hKKrull hγLt)
      · -- Forward direction: `krullDim X ≤ ↑β → HasHeytingDimLE X ↑β`.
        intro hKrull
        -- Decompose `X` into finitely many irreducible closed subsets:
        obtain ⟨S, hSFin, hSClosed, hSIrr, hSCover⟩ :=
          NoetherianSpace.exists_finite_set_isClosed_irreducible (α := X) isClosed_univ
        have : Fintype S := hSFin.fintype
        refine HasHeytingDimLE.of_finite_iUnion_cocompactClosed (ι := S) (K := fun Z ↦ Z.1)
          (fun Z ↦ ⟨(hSClosed Z.1 Z.2).isOpen_compl, NoetherianSpace.isCompact _⟩)
          (by rw [Set.iUnion_coe_set, ← Set.sUnion_eq_biUnion, ← hSCover])
          (fun Z ↦ ?_)
        let Z' : IrreducibleCloseds X := ⟨Z.1, hSIrr Z.1 Z.2, hSClosed Z.1 Z.2⟩
        have hZRank : krullRank Z' ≤ β := (krullDim_le_coe_iff X β).1 hKrull Z'
        rw [hasHeytingDimLE_coe_iff]
        intro U hUo _
        -- `Y = frontier U` is a proper closed subset of the irreducible space `Z'`:
        let Y : Set Z.1 := frontier U
        have hYClosed : IsClosed Y := isClosed_frontier
        by_cases hUEmpty : U = ∅
        · refine ⟨⊥, WithBot.bot_lt_coe β, ?_⟩
          rw [hUEmpty, frontier_empty]
          exact hasHeytingDimLE_of_isEmpty _ _
        · have hUNonempty : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hUEmpty
          have hYProper : Y ≠ Set.univ := by
            intro hEq
            obtain ⟨u, huU⟩ := hUNonempty
            have huY : u ∈ Y := hEq.symm ▸ Set.mem_univ u
            have huNotU := huY.2
            rw [hUo.interior_eq] at huNotU
            exact huNotU huU
          -- Decompose `Y` into finitely many irreducible closed subsets of `Y`:
          obtain ⟨T, hTFin, hTClosed, hTIrr, hTCover⟩ :=
            NoetherianSpace.exists_finite_set_isClosed_irreducible (α := Y) isClosed_univ
          have : Fintype T := hTFin.fintype
          -- Each `W ∈ T` embeds as a proper irreducible closed subset of `Z'` in `X`:
          have hStep : ∀ W : T, ∃ γ : WithBot Ordinal.{u}, γ < (β : WithBot Ordinal.{u}) ∧
              HasHeytingDimLE W.1 γ := by
            intro W
            have hClosedWInX : IsClosed (((↑) : Z.1 → X) '' (((↑) : Y → Z.1) '' W.1)) :=
              (hSClosed Z.1 Z.2).isClosedEmbedding_subtypeVal.isClosedMap _
                (hYClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (hTClosed W.1 W.2))
            have hIrrWInX : IsIrreducible (((↑) : Z.1 → X) '' (((↑) : Y → Z.1) '' W.1)) :=
              ((hTIrr W.1 W.2).image _ continuous_subtype_val.continuousOn).image _
                continuous_subtype_val.continuousOn
            let W' : IrreducibleCloseds X := ⟨_, hIrrWInX, hClosedWInX⟩
            have hW'Lt : W' < Z' := by
              refine lt_of_le_of_ne ?_ ?_
              · rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩; exact y.1.2
              · intro hEq
                apply hYProper
                apply Set.eq_univ_of_forall
                intro z
                have hzW' : (z : X) ∈ (W' : Set X) := by rw [hEq]; exact z.2
                rcases hzW' with ⟨_, ⟨y, _, rfl⟩, hzz⟩
                exact (Subtype.ext hzz : y.1 = z) ▸ y.2
            have hW'RankLt : krullRank W' < β := lt_of_lt_of_le (krullRank_lt_of_lt hW'Lt) hZRank
            have hW'Heyt : HasHeytingDimLE (W' : Set X) (krullRank W' : WithBot Ordinal.{u}) :=
              (ih (krullRank W' : WithBot Ordinal.{u}) (WithBot.coe_lt_coe.mpr hW'RankLt)
                (W' : Set X)).2 (by rw [krullDim_irreducibleClosed W'])
            let eW : (W' : Set X) ≃ₜ W.1 :=
              { toFun := fun x ↦
                  ⟨⟨⟨x.1, by obtain ⟨z, _, hzx⟩ := x.2; exact hzx ▸ z.2⟩,
                    by
                      obtain ⟨z, ⟨y, _, hyz⟩, hzx⟩ := x.2
                      have hEq : z = ⟨x.1, hzx ▸ z.2⟩ := Subtype.ext hzx
                      exact hEq ▸ hyz ▸ y.2⟩,
                   by
                    obtain ⟨z, ⟨y, hyW, hyz⟩, hzx⟩ := x.2
                    have hEqZ : z = ⟨x.1, hzx ▸ z.2⟩ := Subtype.ext hzx
                    have hEqY : y = ⟨⟨x.1, hzx ▸ z.2⟩, hEqZ ▸ hyz ▸ y.2⟩ :=
                      Subtype.ext (hyz.trans hEqZ)
                    exact hEqY ▸ hyW⟩
                invFun := fun w ↦ ⟨w.1.1.1, ⟨w.1.1, ⟨w.1, w.2, rfl⟩, rfl⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                continuous_toFun := by
                  simp only [continuous_induced_rng, Function.comp_def]
                  exact continuous_subtype_val
                continuous_invFun := by
                  simp only [continuous_induced_rng, Function.comp_def]
                  exact continuous_subtype_val.comp
                    (continuous_subtype_val.comp continuous_subtype_val) }
            exact ⟨(krullRank W' : WithBot Ordinal.{u}), WithBot.coe_lt_coe.mpr hW'RankLt,
              hW'Heyt.of_homeomorph eW⟩
          choose γFun hγLt hγDim using hStep
          let γSup : WithBot Ordinal.{u} := Finset.univ.sup γFun
          have hγSupLt : γSup < (β : WithBot Ordinal.{u}) :=
            finset_sup_lt_coe Finset.univ γFun fun W _ ↦ hγLt W
          refine ⟨γSup, hγSupLt, HasHeytingDimLE.of_finite_iUnion_cocompactClosed (ι := T)
            (K := fun W ↦ W.1)
            (fun W ↦ ⟨(hTClosed W.1 W.2).isOpen_compl, NoetherianSpace.isCompact _⟩)
            (by rw [Set.iUnion_coe_set, ← Set.sUnion_eq_biUnion, ← hTCover])
            (fun W ↦ (hγDim W).mono (Finset.le_sup (Finset.mem_univ W)))⟩

/-- **HTT Proposition 7.2.4.7 (equality form).** For every Noetherian topological space `X`,
the Heyting dimension of `X` coincides with the Krull dimension of `X`. -/
theorem heytingDim_eq_krullDim (X : Type u) [TopologicalSpace X] [NoetherianSpace X] :
    heytingDim X = (krullDim X : WithTop (WithBot Ordinal.{u})) := by
  apply le_antisymm
  · rw [heytingDim_le_iff, hasHeytingDimLE_iff_krullDim_le]
  · unfold heytingDim
    split_ifs with h
    · have hMin : HasHeytingDimLE X (WellFounded.min (wellFounded_lt (α := WithBot Ordinal.{u}))
          { α : WithBot Ordinal.{u} | HasHeytingDimLE X α } h) :=
        WellFounded.min_mem (wellFounded_lt (α := WithBot Ordinal.{u}))
          { α : WithBot Ordinal.{u} | HasHeytingDimLE X α } h
      exact WithTop.coe_le_coe.mpr ((hasHeytingDimLE_iff_krullDim_le X _).1 hMin)
    · exact le_top

end

end HigherToposTheory
