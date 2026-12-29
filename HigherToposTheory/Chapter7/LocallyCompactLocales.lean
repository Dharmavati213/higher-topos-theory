module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.Locale
public import Mathlib.Topology.Spectral.Basic

/-!
# Non-Hausdorff Local Compactness, Compact-Open Exponential Law, and Locale Products (HTT 7.3.1.7–7.3.1.11)

Formalization of **HTT Definition 7.3.1.7**, **HTT Example 7.3.1.8**, **HTT Example 7.3.1.9**,
**HTT Remark 7.3.1.10**, and the **locale/frame product core of HTT Proposition 7.3.1.11**
(April 9, 2017, [PDF pp. 771–772](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=771),
printed pp. 753–754):

1. **Section 1 (HTT Definition `7.3.1.7`, Examples `7.3.1.8` and `7.3.1.9`)**:
   - `IsLocallyCompactHTT`: non-Hausdorff local compactness (every point `x` in an open set `U`
     admits a compact subset `K ⊆ U` containing an open neighborhood of `x`), proved equivalent
     to Mathlib's `LocallyCompactSpace` (`isLocallyCompactHTT_iff_locallyCompactSpace`).
   - `isLocallyCompactHTT_iff_weaklyLocallyCompactSpace_of_t2` (Example `7.3.1.8`): for Hausdorff
     spaces, `IsLocallyCompactHTT X` agrees with the classical condition that every point admits a
     compact neighborhood (`WeaklyLocallyCompactSpace X`).
   - `isLocallyCompactHTT_of_isTopologicalBasis_compactOpen` and
     `isLocallyCompactHTT_of_prespectralSpace` (Example `7.3.1.9`): spaces admitting a basis of
     compact open subsets are locally compact.
2. **Section 2 (HTT Remark `7.3.1.10`: Compact-open exponential law)**:
   - `SierpinskiSpace` (two-point space with open point `SierpinskiSpace.openPoint`, closed point
     `SierpinskiSpace.closedPoint`, and open sets `∅`, `{openPoint}`, `Set.univ`) and open-set
     indicator maps `sierpinskiIndicator`.
   - `isLocallyCompactHTT_iff_continuous_eval`: `IsLocallyCompactHTT X` holds **if and only if**
     evaluation `C(X, Y) × X → Y` is continuous for every topological space `Y` (with the converse
     proved via `SierpinskiSpace` and the saturation of compact sets).
   - `isLocallyCompactHTT_iff_compactOpen_represents` and `compactOpenCurryEquiv`:
     `IsLocallyCompactHTT X` is **precisely** the condition for `C(X, Y)` (with the compact-open
     topology) to represent `Z ↦ C(Z × X, Y)` via currying.
3. **Section 3 (Locale/frame core of HTT Proposition `7.3.1.11`)**:
   - `opensProdFrameDesc`: for locally compact `X` and arbitrary `Y`, any pair of frame
     homomorphisms `f : Opens X →_Frm Q` and `g : Opens Y →_Frm Q` extends uniquely to a frame
     homomorphism `h : Opens (X × Y) →_Frm Q` with `h (U ×ˢ V) = f U ⊓ g V`, proved by Lurie's
     compact-slice argument (printed p. 754).
   - `isColimit_opensProdCofan` and `isIso_desc_opensProdCofan`: `Opens (X × Y)` is a binary
     coproduct of `Opens X` and `Opens Y` in `Frm`, so the induced comparison morphism
     `φ : P ⟶ Opens (X × Y)` from any frame coproduct `P` is an isomorphism.
   - `isLimit_opensProdFan`, `isTerminal_topToLocale_punit`, and `isPullback_opensProd_locale`:
     equivalently, `topToLocale (X × Y)` is the binary product (and pullback over the terminal
     locale `topToLocale PUnit`) of `topToLocale X` and `topToLocale Y` in `Locale`.
-/

public section

open CategoryTheory Limits Opposite Order Set TopologicalSpace Topology

namespace HigherToposTheory

universe u v w w'

/-! ### Section 1: Non-Hausdorff Local Compactness (HTT 7.3.1.7, 7.3.1.8, 7.3.1.9) -/

section LocalCompactness

/-- **HTT Definition 7.3.1.7.** A (not necessarily Hausdorff) topological space `X` is
*locally compact* if for every open set `U ⊆ X` and every point `x ∈ U`, there exists a
(not necessarily closed) compact subset `K ⊆ U` containing an open neighborhood of `x`. -/
@[expose]
def IsLocallyCompactHTT (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U,
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ K

/-- HTT Definition `7.3.1.7` is equivalent to Mathlib's `LocallyCompactSpace`. -/
theorem isLocallyCompactHTT_iff_locallyCompactSpace (X : Type u) [TopologicalSpace X] :
    IsLocallyCompactHTT X ↔ LocallyCompactSpace X := by
  constructor
  · intro h
    refine ⟨fun x s hs ↦ ?_⟩
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hs
    obtain ⟨K, hKc, hKU, V, hVo, hxV, hVK⟩ := h U hUo x hxU
    exact ⟨K, mem_nhds_iff.2 ⟨V, hVK, hVo, hxV⟩, hKU.trans hUs, hKc⟩
  · intro h U hUo x hxU
    obtain ⟨K, hKnhds, hKU, hKc⟩ := h.local_compact_nhds x U (hUo.mem_nhds hxU)
    obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.1 hKnhds
    exact ⟨K, hKc, hKU, V, hVo, hxV, hVK⟩

/-- **HTT Example 7.3.1.8.** If `X` is a Hausdorff (`T2Space`) space, then `X` is locally compact
in the sense of Definition `7.3.1.7` if and only if `X` is locally compact in the classical
Hausdorff sense (`WeaklyLocallyCompactSpace X`: every point has a compact neighborhood). -/
theorem isLocallyCompactHTT_iff_weaklyLocallyCompactSpace_of_t2 (X : Type u)
    [TopologicalSpace X] [T2Space X] :
    IsLocallyCompactHTT X ↔ WeaklyLocallyCompactSpace X := by
  rw [isLocallyCompactHTT_iff_locallyCompactSpace]
  constructor
  · intro _
    infer_instance
  · intro _
    infer_instance

/-- **HTT Example 7.3.1.9.** Any topological space admitting a basis of compact open subsets
is locally compact in the sense of Definition `7.3.1.7`. -/
theorem isLocallyCompactHTT_of_isTopologicalBasis_compactOpen {X : Type u} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hCompact : ∀ U ∈ B, IsCompact U) :
    IsLocallyCompactHTT X := by
  intro U hUo x hxU
  obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hxU hUo
  exact ⟨V, hCompact V hVB, hVU, V, hB.isOpen hVB, hxV, Subset.rfl⟩

/-- Corollary of **HTT Example 7.3.1.9**: every prespectral (in particular coherent/spectral)
topological space is locally compact. -/
theorem isLocallyCompactHTT_of_prespectralSpace (X : Type u) [TopologicalSpace X]
    [PrespectralSpace X] :
    IsLocallyCompactHTT X :=
  isLocallyCompactHTT_of_isTopologicalBasis_compactOpen
    PrespectralSpace.isTopologicalBasis (fun _ h ↦ h.2)

end LocalCompactness

/-! ### Section 2: Compact-Open Exponential Law (HTT Remark 7.3.1.10) -/

section CompactOpenExponential

/-- Carrier type for the Sierpinski space in universe `u` (two-point space with open point
`SierpinskiSpace.openPoint` and closed point `SierpinskiSpace.closedPoint`). -/
@[ext]
structure SierpinskiSpace : Type u where
  /-- Underlying `ULift Bool` value (`true` = open point, `false` = closed point). -/
  val : ULift.{u} Bool

namespace SierpinskiSpace

/-- The unique open point of `SierpinskiSpace.{u}`. -/
@[expose]
def openPoint : SierpinskiSpace.{u} := ⟨ULift.up true⟩

/-- The unique closed point of `SierpinskiSpace.{u}`. -/
@[expose]
def closedPoint : SierpinskiSpace.{u} := ⟨ULift.up false⟩

/-- The Sierpinski topology on `SierpinskiSpace.{u}`: a subset `U` is open iff whenever
`closedPoint ∈ U` then `openPoint ∈ U` (equivalently `U = ∅ ∨ U = {openPoint} ∨ U = Set.univ`). -/
instance : TopologicalSpace SierpinskiSpace.{u} where
  IsOpen U := closedPoint ∈ U → openPoint ∈ U
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ hS := by
    rintro ⟨U, hU, hMem⟩
    exact ⟨U, hU, hS U hU hMem⟩

end SierpinskiSpace

/-- The open subsets of `SierpinskiSpace.{u}` are precisely `∅`, `{openPoint}`, and `Set.univ`. -/
theorem isOpen_sierpinski_iff (U : Set SierpinskiSpace.{u}) :
    IsOpen U ↔ (U = ∅ ∨ U = {SierpinskiSpace.openPoint} ∨ U = Set.univ) := by
  change (SierpinskiSpace.closedPoint ∈ U → SierpinskiSpace.openPoint ∈ U) ↔ _
  constructor
  · intro h
    by_cases hf : SierpinskiSpace.closedPoint ∈ U
    · right; right
      ext ⟨⟨b⟩⟩
      cases b
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hf⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ h hf⟩
    · by_cases ht : SierpinskiSpace.openPoint ∈ U
      · right; left
        ext ⟨⟨b⟩⟩
        cases b
        · exact ⟨fun hb ↦ (hf hb).elim, fun hb ↦ by cases hb⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ ht⟩
      · left
        ext ⟨⟨b⟩⟩
        cases b
        · exact ⟨fun hb ↦ (hf hb).elim, False.elim⟩
        · exact ⟨fun hb ↦ (ht hb).elim, False.elim⟩
  · rintro (rfl | rfl | rfl) h
    · exact h.elim
    · cases h
    · trivial

/-- Continuous indicator map `X → SierpinskiSpace.{u}` of an open subset `U ⊆ X`. -/
noncomputable def sierpinskiIndicator {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : C(X, SierpinskiSpace.{u}) where
  toFun x := by
    classical
    exact ⟨ULift.up (decide (x ∈ U))⟩
  continuous_toFun := by
    classical
    rw [continuous_def]
    intro V hV
    rcases (isOpen_sierpinski_iff V).1 hV with rfl | rfl | rfl
    · exact isOpen_empty
    · convert hU using 1
      ext x
      by_cases hx : x ∈ U <;> simp [SierpinskiSpace.openPoint, hx]
    · exact isOpen_univ

private theorem sierpinskiIndicator_eq_openPoint_iff {X : Type u} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) (x : X) :
    sierpinskiIndicator hU x = SierpinskiSpace.openPoint ↔ x ∈ U := by
  classical
  change (⟨ULift.up (decide (x ∈ U))⟩ : SierpinskiSpace.{u}) = ⟨ULift.up true⟩ ↔ x ∈ U
  by_cases hx : x ∈ U <;> simp [hx]

/-- Continuity of compact-open evaluation into the single test space `SierpinskiSpace.{u}`
already implies `IsLocallyCompactHTT X`. -/
theorem isLocallyCompactHTT_of_continuous_eval_sierpinski (X : Type u) [TopologicalSpace X]
    (hCont : Continuous (fun p : C(X, SierpinskiSpace.{u}) × X ↦ p.1 p.2)) :
    IsLocallyCompactHTT X := by
  intro U hUo x hxU
  let f₀ : C(X, SierpinskiSpace.{u}) := sierpinskiIndicator hUo
  have hOpenTrue : IsOpen ({SierpinskiSpace.openPoint} : Set SierpinskiSpace.{u}) :=
    (isOpen_sierpinski_iff _).2 (Or.inr (Or.inl rfl))
  have hMem : (f₀, x) ∈
      (fun p : C(X, SierpinskiSpace.{u}) × X ↦ p.1 p.2) ⁻¹' {SierpinskiSpace.openPoint} :=
    (sierpinskiIndicator_eq_openPoint_iff hUo x).2 hxU
  have hNhds : (fun p : C(X, SierpinskiSpace.{u}) × X ↦ p.1 p.2) ⁻¹'
      {SierpinskiSpace.openPoint} ∈ 𝓝 (f₀, x) :=
    (hOpenTrue.preimage hCont).mem_nhds hMem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hNhds
  obtain ⟨A, hA, B, hB, hAB⟩ := hNhds
  -- Extract a finite intersection of subbasic compact-open sets around `f₀` inside `A`.
  obtain ⟨S, hSf, hS, hSsub⟩ := ContinuousMap.mem_nhds_iff.1 hA
  obtain ⟨W, hWB, hWo, hxW⟩ := mem_nhds_iff.1 hB
  let S₁ : Set (Set X × Set SierpinskiSpace.{u}) :=
    {p ∈ S | p.2 = {SierpinskiSpace.openPoint}}
  have hS₁f : S₁.Finite := hSf.subset (sep_subset _ _)
  let K₀ : Set X := ⋃ p ∈ S₁, p.1
  have hK₀c : IsCompact K₀ :=
    hS₁f.isCompact_biUnion fun p hp ↦ (hS p.1 p.2 hp.1).1
  have hK₀U : K₀ ⊆ U := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    have hMaps : MapsTo f₀ p.1 p.2 := (hS p.1 p.2 hp.1).2.2
    have hfy : f₀ y ∈ ({SierpinskiSpace.openPoint} : Set SierpinskiSpace.{u}) := by
      rw [← hp.2]
      exact hMaps hyp
    exact (sierpinskiIndicator_eq_openPoint_iff hUo y).1 (mem_singleton_iff.1 hfy)
  -- Take the saturation of `K₀`: it remains compact, lies in `U`, and contains `W`.
  let K : Set X := {y : X | ∀ O : Set X, IsOpen O → K₀ ⊆ O → y ∈ O}
  have hK₀K : K₀ ⊆ K := fun _ hy _ _ hO ↦ hO hy
  have hKU : K ⊆ U := fun _ hy ↦ hy U hUo hK₀U
  have hKc : IsCompact K := by
    refine isCompact_iff_finite_subcover.2 fun c hc hKcov ↦ ?_
    obtain ⟨t, ht⟩ := hK₀c.elim_finite_subcover c hc (hK₀K.trans hKcov)
    refine ⟨t, fun y hy ↦ ?_⟩
    exact hy (⋃ i ∈ t, c i) (isOpen_biUnion fun i _ ↦ hc i) ht
  have hWK : W ⊆ K := by
    intro w hw O hOo hK₀O
    let g : C(X, SierpinskiSpace.{u}) := sierpinskiIndicator hOo
    have hgA : g ∈ A := by
      refine hSsub fun Kp Vp hp ↦ ?_
      obtain ⟨_, hVpo, hMaps₀⟩ := hS Kp Vp hp
      rcases (isOpen_sierpinski_iff Vp).1 hVpo with rfl | rfl | rfl
      · intro y hy
        exact (hMaps₀ hy).elim
      · intro y hy
        have hyO : y ∈ O :=
          hK₀O (mem_biUnion (show (Kp, {SierpinskiSpace.openPoint}) ∈ S₁ from ⟨hp, rfl⟩) hy)
        exact mem_singleton_iff.2 ((sierpinskiIndicator_eq_openPoint_iff hOo y).2 hyO)
      · intro _ _
        trivial
    have hgw : g w ∈ ({SierpinskiSpace.openPoint} : Set SierpinskiSpace.{u}) :=
      hAB (mk_mem_prod hgA (hWB hw))
    exact (sierpinskiIndicator_eq_openPoint_iff hOo w).1 (mem_singleton_iff.1 hgw)
  exact ⟨K, hKc, hKU, W, hWo, hxW, hWK⟩

/-- **HTT Remark 7.3.1.10 (evaluation-continuity form).** A topological space `X` is locally
compact (Definition `7.3.1.7`) **if and only if** for every topological space `Y`, the evaluation
map `C(X, Y) × X → Y` (with the compact-open topology on `C(X, Y)`) is continuous. -/
theorem isLocallyCompactHTT_iff_continuous_eval (X : Type u) [TopologicalSpace X] :
    IsLocallyCompactHTT X ↔
      ∀ (Y : Type u) [TopologicalSpace Y], Continuous (fun p : C(X, Y) × X ↦ p.1 p.2) := by
  constructor
  · intro hLC Y _
    have : LocallyCompactSpace X := (isLocallyCompactHTT_iff_locallyCompactSpace X).1 hLC
    exact continuous_eval
  · intro hEv
    exact isLocallyCompactHTT_of_continuous_eval_sierpinski X (hEv SierpinskiSpace.{u})

/-- **HTT Remark 7.3.1.10 (explicit currying bijection).** When `X` is locally compact
(Definition `7.3.1.7`), currying identifies `C(Z × X, Y)` bijectively with `C(Z, C(X, Y))`
for all topological spaces `Z` and `Y`. -/
@[expose]
def compactOpenCurryEquiv {X : Type u} {Z : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) :
    C(Z × X, Y) ≃ C(Z, C(X, Y)) where
  toFun := ContinuousMap.curry
  invFun g :=
    have : LocallyCompactSpace X := (isLocallyCompactHTT_iff_locallyCompactSpace X).1 hX
    ContinuousMap.uncurry g
  left_inv f := by
    ext ⟨z, x⟩
    rfl
  right_inv g := by
    ext z x
    rfl

@[simp]
theorem compactOpenCurryEquiv_apply {X : Type u} {Z : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) (f : C(Z × X, Y)) (z : Z) (x : X) :
    compactOpenCurryEquiv hX f z x = f (z, x) := rfl

@[simp]
theorem compactOpenCurryEquiv_symm_apply {X : Type u} {Z : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) (g : C(Z, C(X, Y))) (p : Z × X) :
    (compactOpenCurryEquiv hX).symm g p = g p.1 p.2 := rfl

/-- Naturality of currying in the test space `Z`. -/
theorem continuousMap_curry_comp_prodMap {X : Type u} {Z : Type v} {Z' : Type w} {Y : Type w'}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace Y]
    (h : C(Z', Z)) (f : C(Z × X, Y)) :
    (f.comp (h.prodMap (ContinuousMap.id X))).curry = f.curry.comp h := by
  ext z' x
  rfl

/-- **HTT Remark 7.3.1.10 (representability equivalence).** Local compactness of `X`
(Definition `7.3.1.7`) is **precisely** the condition needed to ensure that for every topological
space `Y`, the function space `C(X, Y)` (with the compact-open topology) represents the functor
`Z ↦ C(Z × X, Y)` via `ContinuousMap.curry`. -/
theorem isLocallyCompactHTT_iff_compactOpen_represents (X : Type u) [TopologicalSpace X] :
    IsLocallyCompactHTT X ↔
      ∀ (Z Y : Type u) [TopologicalSpace Z] [TopologicalSpace Y],
        Function.Bijective (ContinuousMap.curry : C(Z × X, Y) → C(Z, C(X, Y))) := by
  constructor
  · intro hX Z Y _ _
    exact (compactOpenCurryEquiv hX).bijective
  · intro hRep
    rw [isLocallyCompactHTT_iff_continuous_eval]
    intro Y _
    obtain ⟨ev, hev⟩ := (hRep C(X, Y) Y).2 (ContinuousMap.id C(X, Y))
    have hEq : (fun p : C(X, Y) × X ↦ p.1 p.2) = ev := by
      funext ⟨f, x⟩
      have hfx : ev.curry f x = ContinuousMap.id C(X, Y) f x :=
        congrArg (fun k : C(C(X, Y), C(X, Y)) ↦ k f x) hev
      exact hfx.symm
    rw [hEq]
    exact ev.continuous

end CompactOpenExponential

/-! ### Section 3: Locale and Frame Product Core of HTT Proposition 7.3.1.11 -/

section LocaleProducts

/-- Open rectangle `U ×ˢ V` in `Opens (X × Y)`, formed as the meet of the two coordinate
pullbacks `U.comap fst ⊓ V.comap snd`. -/
private def openRect {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Opens X) (V : Opens Y) : Opens (X × Y) :=
  U.comap ContinuousMap.fst ⊓ V.comap ContinuousMap.snd

/-- Underlying map of the universal frame homomorphism `Opens (X × Y) →_Frm Q` induced by
`f : Opens X →_Frm Q` and `g : Opens Y →_Frm Q`. -/
private def opensProdDescFn {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Type v} [Frame Q] (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q)
    (W : Opens (X × Y)) : Q :=
  ⨆ (U : Opens X) (V : Opens Y) (_ : (U : Set X) ×ˢ (V : Set Y) ⊆ (W : Set (X × Y))), f U ⊓ g V

private theorem opensProdDescFn_mono {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Type v} [Frame Q] (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q)
    {W₁ W₂ : Opens (X × Y)} (h : W₁ ≤ W₂) :
    opensProdDescFn f g W₁ ≤ opensProdDescFn f g W₂ := by
  refine iSup_le fun U ↦ iSup_le fun V ↦ iSup_le fun hUV ↦ ?_
  exact le_iSup_of_le U <| le_iSup_of_le V <| le_iSup_of_le (hUV.trans h) le_rfl

private theorem opensProdDescFn_top {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Type v} [Frame Q] (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q) :
    opensProdDescFn f g ⊤ = ⊤ := by
  refine top_unique ?_
  have htop : ((⊤ : Opens X) : Set X) ×ˢ ((⊤ : Opens Y) : Set Y) ⊆ ((⊤ : Opens (X × Y)) : Set (X × Y)) :=
    subset_univ _
  calc (⊤ : Q) = f ⊤ ⊓ g ⊤ := by simp
    _ ≤ opensProdDescFn f g ⊤ := le_iSup_of_le ⊤ <| le_iSup_of_le ⊤ <| le_iSup_of_le htop le_rfl

private theorem opensProdDescFn_inf {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Type v} [Frame Q] (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q)
    (W₁ W₂ : Opens (X × Y)) :
    opensProdDescFn f g (W₁ ⊓ W₂) = opensProdDescFn f g W₁ ⊓ opensProdDescFn f g W₂ := by
  refine le_antisymm
    (le_inf (opensProdDescFn_mono f g inf_le_left) (opensProdDescFn_mono f g inf_le_right)) ?_
  dsimp only [opensProdDescFn]
  simp_rw [iSup_inf_eq, inf_iSup_eq]
  refine iSup_le fun U₁ ↦ iSup_le fun V₁ ↦ iSup_le fun h₁ ↦
    iSup_le fun U₂ ↦ iSup_le fun V₂ ↦ iSup_le fun h₂ ↦ ?_
  have hSub : ((U₁ ⊓ U₂ : Opens X) : Set X) ×ˢ ((V₁ ⊓ V₂ : Opens Y) : Set Y) ⊆
      ((W₁ ⊓ W₂ : Opens (X × Y)) : Set (X × Y)) := by
    intro ⟨x, y⟩ ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
    exact ⟨h₁ ⟨hx₁, hy₁⟩, h₂ ⟨hx₂, hy₂⟩⟩
  calc (f U₁ ⊓ g V₁) ⊓ (f U₂ ⊓ g V₂)
      = (f U₁ ⊓ f U₂) ⊓ (g V₁ ⊓ g V₂) := by ac_rfl
    _ = f (U₁ ⊓ U₂) ⊓ g (V₁ ⊓ V₂) := by rw [map_inf, map_inf]
    _ ≤ ⨆ (U : Opens X) (V : Opens Y)
          (_ : (U : Set X) ×ˢ (V : Set Y) ⊆ ((W₁ ⊓ W₂ : Opens (X × Y)) : Set (X × Y))),
          f U ⊓ g V :=
      le_iSup_of_le (U₁ ⊓ U₂) <| le_iSup_of_le (V₁ ⊓ V₂) <| le_iSup_of_le hSub le_rfl

private theorem opensProdDescFn_sSup {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) {Q : Type v} [Frame Q]
    (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q) (S : Set (Opens (X × Y))) :
    opensProdDescFn f g (sSup S) = sSup (opensProdDescFn f g '' S) := by
  refine le_antisymm ?_ ?_
  · -- Lurie's compact-slice argument (HTT Proposition 7.3.1.11, printed p. 754).
    refine iSup_le fun U ↦ iSup_le fun V ↦ iSup_le fun hUV ↦ ?_
    have hLocal : ∀ x : U, ∃ (K : Set X) (N : Opens X),
        IsCompact K ∧ K ⊆ (U : Set X) ∧ x.1 ∈ N ∧ (N : Set X) ⊆ K := by
      intro x
      obtain ⟨K, hKc, hKU, N, hNo, hxN, hNK⟩ := hX U U.isOpen x.1 x.2
      exact ⟨K, ⟨N, hNo⟩, hKc, hKU, hxN, hNK⟩
    choose K N hKc hKU hxN hNK using hLocal
    have hUeq : U = ⨆ x : U, N x := by
      refine le_antisymm ?_ (iSup_le fun x ↦ (hNK x).trans (hKU x))
      intro x hx
      have hx' : x ∈ (N ⟨x, hx⟩ : Set X) := hxN ⟨x, hx⟩
      exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx'⟩
    rw [hUeq, map_iSup, iSup_inf_eq]
    refine iSup_le fun x ↦ ?_
    -- For each `y ∈ V`, cover the compact slice `K x × {y}` by finitely many open rectangles.
    have hSlice : ∀ y : V, ∃ Vy : Opens Y,
        y.1 ∈ Vy ∧ Vy ≤ V ∧ f (N x) ⊓ g Vy ≤ sSup (opensProdDescFn f g '' S) := by
      intro y
      have hCover : ∀ k : K x, ∃ (W : Opens (X × Y)) (A : Opens X) (B : Opens Y),
          W ∈ S ∧ k.1 ∈ A ∧ y.1 ∈ B ∧ (A : Set X) ×ˢ (B : Set Y) ⊆ (W : Set (X × Y)) := by
        intro k
        have hky : (k.1, y.1) ∈ ((sSup S : Opens (X × Y)) : Set (X × Y)) :=
          hUV ⟨hKU x k.2, y.2⟩
        obtain ⟨W, hWS, hkyW⟩ := Opens.mem_sSup.1 hky
        obtain ⟨A, B, hAo, hBo, hkA, hyB, hABW⟩ := isOpen_prod_iff.1 W.isOpen k.1 y.1 hkyW
        exact ⟨W, ⟨A, hAo⟩, ⟨B, hBo⟩, hWS, hkA, hyB, hABW⟩
      choose W A B hWS hkA hyB hABW using hCover
      have hKcov : K x ⊆ ⋃ k : K x, (A k : Set X) :=
        fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hkA ⟨z, hz⟩⟩
      obtain ⟨t, ht⟩ := (hKc x).elim_finite_subcover (fun k : K x ↦ (A k : Set X))
        (fun k ↦ (A k).isOpen) hKcov
      let Vy : Opens Y :=
        ⟨(V : Set Y) ∩ ⋂ k ∈ t, (B k : Set Y),
          V.isOpen.inter (t.finite_toSet.isOpen_biInter fun k _ ↦ (B k).isOpen)⟩
      refine ⟨Vy, ⟨y.2, mem_iInter₂.2 fun k _ ↦ hyB k⟩, inter_subset_left, ?_⟩
      have hNle : N x ≤ ⨆ k ∈ t, A k := by
        intro z hz
        obtain ⟨k, hkt, hzk⟩ := mem_iUnion₂.1 (ht (hNK x hz))
        exact Opens.mem_iSup.2 ⟨k, Opens.mem_iSup.2 ⟨hkt, hzk⟩⟩
      have hVyle : ∀ k ∈ t, Vy ≤ B k := fun k hkt ↦
        inter_subset_right.trans (biInter_subset_of_mem hkt)
      calc f (N x) ⊓ g Vy
          ≤ f (⨆ k ∈ t, A k) ⊓ g Vy := inf_le_inf_right _ (OrderHomClass.mono f hNle)
        _ = (⨆ k ∈ t, f (A k)) ⊓ g Vy := by simp_rw [map_iSup]
        _ = ⨆ k ∈ t, (f (A k) ⊓ g Vy) := by simp_rw [iSup_inf_eq]
        _ ≤ sSup (opensProdDescFn f g '' S) := by
          refine iSup_le fun k ↦ iSup_le fun hkt ↦ ?_
          calc f (A k) ⊓ g Vy
              ≤ f (A k) ⊓ g (B k) := inf_le_inf_left _ (OrderHomClass.mono g (hVyle k hkt))
            _ ≤ opensProdDescFn f g (W k) :=
              le_iSup_of_le (A k) <| le_iSup_of_le (B k) <| le_iSup_of_le (hABW k) le_rfl
            _ ≤ sSup (opensProdDescFn f g '' S) := le_sSup ⟨W k, hWS k, rfl⟩
    choose Vy hyVy hVyV hLe using hSlice
    have hVeq : V = ⨆ y : V, Vy y := by
      refine le_antisymm ?_ (iSup_le hVyV)
      intro y hy
      exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyVy ⟨y, hy⟩⟩
    rw [hVeq, map_iSup, inf_iSup_eq]
    exact iSup_le hLe
  · refine sSup_le ?_
    rintro _ ⟨W, hWS, rfl⟩
    exact opensProdDescFn_mono f g (le_sSup hWS)

/-- **HTT Proposition 7.3.1.11 (frame universal morphism).** If `X` is locally compact
(Definition `7.3.1.7`), then for any topological space `Y` and any frame `Q`, a pair of frame
homomorphisms `f : Opens X →_Frm Q` and `g : Opens Y →_Frm Q` induces a canonical frame
homomorphism `Opens (X × Y) →_Frm Q` sending `U ×ˢ V` to `f U ⊓ g V`. -/
def opensProdFrameDesc {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) {Q : Type v} [Frame Q]
    (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q) :
    FrameHom (Opens (X × Y)) Q where
  toFun := opensProdDescFn f g
  map_inf' := opensProdDescFn_inf f g
  map_top' := opensProdDescFn_top f g
  map_sSup' := opensProdDescFn_sSup hX f g

/-- On an open rectangle `U ×ˢ V`, `opensProdFrameDesc hX f g` evaluates to `f U ⊓ g V`. -/
theorem opensProdFrameDesc_openRect {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) {Q : Type v} [Frame Q]
    (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q)
    (U : Opens X) (V : Opens Y) :
    opensProdFrameDesc hX f g (U.comap ContinuousMap.fst ⊓ V.comap ContinuousMap.snd) =
      f U ⊓ g V := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun U' ↦ iSup_le fun V' ↦ iSup_le fun hSub ↦ ?_
    by_cases hU' : (U' : Set X).Nonempty
    · by_cases hV' : (V' : Set Y).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hU'
        obtain ⟨y₀, hy₀⟩ := hV'
        have hUU : U' ≤ U := fun x hx ↦
          (hSub (show (x, y₀) ∈ (U' : Set X) ×ˢ (V' : Set Y) from ⟨hx, hy₀⟩)).1
        have hVV : V' ≤ V := fun y hy ↦
          (hSub (show (x₀, y) ∈ (U' : Set X) ×ˢ (V' : Set Y) from ⟨hx₀, hy⟩)).2
        exact inf_le_inf (OrderHomClass.mono f hUU) (OrderHomClass.mono g hVV)
      · have hVbot : V' = ⊥ := by
          ext y
          simp only [Opens.coe_bot, mem_empty_iff_false, iff_false]
          exact fun hy ↦ hV' ⟨y, hy⟩
        rw [hVbot, map_bot, inf_bot_eq]
        exact bot_le
    · have hUbot : U' = ⊥ := by
        ext x
        simp only [Opens.coe_bot, mem_empty_iff_false, iff_false]
        exact fun hx ↦ hU' ⟨x, hx⟩
      rw [hUbot, map_bot, bot_inf_eq]
      exact bot_le
  · exact le_iSup_of_le U <| le_iSup_of_le V <| le_iSup_of_le Subset.rfl le_rfl

/-- Left compatibility of `opensProdFrameDesc` with `Opens.comap ContinuousMap.fst`. -/
theorem opensProdFrameDesc_comp_fst {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) {Q : Type v} [Frame Q]
    (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q) :
    (opensProdFrameDesc hX f g).comp (Opens.comap ContinuousMap.fst) = f := by
  ext U
  have hEq : U.comap ContinuousMap.fst =
      U.comap ContinuousMap.fst ⊓ (⊤ : Opens Y).comap ContinuousMap.snd := by
    ext ⟨x, y⟩
    simp
  change opensProdFrameDesc hX f g (U.comap ContinuousMap.fst) = f U
  rw [hEq, opensProdFrameDesc_openRect, map_top, inf_top_eq]

/-- Right compatibility of `opensProdFrameDesc` with `Opens.comap ContinuousMap.snd`. -/
theorem opensProdFrameDesc_comp_snd {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) {Q : Type v} [Frame Q]
    (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q) :
    (opensProdFrameDesc hX f g).comp (Opens.comap ContinuousMap.snd) = g := by
  ext V
  have hEq : V.comap ContinuousMap.snd =
      (⊤ : Opens X).comap ContinuousMap.fst ⊓ V.comap ContinuousMap.snd := by
    ext ⟨x, y⟩
    simp
  change opensProdFrameDesc hX f g (V.comap ContinuousMap.snd) = g V
  rw [hEq, opensProdFrameDesc_openRect, map_top, top_inf_eq]

/-- Uniqueness of the universal frame homomorphism `opensProdFrameDesc hX f g`. -/
theorem opensProdFrameDesc_unique {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) {Q : Type v} [Frame Q]
    (f : FrameHom (Opens X) Q) (g : FrameHom (Opens Y) Q)
    (h : FrameHom (Opens (X × Y)) Q)
    (hf : h.comp (Opens.comap ContinuousMap.fst) = f)
    (hg : h.comp (Opens.comap ContinuousMap.snd) = g) :
    h = opensProdFrameDesc hX f g := by
  ext W
  have hWeq : W =
      ⨆ (U : Opens X) (V : Opens Y) (_ : (U : Set X) ×ˢ (V : Set Y) ⊆ (W : Set (X × Y))),
        openRect U V := by
    refine le_antisymm ?_ ?_
    · intro ⟨x, y⟩ hxy
      obtain ⟨A, B, hAo, hBo, hxA, hyB, hABW⟩ := isOpen_prod_iff.1 W.isOpen x y hxy
      refine Opens.mem_iSup.2 ⟨⟨A, hAo⟩, Opens.mem_iSup.2 ⟨⟨B, hBo⟩, Opens.mem_iSup.2 ⟨hABW, ?_⟩⟩⟩
      exact ⟨hxA, hyB⟩
    · exact iSup_le fun U ↦ iSup_le fun V ↦ iSup_le fun hUV ↦ hUV
  conv_lhs => rw [hWeq]
  simp_rw [map_iSup]
  change (⨆ (U : Opens X) (V : Opens Y) (_ : (U : Set X) ×ˢ (V : Set Y) ⊆ (W : Set (X × Y))),
      h (U.comap ContinuousMap.fst ⊓ V.comap ContinuousMap.snd)) =
    ⨆ (U : Opens X) (V : Opens Y) (_ : (U : Set X) ×ˢ (V : Set Y) ⊆ (W : Set (X × Y))),
      f U ⊓ g V
  refine iSup_congr fun U ↦ iSup_congr fun V ↦ iSup_congr fun _ ↦ ?_
  rw [map_inf]
  have h1 : h (U.comap ContinuousMap.fst) = f U := congrArg (fun k : FrameHom _ _ ↦ k U) hf
  have h2 : h (V.comap ContinuousMap.snd) = g V := congrArg (fun k : FrameHom _ _ ↦ k V) hg
  rw [h1, h2]

/-- The binary cofan in `Frm.{u}` with legs `Opens.comap fst : Opens X ⟶ Opens (X × Y)` and
`Opens.comap snd : Opens Y ⟶ Opens (X × Y)`. -/
def opensProdCofan (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    BinaryCofan (Frm.of (Opens X)) (Frm.of (Opens Y)) :=
  BinaryCofan.mk
    (Frm.ofHom (Opens.comap ContinuousMap.fst))
    (Frm.ofHom (Opens.comap ContinuousMap.snd))

/-- **HTT Proposition 7.3.1.11 (frame coproduct).** If `X` is locally compact
(Definition `7.3.1.7`), then `Opens (X × Y)` is a binary coproduct of `Opens X` and `Opens Y`
in `Frm.{u}`. -/
def isColimit_opensProdCofan (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) :
    IsColimit (opensProdCofan X Y) :=
  BinaryCofan.IsColimit.mk _
    (fun {_} f g ↦ Frm.ofHom (opensProdFrameDesc hX f.hom g.hom))
    (fun {_} f g ↦ Frm.hom_ext (opensProdFrameDesc_comp_fst hX f.hom g.hom))
    (fun {_} f g ↦ Frm.hom_ext (opensProdFrameDesc_comp_snd hX f.hom g.hom))
    (fun {_} f g m hm₁ hm₂ ↦
      Frm.hom_ext <| opensProdFrameDesc_unique hX f.hom g.hom m.hom
        (congrArg Frm.Hom.hom hm₁) (congrArg Frm.Hom.hom hm₂))

/-- **HTT Proposition 7.3.1.11 (comparison isomorphism in `Frm`).** For locally compact `X` and
any space `Y`, the canonical comparison morphism `P ⟶ Opens (X × Y)` from any binary coproduct
`P` of `Opens X` and `Opens Y` in `Frm.{u}` is an isomorphism. -/
theorem isIso_desc_opensProdCofan {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X)
    (c : BinaryCofan (Frm.of (Opens X)) (Frm.of (Opens Y))) (hc : IsColimit c) :
    IsIso (hc.desc (opensProdCofan X Y)) := by
  change IsIso (hc.coconePointUniqueUpToIso (isColimit_opensProdCofan X Y hX)).hom
  infer_instance

/-- The binary fan in `Locale.{u}` with projections
`topToLocale (X × Y) ⟶ topToLocale X` and `topToLocale (X × Y) ⟶ topToLocale Y`. -/
def opensProdFan (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    BinaryFan (topToLocale.obj (TopCat.of X)) (topToLocale.obj (TopCat.of Y)) :=
  BinaryFan.mk
    (topToLocale.map (TopCat.ofHom ContinuousMap.fst))
    (topToLocale.map (TopCat.ofHom ContinuousMap.snd))

/-- **HTT Proposition 7.3.1.11 (locale product).** If `X` is locally compact
(Definition `7.3.1.7`), then `topToLocale (X × Y)` is a binary product of `topToLocale X`
and `topToLocale Y` in `Locale.{u}`. -/
def isLimit_opensProdFan (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) :
    IsLimit (opensProdFan X Y) :=
  BinaryFan.IsLimit.mk _
    (fun {_} f g ↦
      (Frm.ofHom (opensProdFrameDesc hX f.unop.hom g.unop.hom)).op)
    (fun {_} f g ↦
      Quiver.Hom.unop_inj <| Frm.hom_ext <| opensProdFrameDesc_comp_fst hX f.unop.hom g.unop.hom)
    (fun {_} f g ↦
      Quiver.Hom.unop_inj <| Frm.hom_ext <| opensProdFrameDesc_comp_snd hX f.unop.hom g.unop.hom)
    (fun {_} f g m hm₁ hm₂ ↦
      Quiver.Hom.unop_inj <| Frm.hom_ext <|
        opensProdFrameDesc_unique hX f.unop.hom g.unop.hom m.unop.hom
          (congrArg (fun k ↦ k.unop.hom) hm₁) (congrArg (fun k ↦ k.unop.hom) hm₂))

/-- The frame of opens of a one-point space `PUnit` is initial in `Frm.{u}`. -/
noncomputable def isInitial_opens_punit : IsInitial (Frm.of (Opens PUnit.{u + 1})) :=
  IsInitial.ofUniqueHom
    (fun Q ↦ Frm.ofHom
      { toFun := fun U ↦ by
          classical
          exact if PUnit.unit ∈ U then (⊤ : Q) else ⊥
        map_inf' := fun U V ↦ by
          classical
          by_cases hU : PUnit.unit ∈ U <;> by_cases hV : PUnit.unit ∈ V <;>
            simp [hU, hV]
        map_top' := by
          classical
          simp
        map_sSup' := fun S ↦ by
          classical
          by_cases hS : PUnit.unit ∈ sSup S
          · simp only [hS, ↓reduceIte]
            obtain ⟨U, hUS, hU⟩ := Opens.mem_sSup.1 hS
            refine (top_unique ?_).symm
            calc (⊤ : Q) = (if PUnit.unit ∈ U then (⊤ : Q) else ⊥) := by simp [hU]
              _ ≤ sSup ((fun U : Opens PUnit.{u + 1} ↦
                    if PUnit.unit ∈ U then (⊤ : Q) else ⊥) '' S) :=
                le_sSup ⟨U, hUS, rfl⟩
          · simp only [hS, ↓reduceIte]
            refine (bot_unique (sSup_le ?_)).symm
            rintro _ ⟨U, hUS, rfl⟩
            have hU : PUnit.unit ∉ U := fun h ↦ hS (Opens.mem_sSup.2 ⟨U, hUS, h⟩)
            simp [hU] })
    (fun Q m ↦ by
      classical
      refine Frm.hom_ext <| FrameHom.ext fun U ↦ ?_
      by_cases hU : PUnit.unit ∈ U
      · have hTop : U = ⊤ := by
          ext ⟨⟩
          simp [hU]
        rw [hTop, map_top]
        simp
      · have hBot : U = ⊥ := by
          ext ⟨⟩
          simp [hU]
        rw [hBot, map_bot]
        simp)

/-- The locale of a one-point space `PUnit` is terminal in `Locale.{u}`. -/
noncomputable def isTerminal_topToLocale_punit :
    IsTerminal (topToLocale.obj (TopCat.of PUnit.{u + 1})) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (isInitial_opens_punit.to T.unop).op)
    (fun _ m ↦ Quiver.Hom.unop_inj (isInitial_opens_punit.hom_ext m.unop _))

/-- **HTT Proposition 7.3.1.11 (locale pullback square).** If `X` is locally compact
(Definition `7.3.1.7`), then for any topological space `Y`, the canonical square of locales
```
  topToLocale (X × Y)  ──snd──►  topToLocale Y
          │                            │
         fst                         toPt
          ▼                            ▼
    topToLocale X      ──toPt──► topToLocale PUnit
```
is a pullback diagram in `Locale.{u}`. -/
theorem isPullback_opensProd_locale (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyCompactHTT X) :
    IsPullback
      (topToLocale.map (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X))))
      (topToLocale.map (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))))
      (topToLocale.map (TopCat.ofHom (ContinuousMap.const X PUnit.unit)))
      (topToLocale.map (TopCat.ofHom (ContinuousMap.const Y PUnit.unit))) := by
  refine ⟨⟨isTerminal_topToLocale_punit.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    exact (isLimit_opensProdFan X Y hX).lift (BinaryFan.mk s.fst s.snd)
  · intro s
    exact (isLimit_opensProdFan X Y hX).fac (BinaryFan.mk s.fst s.snd) ⟨WalkingPair.left⟩
  · intro s
    exact (isLimit_opensProdFan X Y hX).fac (BinaryFan.mk s.fst s.snd) ⟨WalkingPair.right⟩
  · intro s m hm₁ hm₂
    refine (isLimit_opensProdFan X Y hX).uniq (BinaryFan.mk s.fst s.snd) m ?_
    rintro ⟨_ | _⟩
    · exact hm₁
    · exact hm₂

end LocaleProducts

end HigherToposTheory
