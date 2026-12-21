module

public import HigherToposTheory.Chapter1.OrderedSimplex
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.WeakContractibility
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Localization.Predicate

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter4.FunctorialCofinalPoset
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter7.CoveringNervePresheaf
import Mathlib.Order.Extension.Linear

/-!
# Cellular Ordered-Simplex Models of Simplicial Presheaves (HTT Lemma 7.1.4.1)

Formalization of the corrected **HTT Lemma 7.1.4.1** (April 9, 2017,
[PDF pp. 716–717](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=716), printed pp. 698–699;
see Hub erratum `#3103` for the empty-subset clause):

Given any poset `B` carrying a bottom element `⊥` and any simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}`
whose value at `⊥` is weakly contractible (`IsWeaklyContractible (F.obj (op ⊥))`), this module
constructs a linearly ordered vertex set `V : Type u` together with a replacement presheaf
`F' : Bᵒᵖ ⥤ SSet.{u}` satisfying four properties:

1. **Sub-constant embedding**: `ι : F' ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)` is a
   monomorphism into the constant presheaf valued at the nerve `orderedSimplex V = nerve V`.
2. **Maximum support on nonempty finite vertex subsets**: each nonempty `V₀ : Finset V` determines
   a greatest element `U : B` characterizing membership `U' ≤ U ↔ orderedSubSimplex V₀ ≤ range (ι.app (op U'))`.
   (Because `orderedSubSimplex ∅ = ⊥` lies inside every fiber, an upper bound for `V₀ = ∅` exists
   precisely when `B` has a greatest element `⊤`; `exists_cellularOrderedSimplexModel` covers all
   nonempty `V₀` over any `[PartialOrder B] [OrderBot B]`, while
   `exists_cellularOrderedSimplexModel_of_orderTop` covers every `V₀ : Finset V` under `[OrderTop B]`.)
3. **Projective cofibrancy**: `F'` is projectively cofibrant in `Bᵒᵖ ⥤ SSet.{u}`, deduced directly
   from (1) and (2) by skeletal induction (`projectiveCofibrant_of_subConstantOrderedSimplex`).
4. **Weak equivalence**: an explicit two-step zigzag `F' ← F'' → F` in
   `diagramWeakEquivalences Bᵒᵖ SSet.{u}` (with respect to `kanQuillenModelCategory`) identifies
   `F'` and `F` in any localization inverting pointwise weak homotopy equivalences.

## Construction Outline

1. **Section 1 (Ordered subsimplices & `(2) ⇒ (3)`)**: Define `orderedSubSimplex V₀` (`Δ^{V₀} ⊆ Δ^V`)
   and prove `projectiveCofibrant_of_subConstantOrderedSimplex_of_boundaryCofib` (and its Kan–Quillen
   specialization `projectiveCofibrant_of_subConstantOrderedSimplex`) by induction on simplex
   dimension.
2. **Section 2 (`ℕ`-step cellular trivial-fibration replacement)**: Build an explicit `ℕ`-stage
   cellular simplicial set `cellularTotalSpace F : SSet.{u}` equipped with a
   simplicial-operator-antitone birth map `cellularBirth` to `B`, whose downward-closed
   sub-presheaf `cellularPresheaf F` maps to `F` by a pointwise trivial Kan fibration
   (`trivialKanFibration_cellularPresheafTo`).
3. **Section 3 (Poset subdivision via HTT Variant 4.2.3.15)**: Push `cellularPresheaf F ⊆ const(Y)`
   through `cofinalPosetFunctor` and extend the partial order on `cofinalPoset Y` to a linear
   order `V = LinearExtension (cofinalPoset Y)` via Szpilrajn's theorem.
4. **Section 4 (Modification at `⊥` & HTT Lemma 7.1.4.1)**: Replace `F''(⊥)` with `Δ^V`,
   verify weak contractibility of `Δ^V` from `IsWeaklyContractible (F.obj (op ⊥))`, and assemble
   `exists_cellularOrderedSimplexModel` and `exists_cellularOrderedSimplexModel_of_orderTop`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial Classical
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Ordered Subsimplices `Δ^{V₀} ⊆ Δ^V` and `(2) ⇒ (3)` -/

/-- For a linearly ordered set `V` and a finite subset `V₀ : Finset V`, `orderedSubSimplex V₀`
is the subcomplex `Δ^{V₀} ⊆ Δ^V` spanned by all simplices of `orderedSimplex V` whose vertices
lie in `V₀`. -/
@[expose] def orderedSubSimplex {V : Type u} [LinearOrder V] (V₀ : Finset V) :
    (orderedSimplex V).Subcomplex where
  obj n := { x | ∀ i, orderedSimplexEquiv n.unop x i ∈ V₀ }
  map f _ hx i := hx (f.unop.toOrderHom i)

@[simp]
theorem mem_orderedSubSimplex_iff {V : Type u} [LinearOrder V] (V₀ : Finset V)
    {n : SimplexCategoryᵒᵖ} (x : (orderedSimplex V).obj n) :
    x ∈ (orderedSubSimplex V₀).obj n ↔ ∀ i, orderedSimplexEquiv n.unop x i ∈ V₀ :=
  Iff.rfl

@[simp]
theorem orderedSubSimplex_empty {V : Type u} [LinearOrder V] :
    orderedSubSimplex (∅ : Finset V) = ⊥ := by
  ext n x
  simp only [mem_orderedSubSimplex_iff, Finset.notMem_empty, Subfunctor.bot_obj,
    Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨0, fun h ↦ h⟩

theorem orderedSubSimplex_mono {V : Type u} [LinearOrder V] {V₀ V₁ : Finset V} (h : V₀ ⊆ V₁) :
    orderedSubSimplex V₀ ≤ orderedSubSimplex V₁ :=
  fun _ _ hx i ↦ h (hx i)

/-- The canonical non-degenerate `(V₀.card - 1)`-simplex of `Δ^V` whose vertices are the elements
of a nonempty finite subset `V₀ : Finset V` in strictly increasing order. -/
private def orderedFinsetSimplex {V : Type u} [LinearOrder V]
    (V₀ : Finset V) (m : ℕ) (hcard : V₀.card = m + 1) :
    (orderedSimplex V) _⦋m⦌ :=
  (orderedSimplexEquiv ⦋m⦌).symm (V₀.orderEmbOfFin hcard).toOrderHom

private theorem orderedFinsetSimplex_apply {V : Type u} [LinearOrder V]
    (V₀ : Finset V) (m : ℕ) (hcard : V₀.card = m + 1) (i : Fin (m + 1)) :
    orderedSimplexEquiv ⦋m⦌ (orderedFinsetSimplex V₀ m hcard) i =
      V₀.orderEmbOfFin hcard i := by
  simp [orderedFinsetSimplex]

private theorem orderedSubSimplex_le_iff_mem_orderedFinsetSimplex {V : Type u} [LinearOrder V]
    (V₀ : Finset V) (m : ℕ) (hcard : V₀.card = m + 1)
    (A : (orderedSimplex V).Subcomplex) :
    orderedSubSimplex V₀ ≤ A ↔ orderedFinsetSimplex V₀ m hcard ∈ A.obj (op ⦋m⦌) := by
  constructor
  · intro hA
    exact hA (op ⦋m⦌) (fun i ↦ by
      rw [orderedFinsetSimplex_apply]
      exact Finset.orderEmbOfFin_mem V₀ hcard i)
  · intro hmem n x hx
    let e := V₀.orderIsoOfFin hcard
    let θ : n.unop ⟶ ⦋m⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun i ↦ e.symm ⟨orderedSimplexEquiv n.unop x i, hx i⟩,
          fun _ _ hij ↦ e.symm.monotone ((orderedSimplexEquiv n.unop x).monotone hij)⟩
    have hx_eq : (orderedSimplex V).map θ.op (orderedFinsetSimplex V₀ m hcard) = x := by
      apply (orderedSimplexEquiv n.unop).injective
      ext i
      rw [orderedSimplexEquiv_map]
      change orderedSimplexEquiv ⦋m⦌ (orderedFinsetSimplex V₀ m hcard) (θ.toOrderHom i) = _
      rw [orderedFinsetSimplex_apply]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨orderedSimplexEquiv n.unop x i, hx i⟩)
    rw [← hx_eq]
    exact A.map θ.op hmem

/-- For a simplex `x` of `orderedSimplex V`, its finite set of vertices. -/
private abbrev simplexVertices {V : Type u} [LinearOrder V] {d : ℕ}
    (x : (orderedSimplex V) _⦋d⦌) : Finset V :=
  Finset.image (orderedSimplexEquiv ⦋d⦌ x) Finset.univ

private theorem simplexVertices_nonempty {V : Type u} [LinearOrder V] {d : ℕ}
    (x : (orderedSimplex V) _⦋d⦌) : (simplexVertices x).Nonempty :=
  ⟨orderedSimplexEquiv ⦋d⦌ x 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

private theorem simplexVertices_card_le {V : Type u} [LinearOrder V] {d : ℕ}
    (x : (orderedSimplex V) _⦋d⦌) : (simplexVertices x).card ≤ d + 1 :=
  Finset.card_image_le.trans (by simp)

private theorem simplexVertices_map_subset {V : Type u} [LinearOrder V] {p d : ℕ}
    (θ : ⦋p⦌ ⟶ ⦋d⦌) (x : (orderedSimplex V) _⦋d⦌) :
    simplexVertices ((orderedSimplex V).map θ.op x) ⊆ simplexVertices x := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (θ.toOrderHom i))

/-- Every simplex of `orderedSimplex V` whose vertex set has cardinality `m + 1` factors through
`orderedFinsetSimplex (simplexVertices x) m` via a unique surjective operator `⦋d⦌ ⟶ ⦋m⦌`. -/
private def orderedSimplexFactor {V : Type u} [LinearOrder V]
    {d m : ℕ} (x : (orderedSimplex V) _⦋d⦌)
    (V₀ : Finset V) (hV₀ : V₀ = simplexVertices x)
    (hcard : V₀.card = m + 1) : ⦋d⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ (V₀.orderIsoOfFin hcard).symm
        ⟨orderedSimplexEquiv ⦋d⦌ x i, hV₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
      fun _ _ hij ↦ (V₀.orderIsoOfFin hcard).symm.monotone
        ((orderedSimplexEquiv ⦋d⦌ x).monotone hij)⟩

private theorem orderedSimplexFactor_map {V : Type u} [LinearOrder V]
    {d m : ℕ} (x : (orderedSimplex V) _⦋d⦌)
    (V₀ : Finset V) (hV₀ : V₀ = simplexVertices x)
    (hcard : V₀.card = m + 1) :
    (orderedSimplex V).map (orderedSimplexFactor x V₀ hV₀ hcard).op
      (orderedFinsetSimplex V₀ m hcard) = x := by
  apply (orderedSimplexEquiv ⦋d⦌).injective
  ext i
  rw [orderedSimplexEquiv_map]
  change orderedSimplexEquiv ⦋m⦌ (orderedFinsetSimplex V₀ m hcard)
    ((orderedSimplexFactor x V₀ hV₀ hcard).toOrderHom i) = _
  rw [orderedFinsetSimplex_apply]
  exact congrArg Subtype.val
    ((V₀.orderIsoOfFin hcard).apply_symm_apply
      ⟨orderedSimplexEquiv ⦋d⦌ x i, hV₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

private theorem orderedSimplexFactor_surjective {V : Type u} [LinearOrder V]
    {d m : ℕ} (x : (orderedSimplex V) _⦋d⦌)
    (V₀ : Finset V) (hV₀ : V₀ = simplexVertices x)
    (hcard : V₀.card = m + 1) :
    Function.Surjective (orderedSimplexFactor x V₀ hV₀ hcard).toOrderHom := by
  intro j
  have hmem : (V₀.orderEmbOfFin hcard j : V) ∈ simplexVertices x := by
    rw [← hV₀]
    exact Finset.orderEmbOfFin_mem V₀ hcard j
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  refine ⟨i, ?_⟩
  apply (V₀.orderIsoOfFin hcard).injective
  apply Subtype.ext
  change (V₀.orderEmbOfFin hcard ((V₀.orderIsoOfFin hcard).symm
    ⟨orderedSimplexEquiv ⦋d⦌ x i, _⟩) : V) = V₀.orderEmbOfFin hcard j
  rw [show (V₀.orderEmbOfFin hcard ((V₀.orderIsoOfFin hcard).symm
      ⟨orderedSimplexEquiv ⦋d⦌ x i, hV₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) : V) =
      orderedSimplexEquiv ⦋d⦌ x i from
    congrArg Subtype.val ((V₀.orderIsoOfFin hcard).apply_symm_apply _)]
  exact hi

private theorem exists_section_orderedSimplexFactor {V : Type u} [LinearOrder V]
    {d m : ℕ} (x : (orderedSimplex V) _⦋d⦌)
    (V₀ : Finset V) (hV₀ : V₀ = simplexVertices x)
    (hcard : V₀.card = m + 1) :
    ∃ s : ⦋m⦌ ⟶ ⦋d⦌, s ≫ orderedSimplexFactor x V₀ hV₀ hcard = 𝟙 ⦋m⦌ := by
  let π := (orderedSimplexFactor x V₀ hV₀ hcard).toOrderHom
  have hsurj := orderedSimplexFactor_surjective x V₀ hV₀ hcard
  let pre : Fin (m + 1) → Finset (Fin (d + 1)) :=
    fun j ↦ Finset.univ.filter (fun i ↦ π i = j)
  have hne : ∀ j, (pre j).Nonempty := fun j ↦ by
    obtain ⟨i, hi⟩ := hsurj j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let sFun : Fin (m + 1) → Fin (d + 1) := fun j ↦ (pre j).min' (hne j)
  have hs_spec : ∀ j, π (sFun j) = j := fun j ↦
    (Finset.mem_filter.mp (Finset.min'_mem (pre j) (hne j))).2
  have hs_mono : Monotone sFun := by
    intro j₁ j₂ hj
    by_contra hlt
    push Not at hlt
    have hle : π (sFun j₂) ≤ π (sFun j₁) := π.monotone hlt.le
    rw [hs_spec, hs_spec] at hle
    have heq : j₁ = j₂ := le_antisymm hj hle
    subst heq
    exact lt_irrefl _ hlt
  refine ⟨SimplexCategory.Hom.mk ⟨sFun, hs_mono⟩, ?_⟩
  ext j
  exact congrArg Fin.val (hs_spec j)

private theorem nat_apply_const_orderedSimplex {B : Type u} [PartialOrder B] {V : Type u}
    [LinearOrder V] {G : Bᵒᵖ ⥤ SSet.{u}}
    (ι : G ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))
    {U₁ U₂ : B} (hU : U₁ ≤ U₂) {d : ℕ} (x : (G.obj (op U₂)) _⦋d⦌) :
    (ι.app (op U₁)).app (op ⦋d⦌) ((G.map (homOfLE hU).op).app (op ⦋d⦌) x) =
      (ι.app (op U₂)).app (op ⦋d⦌) x := by
  have h := ι.naturality (homOfLE hU).op
  exact congrFun (congrArg (fun t ↦ (t.app (op ⦋d⦌) : _ → _)) h) x

/-- Skeletal lifting stage for proving `(2) ⇒ (3)` of HTT Lemma 7.1.4.1. -/
private structure SkeletalLift {B : Type u} [PartialOrder B] {V : Type u} [LinearOrder V]
    {G X Y : Bᵒᵖ ⥤ SSet.{u}}
    (ι : G ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))
    (p : X ⟶ Y) (g : G ⟶ Y) (m : ℕ) where
  val : ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌),
    (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m →
    (X.obj (op U)) _⦋d⦌
  nat_map : ∀ (U : B) {p' d : ℕ} (θ : ⦋p'⦌ ⟶ ⦋d⦌) (x : (G.obj (op U)) _⦋d⦌)
    (hx : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m),
    val U ((G.obj (op U)).map θ.op x)
      ((by
        have hnat : (ι.app (op U)).app (op ⦋p'⦌) ((G.obj (op U)).map θ.op x) =
            (orderedSimplex V).map θ.op ((ι.app (op U)).app (op ⦋d⦌) x) :=
          (ι.app (op U)).naturality_apply θ.op x
        rw [hnat]
        exact (Finset.card_le_card (simplexVertices_map_subset θ _)).trans hx)) =
      (X.obj (op U)).map θ.op (val U x hx)
  nat_res : ∀ {U₁ U₂ : B} (hU : U₁ ≤ U₂) {d : ℕ} (x : (G.obj (op U₂)) _⦋d⦌)
    (hx : (simplexVertices ((ι.app (op U₂)).app (op ⦋d⦌) x)).card ≤ m),
    val U₁ ((G.map (homOfLE hU).op).app (op ⦋d⦌) x)
      ((by rw [nat_apply_const_orderedSimplex ι hU x]; exact hx)) =
      (X.map (homOfLE hU).op).app (op ⦋d⦌) (val U₂ x hx)
  fac : ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
    (hx : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m),
    (p.app (op U)).app (op ⦋d⦌) (val U x hx) = (g.app (op U)).app (op ⦋d⦌) x

/-- **HTT Lemma 7.1.4.1, `(2) ⇒ (3)` (formal deduction of projective cofibrancy).**
Let `B` be a partially ordered set, `V` a linearly ordered set, and `G : Bᵒᵖ ⥤ SSet.{u}` a
simplicial presheaf equipped with a monomorphism `ι : G ⟶ const(Δ^V)`. Assume that for every
nonempty finite subset `V₀ : Finset V`, there exists `U : B` such that
`U' ≤ U ↔ Δ^{V₀} ⊆ G(U')`. Then `⊥ ⟶ G` is a projective cofibration in `Bᵒᵖ ⥤ SSet.{u}`
with respect to any model structure on `SSet.{u}` in which every boundary inclusion
`∂Δ[n] ⟶ Δ[n]` is a cofibration. -/
theorem projectiveCofibrant_of_subConstantOrderedSimplex_of_boundaryCofib
    {B : Type u} [PartialOrder B] {V : Type u} [LinearOrder V]
    [ModelCategory SSet.{u}]
    (hBoundary : ∀ n : ℕ, Cofibration (SSet.boundary.{u} n).ι)
    {G : Bᵒᵖ ⥤ SSet.{u}}
    (ι : G ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hSupp : ∀ V₀ : Finset V, V₀.Nonempty →
      ∃ U : B, ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')))
    {I₀ : Bᵒᵖ ⥤ SSet.{u}} (hI : IsInitial I₀) :
    projectiveCofibrations Bᵒᵖ SSet.{u} (hI.to G) := by
  rw [projectiveCofibrations_iff]
  intro X Y p hp hw
  rw [projectiveFibrations_iff] at hp
  rw [diagramWeakEquivalences_iff] at hw
  have hInj : ∀ (U : B) (d : ℕ), Function.Injective ((ι.app (op U)).app (op ⦋d⦌)) := fun U d ↦
    (mono_iff_injective _).mp inferInstance
  let supp : ∀ (V₀ : Finset V), V₀.Nonempty → B := fun V₀ hV₀ ↦ (hSupp V₀ hV₀).choose
  have hsupp_spec : ∀ (V₀ : Finset V) (hV₀ : V₀.Nonempty) (U' : B),
      U' ≤ supp V₀ hV₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')) :=
    fun V₀ hV₀ ↦ (hSupp V₀ hV₀).choose_spec
  refine ⟨fun {f g} sq ↦ ?_⟩
  let L0 : SkeletalLift ι p g 0 :=
    { val := fun _ _ _ hx ↦
        (Nat.not_lt_zero _
          (Nat.lt_of_lt_of_le (Finset.Nonempty.card_pos (simplexVertices_nonempty _)) hx)).elim
      nat_map := fun _ _ _ _ _ hx ↦
        (Nat.not_lt_zero _
          (Nat.lt_of_lt_of_le (Finset.Nonempty.card_pos (simplexVertices_nonempty _)) hx)).elim
      nat_res := fun _ _ _ hx ↦
        (Nat.not_lt_zero _
          (Nat.lt_of_lt_of_le (Finset.Nonempty.card_pos (simplexVertices_nonempty _)) hx)).elim
      fac := fun _ _ _ hx ↦
        (Nat.not_lt_zero _
          (Nat.lt_of_lt_of_le (Finset.Nonempty.card_pos (simplexVertices_nonempty _)) hx)).elim }
  let step : ∀ {m : ℕ} (Lm : SkeletalLift ι p g m),
      { L' : SkeletalLift ι p g (m + 1) //
        ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
          (hx : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m),
          L'.val U x (hx.trans (Nat.le_succ m)) = Lm.val U x hx } := by
    intro m Lm
    have hGen : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1),
        ∃ σG : (G.obj (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))) _⦋m⦌,
          (ι.app (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).app (op ⦋m⦌) σG =
            orderedFinsetSimplex V₀ m hcard := by
      intro V₀ hcard
      have hne : V₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      have hle := (hsupp_spec V₀ hne (supp V₀ hne)).1 le_rfl
      exact (orderedSubSimplex_le_iff_mem_orderedFinsetSimplex V₀ m hcard _).1 hle
    let σG : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1),
        (G.obj (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))) _⦋m⦌ :=
      fun V₀ hcard ↦ (hGen V₀ hcard).choose
    have hσG : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1),
        (ι.app (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).app (op ⦋m⦌) (σG V₀ hcard) =
          orderedFinsetSimplex V₀ m hcard :=
      fun V₀ hcard ↦ (hGen V₀ hcard).choose_spec
    have hBoundaryCard : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1)
        {d : ℕ} (φ : (Δ[m] : SSet.{u}) _⦋d⦌)
        (hφ : φ ∈ (SSet.boundary.{u} m).obj (op ⦋d⦌)),
        (simplexVertices ((ι.app (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).app (op ⦋d⦌)
          ((G.obj (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).map
            (stdSimplex.objEquiv φ).op (σG V₀ hcard)))).card ≤ m := by
      intro V₀ hcard d φ hφ
      have hne : V₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      let U₀ := supp V₀ hne
      have hnat : (ι.app (op U₀)).app (op ⦋d⦌)
            ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard)) =
          (orderedSimplex V).map (stdSimplex.objEquiv φ).op (orderedFinsetSimplex V₀ m hcard) := by
        rw [(ι.app (op U₀)).naturality_apply, hσG V₀ hcard]
        rfl
      rw [hnat]
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range φ).1 hφ
      let v₀ : V := V₀.orderEmbOfFin hcard j
      have hv₀_mem : v₀ ∈ V₀ := Finset.orderEmbOfFin_mem V₀ hcard j
      have hsub : simplexVertices ((orderedSimplex V).map (stdSimplex.objEquiv φ).op
          (orderedFinsetSimplex V₀ m hcard)) ⊆ V₀.erase v₀ := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        rw [orderedSimplexEquiv_map]
        change V₀.orderEmbOfFin hcard (φ i) ∈ V₀.erase v₀
        refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem V₀ hcard (φ i)⟩
        intro heq
        exact hj ⟨i, (V₀.orderEmbOfFin hcard).injective heq⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv₀_mem, hcard] at hle
      exact hle
    have hLiftCell : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1),
        let hne : V₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
        let U₀ := supp V₀ hne
        ∃ ℓ : (Δ[m] : SSet.{u}) ⟶ X.obj (op U₀),
          (∀ {d : ℕ} (φ : (Δ[m] : SSet.{u}) _⦋d⦌)
            (hφ : φ ∈ (SSet.boundary.{u} m).obj (op ⦋d⦌)),
            ℓ.app (op ⦋d⦌) φ =
              Lm.val U₀ ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard))
                (hBoundaryCard V₀ hcard φ hφ)) ∧
          (∀ {d : ℕ} (φ : (Δ[m] : SSet.{u}) _⦋d⦌),
            (p.app (op U₀)).app (op ⦋d⦌) (ℓ.app (op ⦋d⦌) φ) =
              (g.app (op U₀)).app (op ⦋d⦌)
                ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard))) := by
      intro V₀ hcard
      have hne : V₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      let U₀ := supp V₀ hne
      let α : (∂Δ[m] : SSet.{u}) ⟶ X.obj (op U₀) :=
        { app := fun n ↦ TypeCat.ofHom fun ⟨φ, hφ⟩ ↦
            Lm.val U₀ ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard))
              (hBoundaryCard V₀ hcard φ hφ)
          naturality := fun n₁ n₂ θ ↦ by
            ext ⟨φ, hφ⟩
            change Lm.val U₀
              ((G.obj (op U₀)).map (stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map θ φ)).op (σG V₀ hcard)) _ =
              (X.obj (op U₀)).map θ
                (Lm.val U₀ ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard)) _)
            have hcomp : stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map θ φ) =
                θ.unop ≫ stdSimplex.objEquiv φ := rfl
            have hmap : (G.obj (op U₀)).map (stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map θ φ)).op
                (σG V₀ hcard) =
                (G.obj (op U₀)).map θ
                  ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard)) := by
              rw [hcomp, op_comp, Functor.map_comp]
              rfl
            have hstep := Lm.nat_map U₀ θ.unop
              ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard))
              (hBoundaryCard V₀ hcard φ hφ)
            convert hstep using 2
            · exact hmap
            · rfl }
      let β : (Δ[m] : SSet.{u}) ⟶ Y.obj (op U₀) :=
        { app := fun n ↦ TypeCat.ofHom fun φ ↦
            (g.app (op U₀)).app n ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard))
          naturality := fun n₁ n₂ θ ↦ by
            ext φ
            change (g.app (op U₀)).app n₂
              ((G.obj (op U₀)).map (θ.unop ≫ stdSimplex.objEquiv φ).op (σG V₀ hcard)) =
              (Y.obj (op U₀)).map θ ((g.app (op U₀)).app n₁
                ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard)))
            rw [op_comp, Functor.map_comp]
            exact (g.app (op U₀)).naturality_apply θ _ }
      have hcomm : CommSq α (SSet.boundary.{u} m).ι (p.app (op U₀)) β :=
        ⟨by
          ext n ⟨φ, hφ⟩
          exact Lm.fac U₀ ((G.obj (op U₀)).map (stdSimplex.objEquiv φ).op (σG V₀ hcard))
            (hBoundaryCard V₀ hcard φ hφ)⟩
      have : Cofibration (SSet.boundary.{u} m).ι := hBoundary m
      have : Fibration (p.app (op U₀)) := hp (op U₀)
      have : WeakEquivalence (p.app (op U₀)) := hw (op U₀)
      have hLP : HasLiftingProperty (SSet.boundary.{u} m).ι (p.app (op U₀)) :=
        ModelCategory.cm4b (SSet.boundary.{u} m).ι (p.app (op U₀))
      obtain ⟨⟨sqLift⟩⟩ := hLP.sq_hasLift hcomm
      refine ⟨sqLift.l, ?_, ?_⟩
      · intro d φ hφ
        exact congrFun (congrArg (fun t ↦ (t.app (op ⦋d⦌) : _ → _)) sqLift.fac_left) ⟨φ, hφ⟩
      · intro d φ
        exact congrFun (congrArg (fun t ↦ (t.app (op ⦋d⦌) : _ → _)) sqLift.fac_right) φ
    let cellLift : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1),
        (Δ[m] : SSet.{u}) ⟶ X.obj (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)))) :=
      fun V₀ hcard ↦ (hLiftCell V₀ hcard).choose
    have hcellLift_left : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1)
        {d : ℕ} (φ : (Δ[m] : SSet.{u}) _⦋d⦌)
        (hφ : φ ∈ (SSet.boundary.{u} m).obj (op ⦋d⦌)),
        (cellLift V₀ hcard).app (op ⦋d⦌) φ =
          Lm.val (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)))
            ((G.obj (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).map
              (stdSimplex.objEquiv φ).op (σG V₀ hcard))
            (hBoundaryCard V₀ hcard φ hφ) :=
      fun V₀ hcard ↦ (hLiftCell V₀ hcard).choose_spec.1
    have hcellLift_right : ∀ (V₀ : Finset V) (hcard : V₀.card = m + 1)
        {d : ℕ} (φ : (Δ[m] : SSet.{u}) _⦋d⦌),
        (p.app (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).app (op ⦋d⦌)
            ((cellLift V₀ hcard).app (op ⦋d⦌) φ) =
          (g.app (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).app (op ⦋d⦌)
            ((G.obj (op (supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).map
              (stdSimplex.objEquiv φ).op (σG V₀ hcard)) :=
      fun V₀ hcard ↦ (hLiftCell V₀ hcard).choose_spec.2
    have hSupportOfSimplex : ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
        (hcard : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card = m + 1),
        U ≤ supp (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x))
          (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)) := by
      intro U d x hcard
      let V₀ := simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)
      have hne : V₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      rw [hsupp_spec V₀ hne U, orderedSubSimplex_le_iff_mem_orderedFinsetSimplex V₀ m hcard]
      obtain ⟨s, hs⟩ := exists_section_orderedSimplexFactor
        ((ι.app (op U)).app (op ⦋d⦌) x) V₀ rfl hcard
      refine ⟨(G.obj (op U)).map s.op x, ?_⟩
      rw [(ι.app (op U)).naturality_apply]
      change (orderedSimplex V).map s.op ((ι.app (op U)).app (op ⦋d⦌) x) = _
      rw [← orderedSimplexFactor_map ((ι.app (op U)).app (op ⦋d⦌) x) V₀ rfl hcard]
      change ((orderedSimplex V).map (orderedSimplexFactor _ V₀ rfl hcard).op ≫
          (orderedSimplex V).map s.op) (orderedFinsetSimplex V₀ m hcard) = _
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, hs, op_id, CategoryTheory.Functor.map_id]
      rfl
    have hSimplexEq : ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
        (hcard : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card = m + 1),
        (G.map (homOfLE (hSupportOfSimplex U x hcard)).op).app (op ⦋d⦌)
          ((G.obj (op (supp _ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))))).map
            (orderedSimplexFactor ((ι.app (op U)).app (op ⦋d⦌) x) _ rfl hcard).op
            (σG _ hcard)) = x := by
      intro U d x hcard
      apply hInj U d
      rw [nat_apply_const_orderedSimplex ι (hSupportOfSimplex U x hcard),
        (ι.app _).naturality_apply, hσG _ hcard]
      exact orderedSimplexFactor_map ((ι.app (op U)).app (op ⦋d⦌) x) _ rfl hcard
    let val' : ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌),
        (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m + 1 →
        (X.obj (op U)) _⦋d⦌ :=
      fun U d x hx ↦
        if hle : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m then
          Lm.val U x hle
        else
          have hcard : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card = m + 1 := by omega
          (X.map (homOfLE (hSupportOfSimplex U x hcard)).op).app (op ⦋d⦌)
            ((cellLift _ hcard).app (op ⦋d⦌)
              (stdSimplex.objEquiv.symm
                (orderedSimplexFactor ((ι.app (op U)).app (op ⦋d⦌) x) _ rfl hcard)))
    have hval'_top : ∀ (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
        (hx : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m + 1)
        (V₀ : Finset V) (hV₀ : V₀ = simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x))
        (hcard : V₀.card = m + 1)
        (hU : U ≤ supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m))),
        val' U x hx =
          (X.map (homOfLE hU).op).app (op ⦋d⦌)
            ((cellLift V₀ hcard).app (op ⦋d⦌)
              (stdSimplex.objEquiv.symm
                (orderedSimplexFactor ((ι.app (op U)).app (op ⦋d⦌) x) V₀ hV₀ hcard))) := by
      intro U d x hx V₀ hV₀ hcard hU
      subst hV₀
      simp only [val', show ¬ (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m by omega,
        ↓reduceDIte]
    refine ⟨{
      val := val'
      nat_map := fun U p' d θ x hx ↦ by
        have hnatι : (ι.app (op U)).app (op ⦋p'⦌) ((G.obj (op U)).map θ.op x) =
            (orderedSimplex V).map θ.op ((ι.app (op U)).app (op ⦋d⦌) x) :=
          (ι.app (op U)).naturality_apply θ.op x
        by_cases hle : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m
        · have hle' : (simplexVertices ((ι.app (op U)).app (op ⦋p'⦌)
              ((G.obj (op U)).map θ.op x))).card ≤ m := by
            rw [hnatι]
            exact (Finset.card_le_card (simplexVertices_map_subset θ _)).trans hle
          simp only [val', hle, hle', ↓reduceDIte]
          exact Lm.nat_map U θ x hle
        · have hcard : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card = m + 1 := by omega
          let V₀ := simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)
          have hne : V₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
          let U₀ := supp V₀ hne
          have hU : U ≤ U₀ := hSupportOfSimplex U x hcard
          let π := orderedSimplexFactor ((ι.app (op U)).app (op ⦋d⦌) x) V₀ rfl hcard
          have hRHS : (X.obj (op U)).map θ.op (val' U x hx) =
              (X.map (homOfLE hU).op).app (op ⦋p'⦌)
                ((cellLift V₀ hcard).app (op ⦋p'⦌) (stdSimplex.objEquiv.symm (θ ≫ π))) := by
            simp only [val', hle, ↓reduceDIte]
            rw [← (X.map (homOfLE hU).op).naturality_apply θ.op,
              ← (cellLift V₀ hcard).naturality_apply θ.op]
            rfl
          rw [hRHS]
          by_cases hle' : (simplexVertices ((ι.app (op U)).app (op ⦋p'⦌)
              ((G.obj (op U)).map θ.op x))).card ≤ m
          · simp only [val', hle', ↓reduceDIte]
            have hmemBdry : (stdSimplex.objEquiv.symm (θ ≫ π) : (Δ[m] : SSet.{u}) _⦋p'⦌) ∈
                (SSet.boundary.{u} m).obj (op ⦋p'⦌) := by
              rw [mem_boundary_iff_notMem_range]
              by_contra hall
              push Not at hall
              have hsubV : V₀ ⊆ simplexVertices ((ι.app (op U)).app (op ⦋p'⦌)
                  ((G.obj (op U)).map θ.op x)) := by
                intro v hv
                let j := (V₀.orderIsoOfFin hcard).symm ⟨v, hv⟩
                obtain ⟨i, hi⟩ := hall j
                rw [hnatι]
                refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                rw [orderedSimplexEquiv_map]
                have hfac : orderedSimplexEquiv ⦋d⦌ ((ι.app (op U)).app (op ⦋d⦌) x)
                    (θ.toOrderHom i) = V₀.orderEmbOfFin hcard (π.toOrderHom (θ.toOrderHom i)) := by
                  have h1 := orderedSimplexFactor_map ((ι.app (op U)).app (op ⦋d⦌) x) V₀ rfl hcard
                  have h2 := congrArg (fun s ↦ orderedSimplexEquiv ⦋d⦌ s (θ.toOrderHom i)) h1
                  rw [orderedSimplexEquiv_map] at h2
                  exact h2.symm.trans (orderedFinsetSimplex_apply V₀ m hcard _)
                change orderedSimplexEquiv ⦋d⦌ ((ι.app (op U)).app (op ⦋d⦌) x)
                  (θ.toOrderHom i) = v
                rw [hfac]
                have hi' : π.toOrderHom (θ.toOrderHom i) = j := hi
                rw [hi']
                exact congrArg Subtype.val ((V₀.orderIsoOfFin hcard).apply_symm_apply ⟨v, hv⟩)
              have hcard_ge := Finset.card_le_card hsubV
              have hcardV : V₀.card = m + 1 := hcard
              omega
            rw [hcellLift_left V₀ hcard _ hmemBdry]
            rw [← Lm.nat_res hU]
            congr 1
            have hx_eq := hSimplexEq U x hcard
            rw [← hx_eq]
            have hnatG := (G.map (homOfLE hU).op).naturality_apply θ.op
              ((G.obj (op U₀)).map π.op (σG V₀ hcard))
            rw [← hnatG]
            change (G.map (homOfLE hU).op).app (op ⦋p'⦌)
                (((G.obj (op U₀)).map π.op ≫ (G.obj (op U₀)).map θ.op) (σG V₀ hcard)) =
              (G.map (homOfLE hU).op).app (op ⦋p'⦌)
                ((G.obj (op U₀)).map (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (θ ≫ π))).op
                  (σG V₀ hcard))
            rw [Equiv.apply_symm_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
          · have hsub : simplexVertices ((ι.app (op U)).app (op ⦋p'⦌)
                ((G.obj (op U)).map θ.op x)) ⊆ V₀ := by
              rw [hnatι]
              exact simplexVertices_map_subset θ _
            have hcardV : V₀.card = m + 1 := hcard
            have hcard' : (simplexVertices ((ι.app (op U)).app (op ⦋p'⦌)
                ((G.obj (op U)).map θ.op x))).card = m + 1 := by
              have hle2 := Finset.card_le_card hsub
              omega
            have hV₀' : V₀ = simplexVertices ((ι.app (op U)).app (op ⦋p'⦌)
                ((G.obj (op U)).map θ.op x)) :=
              (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            rw [hval'_top U ((G.obj (op U)).map θ.op x) hcard'.le V₀ hV₀' hcard hU]
            have hfac_eq : orderedSimplexFactor ((ι.app (op U)).app (op ⦋p'⦌)
                ((G.obj (op U)).map θ.op x)) V₀ hV₀' hcard = θ ≫ π := by
              ext i
              change ((V₀.orderIsoOfFin hcard).symm ⟨_, _⟩ : Fin (m + 1)).val =
                ((V₀.orderIsoOfFin hcard).symm ⟨_, _⟩ : Fin (m + 1)).val
              congr 2
              apply Subtype.ext
              change orderedSimplexEquiv ⦋p'⦌ ((ι.app (op U)).app (op ⦋p'⦌)
                  ((G.obj (op U)).map θ.op x)) i =
                orderedSimplexEquiv ⦋d⦌ ((ι.app (op U)).app (op ⦋d⦌) x) (θ.toOrderHom i)
              rw [hnatι, orderedSimplexEquiv_map]
              rfl
            rw [hfac_eq]
      nat_res := fun {U₁ U₂} hU d x hx ↦ by
        have hnat : (ι.app (op U₁)).app (op ⦋d⦌) ((G.map (homOfLE hU).op).app (op ⦋d⦌) x) =
            (ι.app (op U₂)).app (op ⦋d⦌) x := nat_apply_const_orderedSimplex ι hU x
        by_cases hle : (simplexVertices ((ι.app (op U₂)).app (op ⦋d⦌) x)).card ≤ m
        · have hle' : (simplexVertices ((ι.app (op U₁)).app (op ⦋d⦌)
              ((G.map (homOfLE hU).op).app (op ⦋d⦌) x))).card ≤ m := by rw [hnat]; exact hle
          simp only [val', hle, hle', ↓reduceDIte]
          exact Lm.nat_res hU x hle
        · have hcard : (simplexVertices ((ι.app (op U₂)).app (op ⦋d⦌) x)).card = m + 1 := by omega
          let V₀ := simplexVertices ((ι.app (op U₂)).app (op ⦋d⦌) x)
          have hV₀' : V₀ = simplexVertices ((ι.app (op U₁)).app (op ⦋d⦌)
              ((G.map (homOfLE hU).op).app (op ⦋d⦌) x)) := by rw [hnat]
          have hU₂ : U₂ ≤ supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)) :=
            hSupportOfSimplex U₂ x hcard
          have hU₁ : U₁ ≤ supp V₀ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)) := hU.trans hU₂
          rw [hval'_top U₁ _ (by rw [hnat]; exact hx) V₀ hV₀' hcard hU₁,
            hval'_top U₂ x hx V₀ rfl hcard hU₂]
          have hfac_eq : orderedSimplexFactor ((ι.app (op U₁)).app (op ⦋d⦌)
              ((G.map (homOfLE hU).op).app (op ⦋d⦌) x)) V₀ hV₀' hcard =
              orderedSimplexFactor ((ι.app (op U₂)).app (op ⦋d⦌) x) V₀ rfl hcard := by
            ext i
            change ((V₀.orderIsoOfFin hcard).symm ⟨_, _⟩ : Fin (m + 1)).val =
              ((V₀.orderIsoOfFin hcard).symm ⟨_, _⟩ : Fin (m + 1)).val
            congr 2
            apply Subtype.ext
            change orderedSimplexEquiv ⦋d⦌ ((ι.app (op U₁)).app (op ⦋d⦌)
                ((G.map (homOfLE hU).op).app (op ⦋d⦌) x)) i =
              orderedSimplexEquiv ⦋d⦌ ((ι.app (op U₂)).app (op ⦋d⦌) x) i
            rw [hnat]
          rw [hfac_eq]
          have hcomp : (X.map (homOfLE hU₁).op).app (op ⦋d⦌) =
              (X.map (homOfLE hU₂).op).app (op ⦋d⦌) ≫ (X.map (homOfLE hU).op).app (op ⦋d⦌) := by
            have hhom : (homOfLE hU₁).op = (homOfLE hU₂).op ≫ (homOfLE hU).op := rfl
            rw [hhom, Functor.map_comp]
            rfl
          rw [hcomp]
          rfl
      fac := fun U d x hx ↦ by
        by_cases hle : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m
        · simp only [val', hle, ↓reduceDIte]
          exact Lm.fac U x hle
        · have hcard : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card = m + 1 := by omega
          simp only [val', hle, ↓reduceDIte]
          let hU := hSupportOfSimplex U x hcard
          change ((X.map (homOfLE hU).op ≫ p.app (op U)).app (op ⦋d⦌)) _ = _
          rw [p.naturality (homOfLE hU).op]
          change (Y.map (homOfLE hU).op).app (op ⦋d⦌)
            ((p.app _).app (op ⦋d⦌) ((cellLift _ hcard).app (op ⦋d⦌) _)) = _
          rw [hcellLift_right _ hcard, Equiv.apply_symm_apply]
          change ((g.app _ ≫ Y.map (homOfLE hU).op).app (op ⦋d⦌)) _ = _
          rw [← g.naturality (homOfLE hU).op]
          change (g.app (op U)).app (op ⦋d⦌)
            ((G.map (homOfLE hU).op).app (op ⦋d⦌) _) = _
          rw [hSimplexEq U x hcard] },
      fun U d x hx ↦ by simp only [val', hx, ↓reduceDIte]⟩
  let L : ∀ m : ℕ, SkeletalLift ι p g m := fun m ↦
    Nat.rec L0 (fun _ Lm ↦ (step Lm).val) m
  have hL_succ : ∀ (m : ℕ) (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
      (hx : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m),
      (L (m + 1)).val U x (hx.trans (Nat.le_succ m)) = (L m).val U x hx :=
    fun m U d x hx ↦ (step (L m)).property U x hx
  have hL_mono : ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (U : B) {d : ℕ} (x : (G.obj (op U)) _⦋d⦌)
      (hx : (simplexVertices ((ι.app (op U)).app (op ⦋d⦌) x)).card ≤ m₁),
      (L m₂).val U x (hx.trans hm) = (L m₁).val U x hx := by
    intro m₁ m₂ hm
    induction hm with
    | refl => intro _ _ _ _; rfl
    | @step k hk ih =>
      intro U d x hx
      exact (hL_succ k U x (hx.trans hk)).trans (ih U x hx)
  let l : G ⟶ X :=
    { app := fun U ↦
        { app := fun n ↦ TypeCat.ofHom fun x ↦
            (L (n.unop.len + 1)).val U.unop x (simplexVertices_card_le _)
          naturality := fun n₁ n₂ θ ↦ by
            cases n₁ with | op n₁ =>
            cases n₂ with | op n₂ =>
            cases n₁ with | mk d₁ =>
            cases n₂ with | mk d₂ =>
            ext x
            let M := max (d₁ + 1) (d₂ + 1)
            have h1 : d₁ + 1 ≤ M := le_max_left _ _
            have h2 : d₂ + 1 ≤ M := le_max_right _ _
            change (L (d₂ + 1)).val U.unop ((G.obj U).map θ x) (simplexVertices_card_le _) =
              (X.obj U).map θ ((L (d₁ + 1)).val U.unop x (simplexVertices_card_le _))
            rw [← hL_mono h2 U.unop ((G.obj U).map θ x) (simplexVertices_card_le _),
              ← hL_mono h1 U.unop x (simplexVertices_card_le _)]
            exact (L M).nat_map U.unop θ.unop x _ }
      naturality := fun U₁ U₂ f' ↦ by
        ext n x
        cases n with | op n =>
        cases n with | mk d =>
        exact (L (d + 1)).nat_res (leOfHom f'.unop) x (simplexVertices_card_le _) }
  refine ⟨⟨l, hI.hom_ext _ _, ?_⟩⟩
  ext U n x
  exact (L (n.unop.len + 1)).fac U.unop x (simplexVertices_card_le _)

/-- Kan–Quillen specialization of `projectiveCofibrant_of_subConstantOrderedSimplex_of_boundaryCofib`. -/
theorem projectiveCofibrant_of_subConstantOrderedSimplex
    {B : Type u} [PartialOrder B] {V : Type u} [LinearOrder V]
    {G : Bᵒᵖ ⥤ SSet.{u}}
    (ι : G ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hSupp : ∀ V₀ : Finset V, V₀.Nonempty →
      ∃ U : B, ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')))
    {I₀ : Bᵒᵖ ⥤ SSet.{u}} (hI : IsInitial I₀) :
    letI := kanQuillenModelCategory.{u}
    projectiveCofibrations Bᵒᵖ SSet.{u} (hI.to G) := by
  let := kanQuillenModelCategory.{u}
  refine projectiveCofibrant_of_subConstantOrderedSimplex_of_boundaryCofib
    (fun n ↦ by
      rw [cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
      exact monomorphisms.infer_property _)
    ι hSupp hI

/-! ### Section 2: Explicit `ℕ`-Step Cellular Trivial-Fibration Replacement -/

/-- One finite stage of the `ℕ`-step cellular replacement of `F : Bᵒᵖ ⥤ SSet.{u}`:
a simplicial set `Y` equipped with a simplicial-operator-antitone birth map `birth` to `B`
and a compatible map `toF` on the downward-closed sub-presheaf `{ x ∈ Y | U ≤ birth x }`. -/
private structure CellularStage {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) where
  Y : SSet.{u}
  birth : ∀ {d : ℕ}, Y _⦋d⦌ → B
  birth_map : ∀ {m d : ℕ} (θ : ⦋m⦌ ⟶ ⦋d⦌) (x : Y _⦋d⦌),
    birth x ≤ birth (Y.map θ.op x)
  toF : ∀ (U : B) {d : ℕ} (x : Y _⦋d⦌), U ≤ birth x → (F.obj (op U)) _⦋d⦌
  toF_map : ∀ (U : B) {m d : ℕ} (θ : ⦋m⦌ ⟶ ⦋d⦌) (x : Y _⦋d⦌) (h : U ≤ birth x),
    toF U (Y.map θ.op x) (h.trans (birth_map θ x)) = (F.obj (op U)).map θ.op (toF U x h)
  toF_res : ∀ {U V : B} (hUV : V ≤ U) {d : ℕ} (x : Y _⦋d⦌) (h : U ≤ birth x),
    toF V x (hUV.trans h) = (F.map (homOfLE hUV).op).app (op ⦋d⦌) (toF U x h)

private def CellularStage.subcomplex {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) (U : B) : S.Y.Subcomplex where
  obj _ := { x | U ≤ S.birth x }
  map f _ hx := hx.trans (S.birth_map f.unop _)

private def CellularStage.presheaf {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) : Bᵒᵖ ⥤ SSet.{u} where
  obj U := (S.subcomplex U.unop : SSet.{u})
  map f :=
    { app := fun _ ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, (leOfHom f.unop).trans hx⟩
      naturality := fun _ _ _ ↦ by ext x; rfl }
  map_id _ := by ext _ x; rfl
  map_comp _ _ := by ext _ x; rfl

private def CellularStage.toPresheaf {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) : S.presheaf ⟶ F where
  app U :=
    { app := fun _ ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦ S.toF U.unop x hx
      naturality := fun _ _ θ ↦ by
        ext ⟨x, hx⟩
        exact S.toF_map U.unop θ.unop x hx }
  naturality _ _ f := by
    ext _ ⟨x, hx⟩
    exact S.toF_res (leOfHom f.unop) x hx

/-- A boundary lifting problem against `S.toPresheaf : S.presheaf ⟶ F` over some `U : B`. -/
private structure CellularLiftingProblem {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) : Type u where
  U : B
  n : ℕ
  top : (∂Δ[n] : SSet.{u}) ⟶ S.presheaf.obj (op U)
  bot : (Δ[n] : SSet.{u}) ⟶ F.obj (op U)
  comm : top ≫ S.toPresheaf.app (op U) = (SSet.boundary.{u} n).ι ≫ bot

private def CellularStage.zero {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) :
    CellularStage F where
  Y :=
    { obj := fun _ ↦ PEmpty.{u + 1}
      map := fun _ ↦ TypeCat.ofHom fun x ↦ x.elim
      map_id := fun _ ↦ by ext x; exact x.elim
      map_comp := fun _ _ ↦ by ext x; exact x.elim }
  birth := fun x ↦ x.elim
  birth_map := fun _ x ↦ x.elim
  toF := fun _ _ x _ ↦ x.elim
  toF_map := fun _ _ _ _ x _ ↦ x.elim
  toF_res := fun _ _ x _ ↦ x.elim

private def stepObj {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) (n : SimplexCategoryᵒᵖ) : Type u :=
  S.Y.obj n ⊕ Σ (p : CellularLiftingProblem S),
    { φ : (Δ[p.n] : SSet.{u}).obj n // φ ∉ (SSet.boundary.{u} p.n).obj n }

private def stepMapFun {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) {m d : SimplexCategoryᵒᵖ} (θ : m ⟶ d) :
    stepObj S m → stepObj S d := fun x ↦
  match x with
  | Sum.inl y => Sum.inl (S.Y.map θ y)
  | Sum.inr ⟨p, φ, _⟩ =>
    let φ' := (Δ[p.n] : SSet.{u}).map θ φ
    if h' : φ' ∈ (SSet.boundary.{u} p.n).obj d then
      Sum.inl ((p.top.app d ⟨φ', h'⟩).val)
    else
      Sum.inr ⟨p, φ', h'⟩

private def stepBirth {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) {d : ℕ} : stepObj S (op ⦋d⦌) → B := fun x ↦
  match x with
  | Sum.inl y => S.birth y
  | Sum.inr ⟨p, _, _⟩ => p.U

private def stepToF {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) (U : B) {d : ℕ} :
    ∀ (x : stepObj S (op ⦋d⦌)), U ≤ stepBirth S x → (F.obj (op U)) _⦋d⦌ := fun x hx ↦
  match x, hx with
  | Sum.inl y, hy => S.toF U y hy
  | Sum.inr ⟨p, φ, _⟩, hp => (F.map (homOfLE hp).op).app (op ⦋d⦌) (p.bot.app (op ⦋d⦌) φ)

/-- Attach one new cell for every lifting problem `p : CellularLiftingProblem S`. -/
private def CellularStage.step {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    (S : CellularStage F) : CellularStage F where
  Y :=
    { obj := stepObj S
      map := fun θ ↦ TypeCat.ofHom (stepMapFun S θ)
      map_id := fun n ↦ by
        ext x
        rcases x with y | ⟨p, φ, hφ⟩
        · change Sum.inl (S.Y.map (𝟙 n) y) = Sum.inl y
          rw [S.Y.map_id]; rfl
        · change (if h' : (Δ[p.n] : SSet.{u}).map (𝟙 n) φ ∈ (SSet.boundary.{u} p.n).obj n then
            Sum.inl ((p.top.app n ⟨_, h'⟩).val)
          else Sum.inr ⟨p, (Δ[p.n] : SSet.{u}).map (𝟙 n) φ, h'⟩ : stepObj S n) = Sum.inr ⟨p, φ, hφ⟩
          have hId : (Δ[p.n] : SSet.{u}).map (𝟙 n) φ = φ := by
            rw [CategoryTheory.Functor.map_id]; rfl
          have hNot : (Δ[p.n] : SSet.{u}).map (𝟙 n) φ ∉ (SSet.boundary.{u} p.n).obj n := by
            rw [hId]; exact hφ
          simp only [hNot, ↓reduceDIte]
          congr 1
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hId))
      map_comp := fun {n₁ n₂ n₃} θ₁ θ₂ ↦ by
        ext x
        rcases x with y | ⟨p, φ, hφ⟩
        · change Sum.inl (S.Y.map (θ₁ ≫ θ₂) y) = Sum.inl (S.Y.map θ₂ (S.Y.map θ₁ y))
          rw [S.Y.map_comp]; rfl
        · have hφ₂ : (Δ[p.n] : SSet.{u}).map (θ₁ ≫ θ₂) φ =
              (Δ[p.n] : SSet.{u}).map θ₂ ((Δ[p.n] : SSet.{u}).map θ₁ φ) := by
            rw [CategoryTheory.Functor.map_comp]; rfl
          change stepMapFun S (θ₁ ≫ θ₂) (Sum.inr ⟨p, φ, hφ⟩) =
            stepMapFun S θ₂ (stepMapFun S θ₁ (Sum.inr ⟨p, φ, hφ⟩))
          by_cases h₁ : (Δ[p.n] : SSet.{u}).map θ₁ φ ∈ (SSet.boundary.{u} p.n).obj n₂
          · have h₂ : (Δ[p.n] : SSet.{u}).map θ₂ ((Δ[p.n] : SSet.{u}).map θ₁ φ) ∈
                (SSet.boundary.{u} p.n).obj n₃ :=
              (SSet.boundary.{u} p.n).map θ₂ h₁
            simp only [stepMapFun, hφ₂, h₁, h₂, ↓reduceDIte]
            congr 1
            exact congrArg Subtype.val
              (p.top.naturality_apply θ₂ ⟨(Δ[p.n] : SSet.{u}).map θ₁ φ, h₁⟩)
          · by_cases h₂ : (Δ[p.n] : SSet.{u}).map θ₂ ((Δ[p.n] : SSet.{u}).map θ₁ φ) ∈
                (SSet.boundary.{u} p.n).obj n₃
            · simp only [stepMapFun, hφ₂, h₁, h₂, ↓reduceDIte]; rfl
            · simp only [stepMapFun, hφ₂, h₁, h₂, ↓reduceDIte]; rfl }
  birth := stepBirth S
  birth_map := fun {m d} θ x ↦ by
    rcases x with y | ⟨p, φ, hφ⟩
    · exact S.birth_map θ y
    · change p.U ≤ stepBirth S (stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩))
      by_cases h' : (Δ[p.n] : SSet.{u}).map θ.op φ ∈ (SSet.boundary.{u} p.n).obj (op ⦋m⦌)
      · simp only [stepMapFun, h', ↓reduceDIte, stepBirth]
        exact (p.top.app (op ⦋m⦌) ⟨_, h'⟩).property
      · simp only [stepMapFun, h', ↓reduceDIte, stepBirth]
        exact le_rfl
  toF := stepToF S
  toF_map := fun U {m d} θ x hx ↦ by
    rcases x with y | ⟨p, φ, hφ⟩
    · exact S.toF_map U θ y hx
    · by_cases h' : (Δ[p.n] : SSet.{u}).map θ.op φ ∈ (SSet.boundary.{u} p.n).obj (op ⦋m⦌)
      · have hmapEq : stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩) =
            Sum.inl (p.top.app (op ⦋m⦌) ⟨(Δ[p.n] : SSet.{u}).map θ.op φ, h'⟩).val := by
          simp only [stepMapFun, h', ↓reduceDIte]; rfl
        have hLHS : stepToF S U (stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩))
              (hx.trans (by rw [hmapEq]; exact (p.top.app (op ⦋m⦌) ⟨_, h'⟩).property)) =
            S.toF U (p.top.app (op ⦋m⦌) ⟨(Δ[p.n] : SSet.{u}).map θ.op φ, h'⟩).val
              (hx.trans (p.top.app (op ⦋m⦌) ⟨_, h'⟩).property) := by
          generalize_proofs hpf
          revert hpf
          rw [hmapEq]
          intro _
          rfl
        change stepToF S U (stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩)) _ =
          (F.obj (op U)).map θ.op ((F.map (homOfLE hx).op).app (op ⦋d⦌) (p.bot.app (op ⦋d⦌) φ))
        rw [hLHS, S.toF_res hx (p.top.app (op ⦋m⦌) ⟨_, h'⟩).val (p.top.app (op ⦋m⦌) ⟨_, h'⟩).property]
        have hcomm := congrFun (congrArg (fun t ↦ (t.app (op ⦋m⦌) : _ → _)) p.comm) ⟨_, h'⟩
        change (F.map (homOfLE hx).op).app (op ⦋m⦌)
            ((p.top ≫ S.toPresheaf.app (op p.U)).app (op ⦋m⦌) ⟨_, h'⟩) = _
        rw [hcomm]
        change (F.map (homOfLE hx).op).app (op ⦋m⦌)
            (p.bot.app (op ⦋m⦌) ((Δ[p.n] : SSet.{u}).map θ.op φ)) = _
        rw [p.bot.naturality_apply θ.op φ]
        exact (F.map (homOfLE hx).op).naturality_apply θ.op (p.bot.app (op ⦋d⦌) φ)
      · have hmapEq : stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩) =
            Sum.inr ⟨p, (Δ[p.n] : SSet.{u}).map θ.op φ, h'⟩ := by
          simp only [stepMapFun, h', ↓reduceDIte]; rfl
        have hLHS : stepToF S U (stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩))
              (hx.trans (by rw [hmapEq]; exact le_rfl)) =
            (F.map (homOfLE hx).op).app (op ⦋m⦌)
              (p.bot.app (op ⦋m⦌) ((Δ[p.n] : SSet.{u}).map θ.op φ)) := by
          generalize_proofs hpf
          revert hpf
          rw [hmapEq]
          intro _
          rfl
        change stepToF S U (stepMapFun S θ.op (Sum.inr ⟨p, φ, hφ⟩)) _ =
          (F.obj (op U)).map θ.op ((F.map (homOfLE hx).op).app (op ⦋d⦌) (p.bot.app (op ⦋d⦌) φ))
        rw [hLHS, p.bot.naturality_apply θ.op φ]
        exact (F.map (homOfLE hx).op).naturality_apply θ.op (p.bot.app (op ⦋d⦌) φ)
  toF_res := fun {U V} hUV {d} x hx ↦ by
    rcases x with y | ⟨p, φ, hφ⟩
    · exact S.toF_res hUV y hx
    · change (F.map (homOfLE (hUV.trans hx)).op).app (op ⦋d⦌) (p.bot.app (op ⦋d⦌) φ) =
        (F.map (homOfLE hUV).op).app (op ⦋d⦌)
          ((F.map (homOfLE hx).op).app (op ⦋d⦌) (p.bot.app (op ⦋d⦌) φ))
      have hhom : (homOfLE (hUV.trans hx)).op = (homOfLE hx).op ≫ (homOfLE hUV).op := rfl
      rw [hhom, Functor.map_comp]
      rfl

private def cellularStage {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) (k : ℕ) :
    CellularStage F :=
  match k with
  | 0 => CellularStage.zero F
  | k + 1 => (cellularStage F k).step

/-- Canonical `ℕ`-graded simplices of the union `⋃_{k : ℕ} (cellularStage F k).Y`:
every simplex has a unique birth stage `k : ℕ`, lifting problem `p` at stage `k`, and
non-boundary simplex `φ` of `Δ[p.n]`. -/
private abbrev TotalSimplex {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u})
    (n : SimplexCategoryᵒᵖ) : Type u :=
  Σ (k : ℕ) (p : CellularLiftingProblem (cellularStage F k)),
    { φ : (Δ[p.n] : SSet.{u}).obj n // φ ∉ (SSet.boundary.{u} p.n).obj n }

private def unpackStage {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : (cellularStage F k).Y.obj n) : TotalSimplex F n :=
  match k, x with
  | 0, x => x.elim
  | _ + 1, Sum.inl y => unpackStage y
  | k + 1, Sum.inr ⟨p, φ, hφ⟩ => ⟨k, p, φ, hφ⟩

private theorem unpackStage_fst_lt {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}} :
    ∀ {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : (cellularStage F k).Y.obj n),
      (unpackStage x).1 < k := by
  intro k
  induction k with
  | zero => intro _ x; exact x.elim
  | succ k ih =>
    intro n x
    rcases x with y | ⟨p, φ, hφ⟩
    · exact Nat.lt_succ_of_lt (ih y)
    · exact Nat.lt_succ_self k

private def packStage {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}}
    {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : TotalSimplex F n) (h : x.1 < k) :
    (cellularStage F k).Y.obj n :=
  match k, h with
  | 0, h => (Nat.not_lt_zero _ h).elim
  | k + 1, h =>
    if heq : x.1 = k then
      Sum.inr (heq ▸ x.2)
    else
      Sum.inl (packStage x (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) heq))

private theorem unpack_packStage {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}} :
    ∀ {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : TotalSimplex F n) (h : x.1 < k),
      unpackStage (packStage x h) = x := by
  intro k
  induction k with
  | zero => intro _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro n ⟨j, p, φ, hφ⟩ h
    by_cases heq : j = k
    · subst heq
      simp [packStage, unpackStage]
    · simp only [packStage, heq, ↓reduceDIte, unpackStage]
      exact ih ⟨j, p, φ, hφ⟩ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) heq)

private theorem unpackStage_birth {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}} :
    ∀ {k : ℕ} {d : ℕ} (x : (cellularStage F k).Y _⦋d⦌),
      (cellularStage F k).birth x = (unpackStage x).2.1.U := by
  intro k
  induction k with
  | zero => intro _ x; exact x.elim
  | succ k ih =>
    intro d x
    rcases x with y | ⟨p, φ, hφ⟩
    · exact ih y
    · rfl

private theorem unpackStage_toF {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}} :
    ∀ {k : ℕ} (U : B) {d : ℕ} (x : (cellularStage F k).Y _⦋d⦌)
      (hx : U ≤ (cellularStage F k).birth x),
      (cellularStage F k).toF U x hx =
        (F.map (homOfLE (unpackStage_birth x ▸ hx)).op).app (op ⦋d⦌)
          ((unpackStage x).2.1.bot.app (op ⦋d⦌) (unpackStage x).2.2.val) := by
  intro k
  induction k with
  | zero => intro _ _ x _; exact x.elim
  | succ k ih =>
    intro U d x hx
    rcases x with y | ⟨p, φ, hφ⟩
    · exact ih U y hx
    · rfl

private def totalMapFun {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u})
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : TotalSimplex F n₁) : TotalSimplex F n₂ :=
  match x with
  | ⟨k, p, φ, _⟩ =>
    if h' : (Δ[p.n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} p.n).obj n₂ then
      unpackStage (p.top.app n₂ ⟨_, h'⟩).val
    else
      ⟨k, p, (Δ[p.n] : SSet.{u}).map θ φ, h'⟩

private theorem unpackStage_map {B : Type u} [PartialOrder B] {F : Bᵒᵖ ⥤ SSet.{u}} :
    ∀ {k : ℕ} {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : (cellularStage F k).Y.obj n₁),
      unpackStage ((cellularStage F k).Y.map θ x) = totalMapFun F θ (unpackStage x) := by
  intro k
  induction k with
  | zero => intro _ _ _ x; exact x.elim
  | succ k ih =>
    intro n₁ n₂ θ x
    rcases x with y | ⟨p, φ, hφ⟩
    · exact ih θ y
    · change unpackStage (k := k + 1) (stepMapFun (cellularStage F k) θ (Sum.inr ⟨p, φ, hφ⟩)) =
        totalMapFun F θ ⟨k, p, φ, hφ⟩
      by_cases h' : (Δ[p.n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} p.n).obj n₂
      · simp only [stepMapFun, totalMapFun, h', ↓reduceDIte, unpackStage]
      · simp only [stepMapFun, totalMapFun, h', ↓reduceDIte, unpackStage]

/-- The cellular total simplicial set `Y = ⋃_{k : ℕ} Y_k` of HTT Lemma 7.1.4.1 for `F`. -/
def cellularTotalSpace {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj n := TotalSimplex F n
  map θ := TypeCat.ofHom (totalMapFun F θ)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with ⟨k, p, φ, hφ⟩
    have hId : (Δ[p.n] : SSet.{u}).map (𝟙 n) φ = φ := by
      rw [CategoryTheory.Functor.map_id]; rfl
    have hNot : (Δ[p.n] : SSet.{u}).map (𝟙 n) φ ∉ (SSet.boundary.{u} p.n).obj n := by
      rw [hId]; exact hφ
    change totalMapFun F (𝟙 n) ⟨k, p, φ, hφ⟩ = ⟨k, p, φ, hφ⟩
    simp only [totalMapFun, hNot, ↓reduceDIte]
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hId))))
  map_comp {n₁ n₂ n₃} θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext
    intro x
    change totalMapFun F (θ₁ ≫ θ₂) x = totalMapFun F θ₂ (totalMapFun F θ₁ x)
    let y : (cellularStage F (x.1 + 1)).Y.obj n₁ := packStage x (Nat.lt_succ_self _)
    have hy : unpackStage y = x := unpack_packStage x (Nat.lt_succ_self _)
    have h1 := unpackStage_map (θ₁ ≫ θ₂) y
    have h2 := unpackStage_map θ₁ y
    have h3 := unpackStage_map θ₂ ((cellularStage F (x.1 + 1)).Y.map θ₁ y)
    rw [(cellularStage F (x.1 + 1)).Y.map_comp] at h1
    rw [hy] at h1 h2
    rw [← h1]
    change unpackStage ((cellularStage F (x.1 + 1)).Y.map θ₂
        ((cellularStage F (x.1 + 1)).Y.map θ₁ y)) =
      totalMapFun F θ₂ (totalMapFun F θ₁ x)
    rw [h3, h2]

private theorem cellularTotalSpace_map_stage_le {B : Type u} [PartialOrder B]
    {F : Bᵒᵖ ⥤ SSet.{u}} {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂)
    (x : (cellularTotalSpace F).obj n₁) :
    ((cellularTotalSpace F).map θ x).1 ≤ x.1 := by
  rcases x with ⟨k, p, φ, hφ⟩
  change (totalMapFun F θ ⟨k, p, φ, hφ⟩).1 ≤ k
  by_cases h' : (Δ[p.n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} p.n).obj n₂
  · simp only [totalMapFun, h', ↓reduceDIte]
    exact (unpackStage_fst_lt _).le
  · simp only [totalMapFun, h', ↓reduceDIte]
    exact le_rfl

/-- The birth open `cellularBirth F x : B` of a simplex `x` of `cellularTotalSpace F`. -/
def cellularBirth {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u})
    {n : SimplexCategoryᵒᵖ} (x : (cellularTotalSpace F).obj n) : B :=
  x.2.1.U

theorem cellularBirth_map_le {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u})
    {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : (cellularTotalSpace F).obj n₁) :
    cellularBirth F x ≤ cellularBirth F ((cellularTotalSpace F).map θ x) := by
  cases n₂ with | op n₂ =>
  cases n₂ with | mk d₂ =>
  rcases x with ⟨k, p, φ, hφ⟩
  change p.U ≤ (totalMapFun F θ ⟨k, p, φ, hφ⟩).2.1.U
  by_cases h' : (Δ[p.n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} p.n).obj (op ⦋d₂⦌)
  · have hEq : totalMapFun F θ ⟨k, p, φ, hφ⟩ =
        unpackStage (p.top.app (op ⦋d₂⦌) ⟨(Δ[p.n] : SSet.{u}).map θ φ, h'⟩).val := by
      change (if h : _ then _ else _) = _; simp only [h', ↓reduceDIte]
    rw [hEq, ← unpackStage_birth]
    exact (p.top.app (op ⦋d₂⦌) ⟨_, h'⟩).property
  · have hEq : totalMapFun F θ ⟨k, p, φ, hφ⟩ =
        ⟨k, p, (Δ[p.n] : SSet.{u}).map θ φ, h'⟩ := by
      change (if h : _ then _ else _) = _; simp only [h', ↓reduceDIte]
    rw [hEq]

/-- The downward-closed cellular subcomplex `A(U) ⊆ cellularTotalSpace F` at `U : B`. -/
def cellularSubcomplex {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) (U : B) :
    (cellularTotalSpace F).Subcomplex where
  obj _ := { x | U ≤ cellularBirth F x }
  map θ _ hx := hx.trans (cellularBirth_map_le F θ _)

/-- The cellular simplicial presheaf `A : Bᵒᵖ ⥤ SSet.{u}` with `A(U) = cellularSubcomplex F U`. -/
def cellularPresheaf {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) : Bᵒᵖ ⥤ SSet.{u} where
  obj U := (cellularSubcomplex F U.unop : SSet.{u})
  map f :=
    { app := fun _ ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, (leOfHom f.unop).trans hx⟩
      naturality := fun _ _ _ ↦ by ext x; rfl }
  map_id _ := by ext _ x; rfl
  map_comp _ _ := by ext _ x; rfl

/-- The canonical natural transformation `cellularPresheaf F ⟶ F`. -/
def cellularPresheafTo {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) :
    cellularPresheaf F ⟶ F where
  app U :=
    { app := fun n ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦
        (F.map (homOfLE hx).op).app n (x.2.1.bot.app n x.2.2.val)
      naturality := fun n₁ n₂ θ ↦ by
        cases n₁ with | op n₁ =>
        cases n₂ with | op n₂ =>
        cases n₁ with | mk d₁ =>
        cases n₂ with | mk d₂ =>
        ext ⟨⟨k, p, φ, hφ⟩, hx⟩
        let y : (cellularStage F (k + 1)).Y _⦋d₁⦌ := Sum.inr ⟨p, φ, hφ⟩
        have hy_birth : U.unop ≤ (cellularStage F (k + 1)).birth y := hx
        have hstep := (cellularStage F (k + 1)).toF_map U.unop θ.unop y hy_birth
        have hLHS := unpackStage_toF U.unop ((cellularStage F (k + 1)).Y.map θ.unop.op y)
          (hy_birth.trans ((cellularStage F (k + 1)).birth_map θ.unop y))
        rw [hLHS] at hstep
        have hMap : totalMapFun F θ ⟨k, p, φ, hφ⟩ =
            unpackStage ((cellularStage F (k + 1)).Y.map θ y) := (unpackStage_map θ y).symm
        have htrans : ∀ (a b : TotalSimplex F (op ⦋d₂⦌)) (_ : a = b)
            (ha : U.unop ≤ a.2.1.U) (hb : U.unop ≤ b.2.1.U),
            (F.map (homOfLE ha).op).app (op ⦋d₂⦌) (a.2.1.bot.app (op ⦋d₂⦌) a.2.2.val) =
            (F.map (homOfLE hb).op).app (op ⦋d₂⦌) (b.2.1.bot.app (op ⦋d₂⦌) b.2.2.val) := by
          rintro a _ rfl _ _; rfl
        change (F.map (homOfLE _).op).app (op ⦋d₂⦌)
            ((totalMapFun F θ ⟨k, p, φ, hφ⟩).2.1.bot.app (op ⦋d₂⦌)
              (totalMapFun F θ ⟨k, p, φ, hφ⟩).2.2.val) =
          (F.obj U).map θ ((F.map (homOfLE hx).op).app (op ⦋d₁⦌) (p.bot.app (op ⦋d₁⦌) φ))
        exact (htrans _ _ hMap _ _).trans hstep }
  naturality _ _ f := by
    ext n ⟨x, hx⟩
    change (F.map (homOfLE ((leOfHom f.unop).trans hx)).op).app n _ =
      (F.map f).app n ((F.map (homOfLE hx).op).app n _)
    have hhom : (homOfLE ((leOfHom f.unop).trans hx)).op = (homOfLE hx).op ≫ f := rfl
    rw [hhom, Functor.map_comp]
    rfl

/-- Every component `(cellularPresheafTo F).app (op U)` has the right lifting property against
all boundary inclusions `∂Δ[n] ⟶ Δ[n]` (i.e., is a trivial Kan fibration). -/
theorem trivialKanFibration_cellularPresheafTo {B : Type u} [PartialOrder B]
    (F : Bᵒᵖ ⥤ SSet.{u}) (U : B) :
    SSet.modelCategoryQuillen.I.{u}.rlp ((cellularPresheafTo F).app (op U)) := by
  intro A C i hi
  rcases hi with ⟨n⟩
  refine ⟨fun {α β} sq ↦ ?_⟩
  have hBound : ∃ k : ℕ, ∀ {m : SimplexCategoryᵒᵖ} (s : (∂Δ[n] : SSet.{u}).obj m),
      (α.app m s).val.1 < k := by
    cases n with
    | zero =>
      refine ⟨0, fun {m} ⟨s, hs⟩ ↦ ?_⟩
      rw [boundary_zero] at hs
      exact hs.elim
    | succ n =>
      let faceStage : Fin (n + 2) → ℕ := fun j ↦
        (α.app (op ⦋n⦌) ((boundary.ι j).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))).val.1
      refine ⟨1 + Finset.univ.sup faceStage, fun {m} ⟨s, hs⟩ ↦ ?_⟩
      cases m with | op m =>
      cases m with | mk d =>
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s).1 hs
      have hsFace : s ∈ (stdSimplex.face.{u} ({j}ᶜ : Finset (Fin (n + 2)))).obj (op ⦋d⦌) := by
        rw [stdSimplex.mem_face_iff]
        intro b
        rw [Finset.mem_compl, Finset.mem_singleton]
        exact fun heq ↦ hj ⟨b, heq⟩
      let φ : (Δ[n] : SSet.{u}) _⦋d⦌ :=
        (stdSimplex.faceSingletonComplIso.{u} j).inv.app (op ⦋d⦌) ⟨s, hsFace⟩
      let θ : ⦋d⦌ ⟶ ⦋n⦌ := stdSimplex.objEquiv φ
      have hφ_eq : (Δ[n] : SSet.{u}).map θ.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = φ := by
        apply stdSimplex.objEquiv.injective
        change θ ≫ 𝟙 ⦋n⦌ = stdSimplex.objEquiv φ
        rw [Category.comp_id]
      have hfactor : (∂Δ[n + 1] : SSet.{u}).map θ.op
            ((boundary.ι j).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = ⟨s, hs⟩ := by
        have hnatι := (boundary.ι j).naturality_apply θ.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
        rw [← hnatι, hφ_eq]
        have hcomp := congrFun (congrArg (fun t ↦ (t.app (op ⦋d⦌) : _ → _))
          (boundary.faceSingletonComplIso_inv_ι.{u} j)) ⟨s, hsFace⟩
        exact hcomp
      have hnat := congrArg (fun z : ((cellularPresheaf F).obj (op U)).obj (op ⦋d⦌) ↦ z.val.1)
        (α.naturality_apply θ.op
          ((boundary.ι j).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))))
      rw [hfactor] at hnat
      have hle1 : (α.app (op ⦋d⦌) ⟨s, hs⟩).val.1 ≤ faceStage j := by
        rw [hnat]
        exact cellularTotalSpace_map_stage_le θ.op _
      have hle2 : faceStage j ≤ Finset.univ.sup faceStage :=
        Finset.le_sup (Finset.mem_univ j)
      omega
  obtain ⟨k, hk⟩ := hBound
  have hUnpackInj : ∀ {m : SimplexCategoryᵒᵖ} {a b : (cellularStage F k).Y.obj m},
      unpackStage a = unpackStage b → a = b := by
    clear hk α β sq
    induction k with
    | zero => intro _ a _ _; exact a.elim
    | succ k ih =>
      intro m a b hab
      rcases a with a | ⟨pa, φa, hφa⟩ <;> rcases b with b | ⟨pb, φb, hφb⟩
      · exact congrArg Sum.inl (ih hab)
      · exfalso
        have hlt := unpackStage_fst_lt a
        have heq := congrArg Sigma.fst hab
        exact (Nat.ne_of_lt hlt) heq
      · exfalso
        have hlt := unpackStage_fst_lt b
        have heq := congrArg Sigma.fst hab
        exact (Nat.ne_of_lt hlt) heq.symm
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp hab).2)
  let αk : (∂Δ[n] : SSet.{u}) ⟶ (cellularStage F k).presheaf.obj (op U) :=
    { app := fun m ↦ TypeCat.ofHom fun s ↦
        ⟨packStage (α.app m s).val (hk s), by
          cases m with | op m =>
          cases m with | mk d =>
          change U ≤ (cellularStage F k).birth (packStage (α.app (op ⦋d⦌) s).val (hk s))
          rw [unpackStage_birth]
          rw [unpack_packStage (α.app (op ⦋d⦌) s).val (hk s)]
          exact (α.app (op ⦋d⦌) s).property⟩
      naturality := fun m₁ m₂ θ ↦ by
        ext s
        apply Subtype.ext
        apply hUnpackInj
        let x₁ : TotalSimplex F m₁ := (α.app m₁ s).val
        let x₂ : TotalSimplex F m₂ := (α.app m₂ ((∂Δ[n] : SSet.{u}).map θ s)).val
        have hx₁ : unpackStage (packStage x₁ (hk s)) = x₁ := unpack_packStage x₁ (hk s)
        have hx₂ : unpackStage (packStage x₂ (hk _)) = x₂ := unpack_packStage x₂ (hk _)
        have hnat : x₂ = totalMapFun F θ x₁ := congrArg Subtype.val (α.naturality_apply θ s)
        have hmap : unpackStage ((cellularStage F k).Y.map θ (packStage x₁ (hk s))) =
            totalMapFun F θ x₁ :=
          (unpackStage_map θ (packStage x₁ (hk s))).trans (congrArg (totalMapFun F θ) hx₁)
        exact hx₂.trans (hnat.trans hmap.symm) }
  have hcomm_k : αk ≫ (cellularStage F k).toPresheaf.app (op U) =
      (SSet.boundary.{u} n).ι ≫ β := by
    ext m s
    cases m with | op m =>
    cases m with | mk d =>
    let x : TotalSimplex F (op ⦋d⦌) := (α.app (op ⦋d⦌) s).val
    change (cellularStage F k).toF U (packStage x (hk s)) _ = β.app (op ⦋d⦌) s.val
    have hu : unpackStage (packStage x (hk s)) = x := unpack_packStage x (hk s)
    have hsq : (F.map (homOfLE (α.app (op ⦋d⦌) s).property).op).app (op ⦋d⦌)
        (x.2.1.bot.app (op ⦋d⦌) x.2.2.val) = β.app (op ⦋d⦌) s.val :=
      congrFun (congrArg (fun t ↦ (t.app (op ⦋d⦌) : _ → _)) sq.w) s
    have htrans : ∀ (a b : TotalSimplex F (op ⦋d⦌)) (_ : a = b)
        (ha : U ≤ a.2.1.U) (hb : U ≤ b.2.1.U),
        (F.map (homOfLE ha).op).app (op ⦋d⦌) (a.2.1.bot.app (op ⦋d⦌) a.2.2.val) =
        (F.map (homOfLE hb).op).app (op ⦋d⦌) (b.2.1.bot.app (op ⦋d⦌) b.2.2.val) := by
      rintro a _ rfl _ _; rfl
    exact (unpackStage_toF U (packStage x (hk s)) _).trans ((htrans _ _ hu _ _).trans hsq)
  let p₀ : CellularLiftingProblem (cellularStage F k) :=
    { U := U, n := n, top := αk, bot := β, comm := hcomm_k }
  let ℓ : (Δ[n] : SSet.{u}) ⟶ (cellularPresheaf F).obj (op U) :=
    { app := fun m ↦ TypeCat.ofHom fun φ ↦
        if hφ : φ ∈ (SSet.boundary.{u} n).obj m then
          α.app m ⟨φ, hφ⟩
        else
          ⟨⟨k, p₀, φ, hφ⟩, le_rfl⟩
      naturality := fun m₁ m₂ θ ↦ by
        ext φ
        apply Subtype.ext
        by_cases h₁ : φ ∈ (SSet.boundary.{u} n).obj m₁
        · have h₂ : (Δ[n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} n).obj m₂ :=
            (SSet.boundary.{u} n).map θ h₁
          change (if hφ : (Δ[n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} n).obj m₂ then
            α.app m₂ ⟨_, hφ⟩ else _).val =
            totalMapFun F θ (if hφ : φ ∈ (SSet.boundary.{u} n).obj m₁ then
              α.app m₁ ⟨φ, hφ⟩ else _).val
          simp only [h₁, h₂, ↓reduceDIte]
          exact congrArg Subtype.val (α.naturality_apply θ ⟨φ, h₁⟩)
        · by_cases h₂ : (Δ[n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} n).obj m₂
          · change (if hφ : (Δ[n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} n).obj m₂ then
              α.app m₂ ⟨_, hφ⟩ else _).val =
              totalMapFun F θ (if hφ : φ ∈ (SSet.boundary.{u} n).obj m₁ then
                α.app m₁ ⟨φ, hφ⟩ else ⟨⟨k, p₀, φ, hφ⟩, le_rfl⟩).val
            simp only [h₁, h₂, ↓reduceDIte, totalMapFun, p₀, αk]
            exact (unpack_packStage (α.app m₂ ⟨(Δ[n] : SSet.{u}).map θ φ, h₂⟩).val _).symm
          · change (if hφ : (Δ[n] : SSet.{u}).map θ φ ∈ (SSet.boundary.{u} n).obj m₂ then
              α.app m₂ ⟨_, hφ⟩ else ⟨⟨k, p₀, _, hφ⟩, le_rfl⟩).val =
              totalMapFun F θ (if hφ : φ ∈ (SSet.boundary.{u} n).obj m₁ then
                α.app m₁ ⟨φ, hφ⟩ else ⟨⟨k, p₀, φ, hφ⟩, le_rfl⟩).val
            simp only [h₁, h₂, ↓reduceDIte, totalMapFun, p₀]; rfl }
  refine ⟨⟨ℓ, ?_, ?_⟩⟩
  · ext m ⟨φ, hφ⟩
    change (if h' : φ ∈ (SSet.boundary.{u} n).obj m then α.app m ⟨φ, h'⟩ else _) = α.app m ⟨φ, hφ⟩
    simp only [hφ, ↓reduceDIte]
  · ext m φ
    by_cases hφ : φ ∈ (SSet.boundary.{u} n).obj m
    · change ((cellularPresheafTo F).app (op U)).app m
        (if h' : φ ∈ (SSet.boundary.{u} n).obj m then α.app m ⟨φ, h'⟩ else _) = β.app m φ
      simp only [hφ, ↓reduceDIte]
      exact congrFun (congrArg (fun t ↦ (t.app m : _ → _)) sq.w) ⟨φ, hφ⟩
    · change ((cellularPresheafTo F).app (op U)).app m
        (if h' : φ ∈ (SSet.boundary.{u} n).obj m then _ else ⟨⟨k, p₀, φ, h'⟩, le_rfl⟩) = β.app m φ
      simp only [hφ, ↓reduceDIte]
      change (F.map (𝟙 (op U))).app m (β.app m φ) = β.app m φ
      rw [F.map_id]
      rfl

/-- `cellularPresheafTo F : cellularPresheaf F ⟶ F` is a pointwise weak homotopy equivalence. -/
theorem diagramWeakEquivalence_cellularPresheafTo {B : Type u} [PartialOrder B]
    (F : Bᵒᵖ ⥤ SSet.{u}) :
    letI := kanQuillenModelCategory.{u}
    diagramWeakEquivalences Bᵒᵖ SSet.{u} (cellularPresheafTo F) := by
  let := kanQuillenModelCategory.{u}
  rw [diagramWeakEquivalences_iff]
  intro U
  rw [weakEquivalence_iff]
  have hrlp := trivialKanFibration_cellularPresheafTo F U.unop
  have hrlpMono : (monomorphisms SSet.{u}).rlp ((cellularPresheafTo F).app U) := by
    rw [SSet.rlp_monomorphisms]
    exact hrlp
  let : Fibration ((cellularPresheafTo F).app U) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hrlpMono)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hrlpMono

/-! ### Section 3: Poset Subdivision via HTT Variant 4.2.3.15 & Szpilrajn Linearization -/

/-- Birth element of a simplex `c` of `nerve (CategoryOfSimplices Y)` (the birth of its last
simplex, which is minimal among all simplices in the chain). -/
private def birthCosNerve {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    {p : ℕ} (c : ComposableArrows (CategoryOfSimplices Y) p) : B :=
  birth (SSet.yonedaEquiv (c.obj (Fin.last p)).simplex)

private theorem birthCosNerve_le_obj {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x))
    {p : ℕ} (c : ComposableArrows (CategoryOfSimplices Y) p) (i : Fin (p + 1)) :
    birthCosNerve birth c ≤ birth (SSet.yonedaEquiv (c.obj i).simplex) := by
  let f : c.obj i ⟶ c.obj (Fin.last p) := c.map (homOfLE (Fin.le_last i))
  let α : ⦋(c.obj i).dim⦌ ⟶ ⦋(c.obj (Fin.last p)).dim⦌ :=
    SSet.stdSimplex.fullyFaithful.preimage f.hom.left
  have hα : SSet.stdSimplex.map α = f.hom.left :=
    SSet.stdSimplex.fullyFaithful.map_preimage _
  have hw : SSet.stdSimplex.map α ≫ (c.obj (Fin.last p)).simplex = (c.obj i).simplex := by
    rw [hα, CategoryOfSimplices.w]
  have heq : Y.map α.op (SSet.yonedaEquiv (c.obj (Fin.last p)).simplex) =
      SSet.yonedaEquiv (c.obj i).simplex := by
    have := SSet.yonedaEquiv_naturality α (c.obj (Fin.last p)).simplex
    rw [hw] at this
    exact this
  rw [← heq]
  exact hbirth α.op _

private theorem birthCosNerve_map_le {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x))
    {q p : ℕ} (α : ⦋q⦌ ⟶ ⦋p⦌) (c : ComposableArrows (CategoryOfSimplices Y) p) :
    birthCosNerve birth c ≤
      birthCosNerve birth ((nerve (CategoryOfSimplices Y)).map α.op c) :=
  birthCosNerve_le_obj birth hbirth c (α.toOrderHom (Fin.last q))

/-- Birth element of a simplex `z` of `cofinalPosetShape Y` (the birth of its `0`-th object
in the opposite injective simplex category). -/
private def birthShape {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    {q : ℕ} (z : ComposableArrows (InjectiveSimplexCategory (nerve (CategoryOfSimplices Y)))ᵒᵖ q) :
    B :=
  birthCosNerve birth (SSet.yonedaEquiv (z.obj 0).unop.obj.simplex)

private theorem birthShape_le_obj {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x))
    {q : ℕ} (z : ComposableArrows (InjectiveSimplexCategory (nerve (CategoryOfSimplices Y)))ᵒᵖ q)
    (j : Fin (q + 1)) :
    birthShape birth z ≤ birthCosNerve birth (SSet.yonedaEquiv (z.obj j).unop.obj.simplex) := by
  let f : (z.obj j).unop.obj ⟶ (z.obj 0).unop.obj :=
    (z.map (homOfLE (Fin.zero_le j))).unop.hom
  let α : ⦋(z.obj j).unop.obj.dim⦌ ⟶ ⦋(z.obj 0).unop.obj.dim⦌ :=
    SSet.stdSimplex.fullyFaithful.preimage f.hom.left
  have hα : SSet.stdSimplex.map α = f.hom.left :=
    SSet.stdSimplex.fullyFaithful.map_preimage _
  have hw : SSet.stdSimplex.map α ≫ (z.obj 0).unop.obj.simplex = (z.obj j).unop.obj.simplex := by
    rw [hα, CategoryOfSimplices.w]
  have heq : (nerve (CategoryOfSimplices Y)).map α.op
        (SSet.yonedaEquiv (z.obj 0).unop.obj.simplex) =
      SSet.yonedaEquiv (z.obj j).unop.obj.simplex := by
    have := SSet.yonedaEquiv_naturality α (z.obj 0).unop.obj.simplex
    rw [hw] at this
    exact this
  rw [← heq]
  exact birthCosNerve_map_le birth hbirth α _

private theorem birthShape_map_le {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x))
    {r q : ℕ} (β : ⦋r⦌ ⟶ ⦋q⦌)
    (z : ComposableArrows (InjectiveSimplexCategory (nerve (CategoryOfSimplices Y)))ᵒᵖ q) :
    birthShape birth z ≤ birthShape birth ((cofinalPosetShape Y).map β.op z) :=
  birthShape_le_obj birth hbirth z (β.toOrderHom 0)

/-- Birth element of a vertex `v : cofinalPoset Y`. -/
private def birthCofinalPoset {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B) (v : cofinalPoset Y) : B :=
  birthShape birth v.simplex

private theorem birthCofinalPoset_antitone {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x)) :
    Antitone (birthCofinalPoset birth) := by
  intro v₁ v₂ hle
  obtain ⟨α, _, hα⟩ := SSet.N.le_iff_exists_mono.mp hle
  change birthShape birth v₂.simplex ≤ birthShape birth v₁.simplex
  rw [← hα]
  exact birthShape_map_le birth hbirth α v₂.simplex

/-- Any functor that is injective on objects and faithful induces a monomorphism on nerves. -/
private theorem mono_nerveMap_of_inj_obj_faithful {C D : Type u} [SmallCategory C] [SmallCategory D]
    (G : C ⥤ D) (hObj : Function.Injective G.obj) (hFaith : ∀ {a b : C}, Function.Injective (G.map (X := a) (Y := b))) :
    Mono (nerveMap G) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro c₁ c₂ h
  let c₁' : ComposableArrows C n.unop.len := c₁
  let c₂' : ComposableArrows C n.unop.len := c₂
  have hobj : ∀ i : Fin (n.unop.len + 1), c₁'.obj i = c₂'.obj i := fun i ↦
    hObj (congrArg (fun c : ComposableArrows D n.unop.len ↦ c.obj i) h)
  refine ComposableArrows.ext hobj (fun i hi ↦ ?_)
  apply hFaith
  have hmapGen : ∀ (a b : ComposableArrows D n.unop.len) (hab : a = b),
      a.map' i (i + 1) (Nat.le_succ i) hi =
        eqToHom (congrArg (fun c : ComposableArrows D n.unop.len ↦ c.obj ⟨i, Nat.lt_succ_of_lt hi⟩) hab) ≫
        b.map' i (i + 1) (Nat.le_succ i) hi ≫
        eqToHom (congrArg (fun c : ComposableArrows D n.unop.len ↦ c.obj ⟨i + 1, Nat.succ_lt_succ hi⟩) hab).symm := by
    rintro a _ rfl; simp
  have hmap := hmapGen _ _ h
  have hmapEqToHom : ∀ {x y : C} (he : x = y),
      G.map (eqToHom he) = eqToHom (congrArg G.obj he) := by
    rintro x _ rfl; simp
  have h1 := hmapEqToHom (hobj ⟨i, Nat.lt_succ_of_lt hi⟩)
  have h2 := hmapEqToHom (hobj ⟨i + 1, Nat.succ_lt_succ hi⟩).symm
  rw [G.map_comp, G.map_comp, h1, h2]
  exact hmap

private theorem mono_nerveMap_categoryOfSimplices_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (nerveMap (CategoryOfSimplices.map f)) := by
  apply mono_nerveMap_of_inj_obj_faithful
  · intro x y h
    rcases x with ⟨dx, sx⟩
    rcases y with ⟨dy, sy⟩
    have hd : dx = dy := congrArg Sigma.fst h
    subst hd
    have hs : sx ≫ f = sy ≫ f := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Sigma.ext rfl (heq_of_eq ((cancel_mono f).mp hs))
  · intro a b g₁ g₂ h
    apply CategoryOfSimplices.hom_ext
    exact congrArg (fun t : (CategoryOfSimplices.map f).obj a ⟶ (CategoryOfSimplices.map f).obj b ↦
      t.hom.left) h

/-- Characterization of the image of `cofinalPosetShapeFunctor.map A.ι` for a birth-defined
subcomplex `A(U) = { x ∈ Y | U ≤ birth x }`. -/
private theorem mem_range_cofinalPosetShape_iff {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x))
    (U : B) :
    let A : Y.Subcomplex :=
      { obj := fun _ ↦ { x | U ≤ birth x }, map := fun θ _ hx ↦ hx.trans (hbirth θ _) }
    ∀ {q : ℕ} (z : ComposableArrows (InjectiveSimplexCategory (nerve (CategoryOfSimplices Y)))ᵒᵖ q),
      z ∈ Set.range ((cofinalPosetShapeFunctor.map A.ι).app (op ⦋q⦌)) ↔
        U ≤ birthShape birth z := by
  intro A q z
  constructor
  · rintro ⟨w, rfl⟩
    let w' : ComposableArrows (InjectiveSimplexCategory (nerve (CategoryOfSimplices (A : SSet.{u}))))ᵒᵖ q := w
    let cA : ComposableArrows (CategoryOfSimplices (A : SSet.{u})) (w'.obj 0).unop.obj.dim :=
      SSet.yonedaEquiv (w'.obj 0).unop.obj.simplex
    let sA : CategoryOfSimplices (A : SSet.{u}) := cA.obj (Fin.last (w'.obj 0).unop.obj.dim)
    have hval : birth (SSet.yonedaEquiv sA.simplex).val =
        birthShape birth ((cofinalPosetShapeFunctor.map A.ι).app (op ⦋q⦌) w') := by
      -- Unfold both sides; both evaluate `birth` on `sA.simplex ≫ A.ι`.
      change birth (SSet.yonedaEquiv (sA.simplex ≫ A.ι)) =
        birth (SSet.yonedaEquiv
          ((SSet.yonedaEquiv ((w'.obj 0).unop.obj.simplex ≫
            nerveMap (CategoryOfSimplices.map A.ι)) : ComposableArrows _ _).obj
              (Fin.last _)).simplex)
      rw [SSet.yonedaEquiv_comp]
      rfl
    rw [← hval]
    exact (SSet.yonedaEquiv sA.simplex).property
  · intro hU
    have hLiftObj : ∀ (j : Fin (q + 1)),
        ∃ xA : CategoryOfSimplices (nerve (CategoryOfSimplices (A : SSet.{u}))),
          (CategoryOfSimplices.map (nerveMap (CategoryOfSimplices.map A.ι))).obj xA =
            (z.obj j).unop.obj := by
      intro j
      have hjU : U ≤ birthCosNerve birth (SSet.yonedaEquiv (z.obj j).unop.obj.simplex) :=
        hU.trans (birthShape_le_obj birth hbirth z j)
      let cY : ComposableArrows (CategoryOfSimplices Y) (z.obj j).unop.obj.dim :=
        SSet.yonedaEquiv (z.obj j).unop.obj.simplex
      have hLiftVert : ∀ i : Fin ((z.obj j).unop.obj.dim + 1),
          U ≤ birth (SSet.yonedaEquiv (cY.obj i).simplex) := fun i ↦
        hjU.trans (birthCosNerve_le_obj birth hbirth cY i)
      let liftVert : ∀ i : Fin ((z.obj j).unop.obj.dim + 1),
          CategoryOfSimplices (A : SSet.{u}) := fun i ↦
        CategoryOfSimplices.mk (SSet.yonedaEquiv.symm
          ⟨SSet.yonedaEquiv (cY.obj i).simplex, hLiftVert i⟩)
      have hLiftVert_eq : ∀ i, (CategoryOfSimplices.map A.ι).obj (liftVert i) = cY.obj i := by
        intro i
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv ((liftVert i).simplex ≫ A.ι) = SSet.yonedaEquiv (cY.obj i).simplex
        rw [SSet.yonedaEquiv_comp]
        change (SSet.yonedaEquiv (liftVert i).simplex).val = _
        simp [liftVert]
      let cA : ComposableArrows (CategoryOfSimplices (A : SSet.{u})) (z.obj j).unop.obj.dim :=
        { obj := liftVert
          map := fun {a b} hab ↦
            let fY := cY.map hab
            CategoryOfSimplices.homMk fY.hom.left (by
              apply SSet.yonedaEquiv.injective
              apply Subtype.ext
              have hb : (liftVert b).simplex ≫ A.ι = (cY.obj b).simplex :=
                eq_of_heq (Sigma.mk.inj_iff.mp (hLiftVert_eq b)).2
              have ha : (liftVert a).simplex ≫ A.ι = (cY.obj a).simplex :=
                eq_of_heq (Sigma.mk.inj_iff.mp (hLiftVert_eq a)).2
              change SSet.yonedaEquiv ((fY.hom.left ≫ (liftVert b).simplex) ≫ A.ι) =
                SSet.yonedaEquiv ((liftVert a).simplex ≫ A.ι)
              rw [Category.assoc, hb, ha, CategoryOfSimplices.w])
          map_id := fun a ↦ by
            apply CategoryOfSimplices.hom_ext
            exact congrArg (fun t : cY.obj a ⟶ cY.obj a ↦ t.hom.left) (cY.map_id a)
          map_comp := fun {a b c} f₁ f₂ ↦ by
            apply CategoryOfSimplices.hom_ext
            exact congrArg (fun t : cY.obj a ⟶ cY.obj c ↦ t.hom.left) (cY.map_comp f₁ f₂) }
      let cA' : (nerve (CategoryOfSimplices (A : SSet.{u}))) _⦋(z.obj j).unop.obj.dim⦌ := cA
      let sA : (Δ[(z.obj j).unop.obj.dim] : SSet.{u}) ⟶
          nerve (CategoryOfSimplices (A : SSet.{u})) :=
        SSet.yonedaEquiv.symm cA'
      refine ⟨CategoryOfSimplices.mk sA, ?_⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (sA ≫ nerveMap (CategoryOfSimplices.map A.ι)) =
        SSet.yonedaEquiv (z.obj j).unop.obj.simplex
      rw [SSet.yonedaEquiv_comp]
      have hsA : SSet.yonedaEquiv sA = cA' := Equiv.apply_symm_apply _ cA'
      refine (congrArg ((nerveMap (CategoryOfSimplices.map A.ι)).app
        (op ⦋(z.obj j).unop.obj.dim⦌)) hsA).trans ?_
      refine ComposableArrows.ext (fun i ↦ hLiftVert_eq i) (fun i hi ↦ ?_)
      apply CategoryOfSimplices.hom_ext
      have hEqLeft : ∀ {a b : CategoryOfSimplices Y} (hab : a = b) (hd : a.dim = b.dim),
          (eqToHom hab).hom.left = stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hd)) := by
        rintro a _ rfl _; simp
      have hL1 : (eqToHom (hLiftVert_eq ⟨i, Nat.lt_succ_of_lt hi⟩)).hom.left = 𝟙 _ := by
        rw [hEqLeft (hLiftVert_eq ⟨i, Nat.lt_succ_of_lt hi⟩) rfl]; simp
      have hL2 : (eqToHom (hLiftVert_eq ⟨i + 1, Nat.succ_lt_succ hi⟩).symm).hom.left = 𝟙 _ := by
        rw [hEqLeft (hLiftVert_eq ⟨i + 1, Nat.succ_lt_succ hi⟩).symm rfl]; simp
      change (cY.map (homOfLE (Nat.le_succ i))).hom.left =
        (eqToHom (hLiftVert_eq ⟨i, Nat.lt_succ_of_lt hi⟩)).hom.left ≫
          (cY.map (homOfLE (Nat.le_succ i))).hom.left ≫
          (eqToHom (hLiftVert_eq ⟨i + 1, Nat.succ_lt_succ hi⟩).symm).hom.left
      rw [hL1, hL2, Category.id_comp, Category.comp_id]
    let xA : Fin (q + 1) → InjectiveSimplexCategory (nerve (CategoryOfSimplices (A : SSet.{u}))) :=
      fun j ↦ ⟨(hLiftObj j).choose⟩
    have hxA : ∀ j, (InjectiveSimplexCategory.map (nerveMap (CategoryOfSimplices.map A.ι))).obj
        (xA j) = (z.obj j).unop := fun j ↦ by
      apply WideSubcategory.ext
      exact (hLiftObj j).choose_spec
    have hxA_dim : ∀ j, (xA j).obj.dim = (z.obj j).unop.obj.dim := fun j ↦
      congrArg (fun t ↦ t.obj.dim) (hxA j)
    have hMapMono : Mono (nerveMap (CategoryOfSimplices.map A.ι)) :=
      mono_nerveMap_categoryOfSimplices_map A.ι
    have hxA_simp : ∀ j,
        (xA j).obj.simplex ≫ nerveMap (CategoryOfSimplices.map A.ι) =
          stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim j))) ≫
            (z.obj j).unop.obj.simplex := by
      intro j
      have hobj : (CategoryOfSimplices.map (nerveMap (CategoryOfSimplices.map A.ι))).obj (xA j).obj =
          (z.obj j).unop.obj := congrArg WideSubcategory.obj (hxA j)
      have hgen : ∀ (a b : CategoryOfSimplices (nerve (CategoryOfSimplices Y))) (heq : a = b),
          a.simplex = stdSimplex.map (eqToHom (congrArg (fun t ↦ ⦋t.dim⦌) heq)) ≫ b.simplex := by
        rintro a _ rfl; simp
      exact hgen _ _ hobj
    let w : ComposableArrows (InjectiveSimplexCategory (nerve (CategoryOfSimplices (A : SSet.{u}))))ᵒᵖ q :=
      { obj := fun j ↦ op (xA j)
        map := fun {i j} hij ↦
          let fY := (z.map hij).unop
          let fLeft : (stdSimplex.obj ⦋(z.obj j).unop.obj.dim⦌) ⟶
              (stdSimplex.obj ⦋(z.obj i).unop.obj.dim⦌) := fY.hom.hom.left
          let leftMap : (stdSimplex.obj ⦋(xA j).obj.dim⦌) ⟶ (stdSimplex.obj ⦋(xA i).obj.dim⦌) :=
            stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim j))) ≫
              fLeft ≫
              stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim i).symm))
          have hcomm : leftMap ≫ (xA i).obj.simplex = (xA j).obj.simplex := by
            rw [← cancel_mono (nerveMap (CategoryOfSimplices.map A.ι)), Category.assoc,
              hxA_simp i, hxA_simp j]
            have hcancel : stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim i).symm)) ≫
                stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim i))) = 𝟙 _ := by
              rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                CategoryTheory.Functor.map_id]
            calc
              leftMap ≫ stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim i))) ≫
                  (z.obj i).unop.obj.simplex
                  = stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim j))) ≫
                      fLeft ≫
                      (stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim i).symm)) ≫
                        stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim i)))) ≫
                      (z.obj i).unop.obj.simplex := by
                    simp only [leftMap, Category.assoc]
              _ = stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim j))) ≫
                    fLeft ≫ (z.obj i).unop.obj.simplex := by
                    rw [hcancel, Category.id_comp]
              _ = stdSimplex.map (eqToHom (congrArg SimplexCategory.mk (hxA_dim j))) ≫
                    (z.obj j).unop.obj.simplex :=
                    congrArg (stdSimplex.map _ ≫ ·) (CategoryOfSimplices.w fY.hom)
          op ⟨CategoryOfSimplices.homMk leftMap hcomm, by
            let gSimp : ⦋(xA j).obj.dim⦌ ⟶ ⦋(xA i).obj.dim⦌ :=
              eqToHom (congrArg SimplexCategory.mk (hxA_dim j)) ≫
                ((CategoryOfSimplices.toComma (nerve (CategoryOfSimplices Y))).map fY.hom).left ≫
                eqToHom (congrArg SimplexCategory.mk (hxA_dim i).symm)
            have hgEq : ((CategoryOfSimplices.toComma
                  (nerve (CategoryOfSimplices (A : SSet.{u})))).map
                  (CategoryOfSimplices.homMk leftMap hcomm)).left = gSimp := by
              apply stdSimplex.fullyFaithful.map_injective
              rw [CategoryOfSimplices.stdSimplex_map_toComma_map_left]
              dsimp only [gSimp, leftMap, fLeft]
              rw [Functor.map_comp, Functor.map_comp,
                CategoryOfSimplices.stdSimplex_map_toComma_map_left]
              rfl
            change Mono ((CategoryOfSimplices.toComma
              (nerve (CategoryOfSimplices (A : SSet.{u})))).map
              (CategoryOfSimplices.homMk leftMap hcomm)).left
            rw [hgEq]
            have : Mono ((CategoryOfSimplices.toComma
              (nerve (CategoryOfSimplices Y))).map fY.hom).left := fY.property
            infer_instance⟩
        map_id := fun i ↦ by
          apply Quiver.Hom.unop_inj
          apply WideSubcategory.hom_ext
          apply CategoryOfSimplices.hom_ext
          simp [← Functor.map_comp]
        map_comp := fun {i j k} hij hjk ↦ by
          apply Quiver.Hom.unop_inj
          apply WideSubcategory.hom_ext
          apply CategoryOfSimplices.hom_ext
          simp [Category.assoc] }
    refine ⟨w, ?_⟩
    refine ComposableArrows.ext (fun j ↦ congrArg Opposite.op (hxA j)) (fun i hi ↦ ?_)
    apply Quiver.Hom.unop_inj
    apply WideSubcategory.hom_ext
    apply CategoryOfSimplices.hom_ext
    have hEqLeftOp : ∀ {a b : (InjectiveSimplexCategory (nerve (CategoryOfSimplices Y)))ᵒᵖ}
        (hab : a = b) (hd : a.unop.obj.dim = b.unop.obj.dim),
        (eqToHom hab).unop.hom.hom.left =
          stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hd.symm)) := by
      rintro a _ rfl _; simp
    have hL1 := hEqLeftOp (congrArg Opposite.op (hxA ⟨i + 1, Nat.succ_lt_succ hi⟩)).symm
      (hxA_dim ⟨i + 1, Nat.succ_lt_succ hi⟩).symm
    have hL2 := hEqLeftOp (congrArg Opposite.op (hxA ⟨i, Nat.lt_succ_of_lt hi⟩))
      (hxA_dim ⟨i, Nat.lt_succ_of_lt hi⟩)
    change stdSimplex.map (eqToHom (congrArg SimplexCategory.mk
          (hxA_dim ⟨i + 1, Nat.succ_lt_succ hi⟩))) ≫
        (z.map (homOfLE (Nat.le_succ i))).unop.hom.hom.left ≫
        stdSimplex.map (eqToHom (congrArg SimplexCategory.mk
          (hxA_dim ⟨i, Nat.lt_succ_of_lt hi⟩).symm)) =
      (eqToHom (congrArg Opposite.op (hxA ⟨i + 1, Nat.succ_lt_succ hi⟩)).symm).unop.hom.hom.left ≫
        (z.map (homOfLE (Nat.le_succ i))).unop.hom.hom.left ≫
        (eqToHom (congrArg Opposite.op (hxA ⟨i, Nat.lt_succ_of_lt hi⟩))).unop.hom.hom.left
    rw [hL1, hL2]
    rfl

private theorem mono_cofinalPosetShapeFunctor_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (cofinalPosetShapeFunctor.map f) := by
  have : Mono (nerveMap (CategoryOfSimplices.map f)) := mono_nerveMap_categoryOfSimplices_map f
  apply mono_nerveMap_of_inj_obj_faithful
  · intro z₁ z₂ h
    apply Opposite.unop_injective
    apply WideSubcategory.ext
    have hobj := congrArg (fun t : (InjectiveSimplexCategory _)ᵒᵖ ↦ t.unop.obj) h
    rcases z₁ with ⟨⟨⟨d₁, s₁⟩⟩⟩
    rcases z₂ with ⟨⟨⟨d₂, s₂⟩⟩⟩
    have hd : d₁ = d₂ := congrArg Sigma.fst hobj
    subst hd
    have hs : s₁ ≫ nerveMap (CategoryOfSimplices.map f) =
        s₂ ≫ nerveMap (CategoryOfSimplices.map f) := eq_of_heq (Sigma.mk.inj_iff.mp hobj).2
    exact Sigma.ext rfl (heq_of_eq ((cancel_mono (nerveMap (CategoryOfSimplices.map f))).mp hs))
  · intro a b g₁ g₂ h
    apply Quiver.Hom.unop_inj
    apply WideSubcategory.hom_ext
    apply CategoryOfSimplices.hom_ext
    let Fop := Functor.op (InjectiveSimplexCategory.map (nerveMap (CategoryOfSimplices.map f)))
    exact congrArg (fun t : (Fop.obj a ⟶ Fop.obj b) ↦ t.unop.hom.hom.left) h

/-- For a birth-defined subcomplex `A(U) ⊆ Y`, `cofinalPosetFunctor.map A.ι` is injective,
order-reflecting, and has image `{ v : cofinalPoset Y | U ≤ birthCofinalPoset birth v }`. -/
private theorem cofinalPosetFunctor_map_mem_range_iff {B : Type u} [PartialOrder B] {Y : SSet.{u}}
    (birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B)
    (hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x))
    (U : B) :
    let A : Y.Subcomplex :=
      { obj := fun _ ↦ { x | U ≤ birth x }, map := fun θ _ hx ↦ hx.trans (hbirth θ _) }
    (Function.Injective (cofinalPosetFunctor.map A.ι)) ∧
    (∀ a b : cofinalPoset (A : SSet.{u}),
      (cofinalPosetFunctor.map A.ι) a ≤ (cofinalPosetFunctor.map A.ι) b ↔ a ≤ b) ∧
    (∀ v : cofinalPoset Y,
      v ∈ Set.range (cofinalPosetFunctor.map A.ι) ↔ U ≤ birthCofinalPoset birth v) := by
  intro A
  have : Mono (cofinalPosetShapeFunctor.map A.ι) := mono_cofinalPosetShapeFunctor_map A.ι
  have hInjApp : ∀ n, Function.Injective ((cofinalPosetShapeFunctor.map A.ι).app n) :=
    fun n ↦ (mono_iff_injective _).mp inferInstance
  have hInj : Function.Injective (cofinalPosetFunctor.map A.ι) := by
    intro a b hab
    obtain ⟨da, ⟨sa, hnda⟩, rfl⟩ := a.mk_surjective
    obtain ⟨db, ⟨sb, hndb⟩, rfl⟩ := b.mk_surjective
    have hS : (cofinalPosetFunctor.map A.ι (SSet.N.mk sa hnda)).toS =
        (cofinalPosetFunctor.map A.ι (SSet.N.mk sb hndb)).toS := (SSet.N.ext_iff _ _).1 hab
    have hdim : da = db := SSet.S.dim_eq_of_mk_eq hS
    subst hdim
    have hEq : (cofinalPosetShapeFunctor.map A.ι).app (op ⦋da⦌) sa =
        (cofinalPosetShapeFunctor.map A.ι).app (op ⦋da⦌) sb :=
      (SSet.S.ext_iff _ _).1 hS
    have hEq' : sa = sb := hInjApp (op ⦋da⦌) hEq
    subst hEq'
    rfl
  have hOrder : ∀ a b : cofinalPoset (A : SSet.{u}),
      (cofinalPosetFunctor.map A.ι) a ≤ (cofinalPosetFunctor.map A.ι) b ↔ a ≤ b := by
    intro a b
    constructor
    · intro hle
      obtain ⟨α, hm, hα⟩ := SSet.N.le_iff_exists_mono.mp hle
      rw [SSet.N.le_iff_exists_mono]
      refine ⟨α, hm, ?_⟩
      apply hInjApp (op ⦋a.dim⦌)
      have hnat := (cofinalPosetShapeFunctor.map A.ι).naturality_apply α.op b.simplex
      exact hnat.trans hα
    · intro hab
      exact (cofinalPosetFunctor.map A.ι).hom.monotone hab
  have hRange : ∀ v : cofinalPoset Y,
      v ∈ Set.range (cofinalPosetFunctor.map A.ι) ↔ U ≤ birthCofinalPoset birth v := by
    intro v
    constructor
    · rintro ⟨w, rfl⟩
      exact (mem_range_cofinalPosetShape_iff birth hbirth U _).1 ⟨w.simplex, rfl⟩
    · intro hU
      obtain ⟨w, hw⟩ := (mem_range_cofinalPosetShape_iff birth hbirth U v.simplex).2 hU
      let w' : (cofinalPosetShape (A : SSet.{u})) _⦋v.dim⦌ := w
      have hnd : w' ∈ (cofinalPosetShape (A : SSet.{u})).nonDegenerate v.dim := by
        rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
        intro hdeg
        rcases hdeg with ⟨m, hm, f, y, hy⟩
        have hdeg' : v.simplex ∈ (cofinalPosetShape Y).degenerate v.dim := by
          refine ⟨m, hm, f, (cofinalPosetShapeFunctor.map A.ι).app (op ⦋m⦌) y, ?_⟩
          rw [← hw]
          have hnat := (cofinalPosetShapeFunctor.map A.ι).naturality_apply f.op y
          exact hnat.symm.trans (congrArg ((cofinalPosetShapeFunctor.map A.ι).app (op ⦋v.dim⦌)) hy)
        exact v.nonDegenerate hdeg'
      refine ⟨SSet.N.mk w' hnd, ?_⟩
      apply (SSet.N.ext_iff _ _).2
      rcases v with ⟨⟨dv, sv⟩, hndv⟩
      exact (SSet.S.ext_iff _ _).2 hw
  exact ⟨hInj, hOrder, hRange⟩

/-! ### Section 4: Modification at `⊥` and Main Theorem (HTT Lemma 7.1.4.1) -/

/-- A weakly contractible simplicial set has a nonempty set of 0-simplices. -/
private theorem nonempty_zero_of_isWeaklyContractible {X : SSet.{u}}
    (hX : IsWeaklyContractible X) : Nonempty (X _⦋0⦌) := by
  by_contra hEmpty
  have hE : ∀ n : SimplexCategoryᵒᵖ, IsEmpty (X.obj n) := fun n ↦
    ⟨fun x ↦ hEmpty ⟨X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x⟩⟩
  have hIso : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X)) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map X).1 hX
  open SSet.modelCategoryQuillen in
  have hKan : X.KanComplex := by
    rw [SSet.KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
    intro A C f hf
    rw [SSet.modelCategoryQuillen.J, iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    refine ⟨fun {σ _} _ ↦ ?_⟩
    exfalso
    let j : Fin (n + 2) := if i = 0 then 1 else 0
    have hj : j ≠ i := by
      dsimp only [j]
      split_ifs with h0
      · subst h0; exact Fin.zero_ne_one.symm
      · exact Ne.symm h0
    let s : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i)
    have hs : s ∈ (horn (n + 1) i).obj (op ⦋0⦌) := by
      have hle : stdSimplex.face.{u} ({j}ᶜ : Finset (Fin (n + 2))) ≤ horn (n + 1) i :=
        face_le_horn j i hj
      apply hle (op ⦋0⦌)
      rw [stdSimplex.mem_face_iff]
      intro _
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact hj.symm
    exact (hE (op ⦋0⦌)).elim (σ.app (op ⦋0⦌) ⟨s, hs⟩)
  open SSet.modelCategoryQuillen in
  have hKan0 : (Δ[0] : SSet.{u}).KanComplex := by
    rw [SSet.KanComplex]
    exact (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u})) stdSimplex.isTerminalObj₀).2
      inferInstance
  obtain ⟨t, _, _⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan
    (stdSimplex.isTerminalObj₀.from X)).1 hIso
  exact (hE (op ⦋0⦌)).elim ((t.app (op ⦋0⦌)) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))

/-- Between any two weakly contractible simplicial sets, every morphism is a geometric weak
homotopy equivalence. -/
private theorem weakEquiv_of_isWeaklyContractible
    {X Y : SSet.{u}} (hX : IsWeaklyContractible X) (hY : IsWeaklyContractible Y) (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences f := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X)) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map X).1 hX
  have : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y)) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map Y).1 hY
  have hcomp : toKanHomotopyCategory.map f ≫
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y) =
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X) := by
    rw [← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso (toKanHomotopyCategory.map f ≫
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y)) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f)
    (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y))

private theorem weakEquiv_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    simplicialGeometricWeakEquivalences f := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  infer_instance

/-- Bundled cellular ordered-simplex model of a simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}`
satisfying all four properties of **HTT Lemma 7.1.4.1**. -/
structure CellularOrderedSimplexModel {B : Type u} [PartialOrder B] (F : Bᵒᵖ ⥤ SSet.{u}) where
  /-- The linearly ordered vertex set `V`. -/
  V : Type u
  /-- The linear order on `V`. -/
  [linearOrderV : LinearOrder V]
  /-- The replacement simplicial presheaf `F' : Bᵒᵖ ⥤ SSet.{u}`. -/
  F' : Bᵒᵖ ⥤ SSet.{u}
  /-- Property (1): monomorphism `F' ⟶ const(Δ^V)`. -/
  ι : F' ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)
  /-- `ι` is a monomorphism. -/
  [mono_ι : Mono ι]
  /-- Property (2): for every nonempty finite subset `V₀ ⊆ V`, there is a maximum `U ∈ B`
  where `Δ^{V₀} ⊆ F'(U')`. -/
  hasSupport : ∀ V₀ : Finset V, V₀.Nonempty →
    ∃ U : B, ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U'))
  /-- Property (3): `F'` is projectively cofibrant in `Bᵒᵖ ⥤ SSet.{u}` (with respect to the
  Kan–Quillen model structure `kanQuillenModelCategory`). -/
  projectiveCofibrant : ∀ {I₀ : Bᵒᵖ ⥤ SSet.{u}} (hI : IsInitial I₀),
    letI := kanQuillenModelCategory.{u}
    projectiveCofibrations Bᵒᵖ SSet.{u} (hI.to F')
  /-- Intermediate simplicial presheaf `F''` witnessing Property (4) via a 2-step zig-zag. -/
  F'' : Bᵒᵖ ⥤ SSet.{u}
  /-- Left leg of the weak-equivalence zig-zag `F' ← F'' → F`. -/
  toF' : F'' ⟶ F'
  /-- Right leg of the weak-equivalence zig-zag `F' ← F'' → F`. -/
  toF : F'' ⟶ F
  /-- Property (4a): `F'' ⟶ F'` is a pointwise weak homotopy equivalence. -/
  weakEquiv_toF' :
    letI := kanQuillenModelCategory.{u}
    diagramWeakEquivalences Bᵒᵖ SSet.{u} toF'
  /-- Property (4b): `F'' ⟶ F` is a pointwise weak homotopy equivalence. -/
  weakEquiv_toF :
    letI := kanQuillenModelCategory.{u}
    diagramWeakEquivalences Bᵒᵖ SSet.{u} toF

attribute [instance] CellularOrderedSimplexModel.linearOrderV CellularOrderedSimplexModel.mono_ι

/-- Under `projectiveKanQuillenModelCategory Bᵒᵖ`, the model `M.F'` is cofibrant (`IsCofibrant`). -/
theorem CellularOrderedSimplexModel.isCofibrant {B : Type u} [PartialOrder B]
    {F : Bᵒᵖ ⥤ SSet.{u}} (M : CellularOrderedSimplexModel F) :
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant M.F' := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  rw [isCofibrant_iff]
  change Cofibration (initialIsInitial.to M.F')
  rw [cofibration_iff, projectiveKanQuillenModelCategory_cofibrations]
  exact M.projectiveCofibrant initialIsInitial

/-- Property (4) stated in any localization `L : (Bᵒᵖ ⥤ SSet.{u}) ⥤ H` inverting the pointwise
weak equivalences `diagramWeakEquivalences Bᵒᵖ SSet.{u}` (in particular, the homotopy category
`(weakEquivalences (Bᵒᵖ ⥤ SSet.{u})).Localization` of `projectiveKanQuillenModelCategory Bᵒᵖ`):
`L.obj M.F'` and `L.obj F` are isomorphic. -/
def CellularOrderedSimplexModel.homotopyIso {B : Type u} [PartialOrder B]
    {F : Bᵒᵖ ⥤ SSet.{u}} (M : CellularOrderedSimplexModel F)
    {H : Type*} [Category H] (L : (Bᵒᵖ ⥤ SSet.{u}) ⥤ H)
    [letI := kanQuillenModelCategory.{u}; L.IsLocalization (diagramWeakEquivalences Bᵒᵖ SSet.{u})] :
    L.obj M.F' ≅ L.obj F := by
  let := kanQuillenModelCategory.{u}
  have : IsIso (L.map M.toF') :=
    Localization.inverts L (diagramWeakEquivalences Bᵒᵖ SSet.{u}) M.toF' M.weakEquiv_toF'
  have : IsIso (L.map M.toF) :=
    Localization.inverts L (diagramWeakEquivalences Bᵒᵖ SSet.{u}) M.toF M.weakEquiv_toF
  exact (asIso (L.map M.toF')).symm ≪≫ asIso (L.map M.toF)

/-- **HTT Lemma 7.1.4.1.** Let `B` be a partially ordered set with a least element `⊥` and let
`F : Bᵒᵖ ⥤ SSet.{u}` be a simplicial presheaf such that `F(⊥)` is weakly contractible.
Then there exists a `CellularOrderedSimplexModel F` satisfying properties (1)–(4) of
HTT Lemma 7.1.4.1. -/
theorem exists_cellularOrderedSimplexModel {B : Type u} [PartialOrder B] [OrderBot B]
    (F : Bᵒᵖ ⥤ SSet.{u}) (hBot : IsWeaklyContractible (F.obj (op ⊥))) :
    Nonempty (CellularOrderedSimplexModel F) := by
  let Y : SSet.{u} := cellularTotalSpace F
  let birth : ∀ {n : SimplexCategoryᵒᵖ}, Y.obj n → B := fun x ↦ cellularBirth F x
  have hbirth : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (θ : n₁ ⟶ n₂) (x : Y.obj n₁),
      birth x ≤ birth (Y.map θ x) := fun θ x ↦ cellularBirth_map_le F θ x
  let F'' : Bᵒᵖ ⥤ SSet.{u} := cellularPresheaf F ⋙ cofinalPosetNerveFunctor
  let V : Type u := LinearExtension (cofinalPoset Y)
  let ofLin : V → cofinalPoset Y := id
  let posetLE : V → V → Prop := fun a b ↦ ofLin a ≤ ofLin b
  let embV : cofinalPoset Y ⥤ V := toLinearExtension.monotone.functor
  let embF'' : ∀ U : B, F''.obj (op U) ⟶ orderedSimplex V := fun U ↦
    cofinalPosetNerveFunctor.map (cellularSubcomplex F U).ι ≫ nerveMap embV
  have hMonoEmbF'' : ∀ U : B, Mono (embF'' U) := by
    intro U
    have hProp := cofinalPosetFunctor_map_mem_range_iff birth hbirth U
    have hInjMap : Function.Injective (cofinalPosetFunctor.map (cellularSubcomplex F U).ι) :=
      hProp.1
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro c₁ c₂ h
    let c₁' : ComposableArrows (cofinalPoset (cellularSubcomplex F U : SSet.{u})) n.unop.len := c₁
    let c₂' : ComposableArrows (cofinalPoset (cellularSubcomplex F U : SSet.{u})) n.unop.len := c₂
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · have hi := congrArg (fun c : ComposableArrows V n.unop.len ↦ c.obj i) h
      exact hInjMap hi
    · exact Subsingleton.elim (c₁'.map' i (i + 1) (Nat.le_succ i) hi) _
  have hMemRangeF'' : ∀ (U : B) {d : ℕ} (x : (orderedSimplex V) _⦋d⦌),
      x ∈ (Subcomplex.range (embF'' U)).obj (op ⦋d⦌) ↔
        (∀ i j : Fin (d + 1), i ≤ j →
          posetLE (orderedSimplexEquiv ⦋d⦌ x i) (orderedSimplexEquiv ⦋d⦌ x j)) ∧
        (∀ i : Fin (d + 1),
          U ≤ birthCofinalPoset birth (ofLin (orderedSimplexEquiv ⦋d⦌ x i))) := by
    intro U d x
    have hProp := cofinalPosetFunctor_map_mem_range_iff birth hbirth U
    constructor
    · rintro ⟨c, rfl⟩
      let c' : ComposableArrows (cofinalPoset (cellularSubcomplex F U : SSet.{u})) d := c
      constructor
      · intro i j hij
        exact (cofinalPosetFunctor.map (cellularSubcomplex F U).ι).hom.monotone
          (leOfHom (c'.map (homOfLE hij)))
      · intro i
        exact (hProp.2.2 _).1 ⟨c'.obj i, rfl⟩
    · rintro ⟨hPoset, hU⟩
      have hLift : ∀ i : Fin (d + 1), ∃ a : cofinalPoset (cellularSubcomplex F U : SSet.{u}),
          cofinalPosetFunctor.map (cellularSubcomplex F U).ι a =
            ofLin (orderedSimplexEquiv ⦋d⦌ x i) :=
        fun i ↦ (hProp.2.2 _).2 (hU i)
      let c : ComposableArrows (cofinalPoset (cellularSubcomplex F U : SSet.{u})) d :=
        { obj := fun i ↦ (hLift i).choose
          map := fun {i j} hij ↦ homOfLE ((hProp.2.1 _ _).1 (by
            have h1 : (cofinalPosetFunctor.map (cellularSubcomplex F U).ι) (hLift i).choose =
                ofLin (orderedSimplexEquiv ⦋d⦌ x i) := (hLift i).choose_spec
            have h2 : (cofinalPosetFunctor.map (cellularSubcomplex F U).ι) (hLift j).choose =
                ofLin (orderedSimplexEquiv ⦋d⦌ x j) := (hLift j).choose_spec
            change (cofinalPosetFunctor.map (cellularSubcomplex F U).ι) (hLift i).choose ≤
              (cofinalPosetFunctor.map (cellularSubcomplex F U).ι) (hLift j).choose
            rw [h1, h2]
            exact hPoset i j (leOfHom hij))) }
      refine ⟨c, ?_⟩
      apply (orderedSimplexEquiv ⦋d⦌).injective
      ext i
      exact (hLift i).choose_spec
  let subF' : B → (orderedSimplex V).Subcomplex := fun U ↦
    if U = ⊥ then ⊤ else Subcomplex.range (embF'' U)
  have hsubF'_anti : ∀ {U₁ U₂ : B}, U₁ ≤ U₂ → subF' U₂ ≤ subF' U₁ := by
    intro U₁ U₂ hU
    by_cases h₁ : U₁ = ⊥
    · simp only [subF', h₁, ↓reduceIte]
      exact le_top
    · have h₂ : U₂ ≠ ⊥ := fun h ↦ h₁ (le_bot_iff.mp (h ▸ hU))
      simp only [subF', h₁, h₂, ↓reduceIte]
      intro n x hx
      rw [hMemRangeF''] at hx ⊢
      exact ⟨hx.1, fun i ↦ hU.trans (hx.2 i)⟩
  let F' : Bᵒᵖ ⥤ SSet.{u} :=
    { obj := fun U ↦ (subF' U.unop : SSet.{u})
      map := fun f ↦
        { app := fun _ ↦ TypeCat.ofHom fun ⟨x, hx⟩ ↦ ⟨x, hsubF'_anti (leOfHom f.unop) _ hx⟩
          naturality := fun _ _ _ ↦ by ext x; rfl }
      map_id := fun _ ↦ by ext _ x; rfl
      map_comp := fun _ _ ↦ by ext _ x; rfl }
  let ι : F' ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V) :=
    { app := fun U ↦ (subF' U.unop).ι
      naturality := fun _ _ _ ↦ by ext _ x; rfl }
  have hMono_ι : Mono ι := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    exact inferInstanceAs (Mono (subF' U.unop).ι)
  have hRange_ι : ∀ U : B, Subcomplex.range (ι.app (op U)) = subF' U := by
    intro U
    ext n x
    simp only [Subfunctor.range_obj, Set.mem_range, ι]
    exact ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hSupp : ∀ V₀ : Finset V, V₀.Nonempty →
      ∃ U : B, ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')) := by
    intro V₀ hV₀
    let m := V₀.card - 1
    have hcard : V₀.card = m + 1 := (Nat.sub_add_cancel (Finset.Nonempty.card_pos hV₀)).symm
    by_cases hChain : ∀ a ∈ V₀, ∀ b ∈ V₀, posetLE a b ∨ posetLE b a
    · let vmax : V := V₀.max' hV₀
      have hvmax_mem : vmax ∈ V₀ := Finset.max'_mem V₀ hV₀
      have hvmax_poset : ∀ a ∈ V₀, posetLE a vmax := by
        intro a ha
        rcases hChain a ha vmax hvmax_mem with h | h
        · exact h
        · have hlin : vmax ≤ a := @OrderHom.monotone (cofinalPoset Y) V _ _ toLinearExtension _ _ h
          have heq : a = vmax := le_antisymm (Finset.le_max' V₀ a ha) hlin
          subst heq
          exact le_rfl
      refine ⟨birthCofinalPoset birth (ofLin vmax), fun U' ↦ ?_⟩
      rw [hRange_ι U', orderedSubSimplex_le_iff_mem_orderedFinsetSimplex V₀ m hcard]
      by_cases hbot : U' = ⊥
      · subst hbot
        simp [subF']
      · simp only [subF', hbot, ↓reduceIte, hMemRangeF'']
        constructor
        · intro hU'
          constructor
          · intro i j hij
            rw [orderedFinsetSimplex_apply, orderedFinsetSimplex_apply]
            have hi := Finset.orderEmbOfFin_mem V₀ hcard i
            have hj := Finset.orderEmbOfFin_mem V₀ hcard j
            rcases hChain _ hi _ hj with h | h
            · exact h
            · have hlin : V₀.orderEmbOfFin hcard j ≤ V₀.orderEmbOfFin hcard i :=
                @OrderHom.monotone (cofinalPoset Y) V _ _ toLinearExtension _ _ h
              have heq : V₀.orderEmbOfFin hcard i = V₀.orderEmbOfFin hcard j :=
                le_antisymm ((V₀.orderEmbOfFin hcard).monotone hij) hlin
              rw [heq]
          · intro i
            rw [orderedFinsetSimplex_apply]
            have hi := Finset.orderEmbOfFin_mem V₀ hcard i
            exact hU'.trans (birthCofinalPoset_antitone birth hbirth (hvmax_poset _ hi))
        · rintro ⟨_, hall⟩
          let jmax : Fin (m + 1) := (V₀.orderIsoOfFin hcard).symm ⟨vmax, hvmax_mem⟩
          have hj := hall jmax
          rw [orderedFinsetSimplex_apply] at hj
          have heq : V₀.orderEmbOfFin hcard jmax = vmax :=
            congrArg Subtype.val ((V₀.orderIsoOfFin hcard).apply_symm_apply ⟨vmax, hvmax_mem⟩)
          rw [heq] at hj
          exact hj
    · refine ⟨⊥, fun U' ↦ ?_⟩
      rw [hRange_ι U', orderedSubSimplex_le_iff_mem_orderedFinsetSimplex V₀ m hcard, le_bot_iff]
      by_cases hbot : U' = ⊥
      · subst hbot
        simp [subF']
      · simp only [subF', hbot, ↓reduceIte, hMemRangeF'', false_iff, not_and]
        intro hPoset _
        apply hChain
        intro a ha b hb
        let ia := (V₀.orderIsoOfFin hcard).symm ⟨a, ha⟩
        let ib := (V₀.orderIsoOfFin hcard).symm ⟨b, hb⟩
        have hea : V₀.orderEmbOfFin hcard ia = a :=
          congrArg Subtype.val ((V₀.orderIsoOfFin hcard).apply_symm_apply ⟨a, ha⟩)
        have heb : V₀.orderEmbOfFin hcard ib = b :=
          congrArg Subtype.val ((V₀.orderIsoOfFin hcard).apply_symm_apply ⟨b, hb⟩)
        rcases le_total ia ib with h | h
        · left
          have h1 := hPoset ia ib h
          rw [orderedFinsetSimplex_apply, orderedFinsetSimplex_apply, hea, heb] at h1
          exact h1
        · right
          have h1 := hPoset ib ia h
          rw [orderedFinsetSimplex_apply, orderedFinsetSimplex_apply, hea, heb] at h1
          exact h1
  let toF' : F'' ⟶ F' :=
    { app := fun U ↦
        { app := fun n ↦ TypeCat.ofHom fun c ↦
            ⟨(embF'' U.unop).app n c, by
              by_cases hbot : U.unop = ⊥
              · simp [subF', hbot]
              · simp only [subF', hbot, ↓reduceIte]
                exact ⟨c, rfl⟩⟩
          naturality := fun n₁ n₂ θ ↦ by
            ext c
            apply Subtype.ext
            exact (embF'' U.unop).naturality_apply θ c }
      naturality := fun U₁ U₂ f ↦ by
        ext n c
        apply Subtype.ext
        let ι₁ : (cellularPresheaf F).obj U₁ ⟶ cellularTotalSpace F :=
          (cellularSubcomplex F U₁.unop).ι
        let ι₂ : (cellularPresheaf F).obj U₂ ⟶ cellularTotalSpace F :=
          (cellularSubcomplex F U₂.unop).ι
        have hcomp : (cellularPresheaf F).map f ≫ ι₂ = ι₁ := rfl
        have hnat : cofinalPosetNerveFunctor.map ((cellularPresheaf F).map f) ≫
            cofinalPosetNerveFunctor.map ι₂ = cofinalPosetNerveFunctor.map ι₁ := by
          rw [← cofinalPosetNerveFunctor.map_comp, hcomp]
        have hnatc : (cofinalPosetNerveFunctor.map ι₂).app n
            ((cofinalPosetNerveFunctor.map ((cellularPresheaf F).map f)).app n c) =
            (cofinalPosetNerveFunctor.map ι₁).app n c :=
          congrFun (congrArg (fun t ↦ (t.app n : _ → _)) hnat) c
        exact congrArg ((nerveMap embV).app n) hnatc }
  let toF : F'' ⟶ F :=
    Functor.whiskerLeft (cellularPresheaf F) cofinalPosetToSSetNatTrans ≫ cellularPresheafTo F
  have hWeakToF :
      letI := kanQuillenModelCategory.{u}
      diagramWeakEquivalences Bᵒᵖ SSet.{u} toF := by
    let := kanQuillenModelCategory.{u}
    rw [diagramWeakEquivalences_iff]
    intro U
    rw [weakEquivalence_iff]
    have hw1 : weakEquivalences SSet.{u} (cofinalPosetToSSet ((cellularPresheaf F).obj U)) :=
      simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_cofinalPosetToSSet _)
    have hw2 : weakEquivalences SSet.{u} ((cellularPresheafTo F).app U) :=
      (weakEquivalence_iff _).1
        ((diagramWeakEquivalences_iff _).1 (diagramWeakEquivalence_cellularPresheafTo F) U)
    exact MorphismProperty.comp_mem (weakEquivalences SSet.{u}) _ _ hw1 hw2
  have hWeakToF' :
      letI := kanQuillenModelCategory.{u}
      diagramWeakEquivalences Bᵒᵖ SSet.{u} toF' := by
    let := kanQuillenModelCategory.{u}
    rw [diagramWeakEquivalences_iff]
    intro U
    rw [weakEquivalence_iff]
    by_cases hbot : U.unop = ⊥
    · have hF''Bot : IsWeaklyContractible (F''.obj U) := by
        have hw : simplicialGeometricWeakEquivalences (toF.app U) :=
          (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 hWeakToF U)
        rw [isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw]
        have hU : U = Opposite.op (⊥ : B) := Opposite.unop_injective (by simpa using hbot)
        cases hU
        exact hBot
      obtain ⟨v0⟩ := nonempty_zero_of_isWeaklyContractible hF''Bot
      have hNonemptyV : Nonempty V :=
        ⟨((embF'' U.unop).app (op ⦋0⦌) v0 : ComposableArrows V 0).obj 0⟩
      have hΔV : IsWeaklyContractible (orderedSimplex V) :=
        isWeaklyContractible_orderedSimplex
      have hIsoTop : IsIso (ι.app U) := by
        rw [NatTrans.isIso_iff_isIso_app]
        intro n
        rw [isIso_iff_bijective]
        refine ⟨(mono_iff_injective _).mp inferInstance, fun x ↦ ?_⟩
        refine ⟨⟨x, by simp [subF', hbot]⟩, rfl⟩
      have hF'Bot : IsWeaklyContractible (F'.obj U) := by
        rw [isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
          (weakEquiv_of_isIso (ι.app U))]
        exact hΔV
      exact weakEquiv_of_isWeaklyContractible hF''Bot hF'Bot (toF'.app U)
    · have hIso : IsIso (toF'.app U) := by
        rw [NatTrans.isIso_iff_isIso_app]
        intro n
        rw [isIso_iff_bijective]
        constructor
        · intro c₁ c₂ h
          have hInj := (mono_iff_injective ((embF'' U.unop).app n)).mp inferInstance
          exact hInj (congrArg Subtype.val h)
        · rintro ⟨x, hx⟩
          simp only [subF', hbot, ↓reduceIte, Subfunctor.range_obj, Set.mem_range] at hx
          obtain ⟨c, rfl⟩ := hx
          exact ⟨c, rfl⟩
      exact weakEquiv_of_isIso (toF'.app U)
  exact ⟨{
    V := V
    F' := F'
    ι := ι
    hasSupport := hSupp
    projectiveCofibrant := fun hI ↦
      projectiveCofibrant_of_subConstantOrderedSimplex ι hSupp hI
    F'' := F''
    toF' := toF'
    toF := toF
    weakEquiv_toF' := hWeakToF'
    weakEquiv_toF := hWeakToF }⟩

/-- Variant of **HTT Lemma 7.1.4.1** when `B` also has a greatest element `⊤` (as holds for the
basis of open `F_σ` subsets of a topological space `X` in HTT §7.1.4): property (2) then holds
for **all** finite subsets `V₀ : Finset V`, including `V₀ = ∅` (with `U = ⊤`). -/
theorem exists_cellularOrderedSimplexModel_of_orderTop
    {B : Type u} [PartialOrder B] [OrderBot B] [OrderTop B]
    (F : Bᵒᵖ ⥤ SSet.{u}) (hBot : IsWeaklyContractible (F.obj (op ⊥))) :
    ∃ M : CellularOrderedSimplexModel F,
      ∀ V₀ : Finset M.V,
        ∃ U : B, ∀ U' : B, U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (M.ι.app (op U')) := by
  obtain ⟨M⟩ := exists_cellularOrderedSimplexModel F hBot
  refine ⟨M, fun V₀ ↦ ?_⟩
  rcases V₀.eq_empty_or_nonempty with rfl | hne
  · refine ⟨⊤, fun U' ↦ ?_⟩
    simp [orderedSubSimplex_empty]
  · exact M.hasSupport V₀ hne

end

end HigherToposTheory
