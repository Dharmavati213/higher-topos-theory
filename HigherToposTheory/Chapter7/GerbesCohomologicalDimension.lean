module

public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
public import HigherToposTheory.Chapter6.SelfProductSquares
public import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Gerbes and cohomological dimension (HTT Theorem 7.2.2.29)

[HTT Theorem 7.2.2.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753) (April 9, 2017,
printed p. 735): *let `X` be an `∞`-topos and `n ≥ 2`. Then `X` has cohomological dimension `≤ n`
if and only if every `n`-connective truncated object of `X` admits a global section.*

## Cohomological dimension

By HTT Definitions 7.2.2.14 and 7.2.2.18, `X` has cohomological dimension `≤ n` if
`H^k(X; A) = π₀ Map(1, K(A, k))` vanishes for every sheaf `A` of abelian groups and every `k > n`.
The objects `K(A, k)` (HTT Proposition 7.2.2.12) are not constructed in the Book. For `k ≥ 2` they
are exactly the Eilenberg-MacLane objects of degree `k`, so for `n ≥ 1` the condition says: for
every Eilenberg-MacLane object `1 ⟶ E` of degree `k > n`, any two global sections of `E` are
homotopic. This is the form used here. For `n ≥ 1` it agrees with the predicate
`HasCohomologicalDimensionLE` of the open Book PR on HTT Definition 7.2.2.18, by its lemma
`hasCohomologicalDimensionLE_iff_of_one_le`; the definition is not repeated here.

## Gerbes

`IsGerbe k x` is [HTT Definition 7.2.2.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748):
`x` is `k`-connective and `k`-truncated.

## The missing input

The converse direction uses the classification of gerbes, HTT Corollary 7.2.2.27 with Remark
7.2.2.28: a `k`-gerbe `x` with `k ≥ 2`, banded by `A`, is classified by a class in
`H^{k+1}(X; A)`, and `x` has a global section if and only if this class vanishes. Bands, the
objects `K(A, k + 1)` and Corollary 7.2.2.27 are not in the Book. So the consequence used by the
proof is an explicit hypothesis, `GerbeObstructionClasses`: for every `k`-gerbe `x` with `k ≥ 2`
there are an Eilenberg-MacLane object `1 ⟶ E` of degree `k + 1` and a global section `c` of `E`
(the class of `x`) such that `x` has a global section exactly when `c` is homotopic to the base
point of `E`.

## Main results

- `HasHomotopyDimensionLE.hasTruncatedGlobalSections`: homotopy dimension `≤ n` implies the
  condition on truncated objects.
- `HasTruncatedGlobalSections.subsingleton_of_isEilenbergMacLaneObject`: the first half of the
  printed proof. If every `n`-connective truncated object has a global section, then every
  Eilenberg-MacLane object of degree `k > n` has, up to homotopy, at most one global section. This
  holds for every `n ≥ 0` and needs no gerbe classification.
- `IsInfinityTopos.hasTruncatedGlobalSections_of_subsingleton`: the converse, for `n ≥ 2`, by
  induction on the truncation level, assuming `GerbeObstructionClasses`.
- `IsInfinityTopos.subsingleton_iff_hasTruncatedGlobalSections`: HTT Theorem 7.2.2.29, assuming
  `GerbeObstructionClasses`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

private theorem isTerminal_mk_of_isFinal' [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory

/-- A final object is `k`-truncated for every `k ≥ -2`. -/
private theorem isTruncatedObject_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t)
    {k : ℤ} (hk : -2 ≤ k) : IsTruncatedObject k t :=
  ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono hk

/-- **HTT Definition 7.2.2.20.** A `k`-gerbe is an object which is `k`-connective and
`k`-truncated. -/
def IsGerbe (k : ℕ) (x : C _⦋0⦌) : Prop :=
  IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) x ∧ IsTruncatedObject (k : ℤ) x

/-- Defining unfolding of `IsGerbe`. -/
theorem isGerbe_iff {k : ℕ} {x : C _⦋0⦌} : IsGerbe k x ↔
    IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) x ∧ IsTruncatedObject (k : ℤ) x :=
  Iff.rfl

variable (C) in
/-- The condition of HTT Theorem 7.2.2.29: every `n`-connective truncated object `x` admits a global
section `t ⟶ x`, where `t` is a final object. -/
def HasTruncatedGlobalSections (t : C _⦋0⦌) (n : ℕ) : Prop :=
  ∀ x : C _⦋0⦌, IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x →
    (∃ k : ℤ, IsTruncatedObject k x) → Nonempty (Edge t x)

variable (C) in
/-- **Explicit hypothesis: HTT Corollary 7.2.2.27 with Remark 7.2.2.28**, in the form used by the
proof of Theorem 7.2.2.29. For every `k`-gerbe `x` with `k ≥ 2` there is an Eilenberg-MacLane object
`p : s ⟶ E` of degree `k + 1` (the object `K(A, k + 1)` for the band `A` of `x`) and a global
section `c : t ⟶ E` (the class of `x` in `H^{k+1}(X; A)`) such that `x` has a global section if and
only if `c` is the base point `t ⟶ s ⟶ E`. The source proves this for every `∞`-topos; it is not
proved here. -/
def GerbeObstructionClasses (t : C _⦋0⦌) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : C _⦋0⦌, IsGerbe k x →
    ∃ (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
      (c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p)),
      IsEilenbergMacLaneObject (k + 1) p ∧
        (Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) ↔
          ∃ e : HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) p),
            c = e ≫ homMk (evaluatedEdge p))

/-- The condition of HTT Theorem 7.2.2.29 is monotone in `n`. -/
theorem HasTruncatedGlobalSections.mono {t : C _⦋0⦌} {n n' : ℕ}
    (h : HasTruncatedGlobalSections C t n) (hn : n ≤ n') : HasTruncatedGlobalSections C t n' :=
  fun x hx hxt ↦ h x (hx.mono (by exact_mod_cast hn)) hxt

/-- An `∞`-category of homotopy dimension `≤ n` satisfies the condition of HTT Theorem 7.2.2.29:
there every `n`-connective object, truncated or not, has a global section. -/
theorem HasHomotopyDimensionLE.hasTruncatedGlobalSections [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) {n : ℕ} (h : HasHomotopyDimensionLE C t n) :
    HasTruncatedGlobalSections C t n := by
  intro x hx _
  obtain ⟨e, he, he'⟩ := ht.exists_hom x
  exact h x (Edge.mk e he he') ((isNConnectiveObject_iff ht _).1 hx)

/-! ### Global sections give vanishing cohomology -/

/-- A global section `t ⟶ x` of an `(n + 1)`-connective object is `n`-connective. -/
private theorem isNConnective_globalSection' (hC : ConnectivityAmbient C) {n : ℕ} {t x : C _⦋0⦌}
    (ht : IsFinal C t)
    (hx : IsNConnectiveObject (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x)
    (s : Edge t x) : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) s := by
  have := hC.quasicategory
  obtain ⟨e, he, he'⟩ := ht.exists_hom x
  let g : Edge x t := Edge.mk e he he'
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal' ht
  refine hC.isNConnective_of_comp_of_succ (g := g) (h := Edge.id t) (hT.hom_ext _ _)
    ((isNConnectiveObject_iff ht g).1 hx) (isNConnective_of_isIso _ ?_ _)
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- **First half of the proof of HTT Theorem 7.2.2.29.** Suppose that every `n`-connective truncated
object has a global section. Let `x` be `(n + 1)`-connective and `k`-truncated. Then any two global
sections of `x` are homotopic. -/
theorem HasTruncatedGlobalSections.homMk_eq (hC : ConnectivityAmbient C) {n : ℕ} {t x : C _⦋0⦌}
    (ht : IsFinal C t) (hn : HasTruncatedGlobalSections C t n)
    (hx : IsNConnectiveObject (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x) {k : ℤ}
    (hk : -2 ≤ k) (hxk : IsTruncatedObject k x) (s s' : Edge t x) : homMk s = homMk s' := by
  have := hC.quasicategory
  obtain ⟨w, q, q', σ, hσ, h⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration s s'
  have htk := isTruncatedObject_of_isFinal ht hk
  have hq : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) q :=
    hC.isNConnective_of_isPullbackSquare hσ h (isNConnective_globalSection' hC ht hx s')
  have hqk : IsTruncatedMorphism k q := hσ.isTruncatedMorphism_left h
    ((isTruncatedObject_source_iff_isTruncatedMorphism hxk s').1 htk)
  obtain ⟨r⟩ := hn w (isNConnectiveObject_iff_exists.2 ⟨t, q, ht, hq⟩)
    ⟨k, (isTruncatedObject_source_iff_isTruncatedMorphism htk q).2 hqk⟩
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal' ht
  have h₁ : homMk r ≫ homMk q = 𝟙 _ := hT.hom_ext _ _
  have h₂ : homMk r ≫ homMk q' = 𝟙 _ := hT.hom_ext _ _
  have := congrArg (homMk r ≫ ·) h.homMk_comp_eq
  rwa [← Category.assoc, ← Category.assoc, h₁, h₂, Category.id_comp, Category.id_comp] at this

/-- **HTT Theorem 7.2.2.29, the implication "global sections ⇒ cohomological dimension `≤ n`".**
If every `n`-connective truncated object has a global section, then every Eilenberg-MacLane object
`1 ⟶ E` of degree `k > n` has at most one global section up to homotopy, that is, `H^k` vanishes.
Here `n ≥ 0` is arbitrary. -/
theorem HasTruncatedGlobalSections.subsingleton_of_isEilenbergMacLaneObject
    (hC : ConnectivityAmbient C) {n : ℕ} {t : C _⦋0⦌} (ht : IsFinal C t)
    (hn : HasTruncatedGlobalSections C t n) {k : ℕ} (hk : n < k)
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (hp : IsEilenbergMacLaneObject k p) :
    Subsingleton (HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p)) := by
  have := hC.quasicategory
  obtain ⟨-, hpk, hpc⟩ := isEilenbergMacLaneObject_iff.1 hp
  refine ⟨fun φ φ' ↦ ?_⟩
  obtain ⟨s, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨s', rfl⟩ := exists_edge_of_homotopyCategory_hom φ'
  exact hn.homMk_eq hC ht (hpc.mono (by exact_mod_cast hk)) (by omega) hpk s s'

/-! ### Vanishing cohomology gives global sections -/

section Converse

variable {X : SSet.{u + 1}} {t : X _⦋0⦌}

/-- Every global section in the homotopy category is represented by an edge. -/
private theorem nonempty_edge_of_hom [X.Quasicategory] {x : X _⦋0⦌}
    (φ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) : Nonempty (Edge t x) := by
  obtain ⟨s, -⟩ := exists_edge_of_homotopyCategory_hom φ
  exact ⟨s⟩

/-- The induction of the proof of HTT Theorem 7.2.2.29: an `n`-connective `(m - 2)`-truncated object
has a global section. -/
private theorem nonempty_globalSection_of_subsingleton (hX : IsInfinityTopos.{u, u + 1} X)
    (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n) (hG : GerbeObstructionClasses X t)
    (hV : ∀ k : ℕ, n < k → ∀ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) :
    ∀ m : ℕ, ∀ x : X _⦋0⦌, IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x →
      IsTruncatedObject ((m : ℤ) - 2) x →
        Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal' ht
  intro m
  induction m with
  | zero =>
    intro x _ hx
    have hx' : IsFinal X x := (isTruncatedObject_neg_two_iff_isFinal x).1 (by simpa using hx)
    obtain ⟨e, he, he'⟩ := hx'.exists_hom t
    exact ⟨homMk (Edge.mk e he he')⟩
  | succ m ih =>
    intro x hxc hxt
    obtain ⟨e, he, he'⟩ := ht.exists_hom x
    let f : Edge x t := Edge.mk e he he'
    have hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
      (isNConnectiveObject_iff ht f).1 hxc
    by_cases hmn : m ≤ n
    · -- `x` is `n`-connective and `(n - 1)`-truncated, hence final.
      have hft : IsTruncatedMorphism ((n : ℤ) - 1) f :=
        (isTruncatedObject_source_iff_isTruncatedMorphism
          (isTruncatedObject_of_isFinal ht (by omega)) f).1 (hxt.mono (by push_cast; omega))
      have hf' : IsNConnective (connectivityDegreeOfInt ((n : ℤ) - 1 + 1)) f := by
        rwa [sub_add_cancel, connectivityDegreeOfInt_natCast]
      have := hC.isIso_homMk_of_isNConnective_of_isTruncatedMorphism hf' hft
      exact ⟨inv (homMk f)⟩
    · -- `x` is `K`-truncated with `K ≥ n ≥ 2`.
      obtain ⟨K, rfl⟩ : ∃ K : ℕ, m = K + 1 := ⟨m - 1, by omega⟩
      have hKn : n ≤ K := by omega
      have hK₂ : ((K + 1 + 1 : ℕ) : ℤ) - 2 = (K : ℤ) := by push_cast; ring
      have hxK : IsTruncatedObject (K : ℤ) x := by rw [← hK₂]; exact hxt
      obtain ⟨z, g, p, hgp, hg, hp⟩ :=
        hX.exists_connective_truncated_factorization (n := (K : ℤ) - 1) (by omega) f
      rw [sub_add_cancel, connectivityDegreeOfInt_natCast] at hg
      have hz : IsTruncatedObject ((K : ℤ) - 1) z :=
        (isTruncatedObject_source_iff_isTruncatedMorphism
          (isTruncatedObject_of_isFinal ht (by omega)) p).2 hp
      have hzc : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) z :=
        isNConnectiveObject_iff_exists.2
          ⟨t, p, ht, (hC.isNConnective_iff_comp hgp (hg.mono (by exact_mod_cast hKn))).2 hf⟩
      have hK₁ : ((K + 1 : ℕ) : ℤ) - 2 = (K : ℤ) - 1 := by push_cast; ring
      obtain ⟨σ⟩ := ih z hzc (by rw [hK₁]; exact hz)
      obtain ⟨σe, rfl⟩ := exists_edge_of_homotopyCategory_hom σ
      -- The fibre `w = t ×_z x` of `g` over the section `σe`.
      obtain ⟨w, q, q', S, hS, hsq⟩ :=
        exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration σe g
      have hq : IsNConnective ((K : WithTop ℕ) : WithBot (WithTop ℕ)) q :=
        hC.isNConnective_of_isPullbackSquare hS hsq hg
      have hgt : IsTruncatedMorphism (K : ℤ) g :=
        (isTruncatedObject_source_iff_isTruncatedMorphism (hz.mono (by omega)) g).1 hxK
      have hwt : IsTruncatedObject (K : ℤ) w :=
        (isTruncatedObject_source_iff_isTruncatedMorphism
          (isTruncatedObject_of_isFinal ht (by omega)) q).2 (hS.isTruncatedMorphism_left hsq hgt)
      obtain ⟨E, c, hE, hiff⟩ := hG K (by omega) w
        ⟨isNConnectiveObject_iff_exists.2 ⟨t, q, ht, hq⟩, hwt⟩
      have hsub := hV (K + 1) (by omega) E hE
      obtain ⟨hs⟩ := isTerminal_mk_of_isFinal' (isEilenbergMacLaneObject_iff.1 hE).1
      obtain ⟨r⟩ := hiff.2 ⟨hs.from _, Subsingleton.elim _ _⟩
      exact ⟨r ≫ homMk q'⟩

/-- **HTT Theorem 7.2.2.29, the implication "cohomological dimension `≤ n` ⇒ global sections"**,
for `n ≥ 2`, assuming the classification of gerbes (`GerbeObstructionClasses`, HTT Corollary
7.2.2.27 with Remark 7.2.2.28). If every Eilenberg-MacLane object of degree `k > n` has at most one
global section up to homotopy, then every `n`-connective truncated object has a global section. -/
theorem IsInfinityTopos.hasTruncatedGlobalSections_of_subsingleton
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t)
    (hV : ∀ k : ℕ, n < k → ∀ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) :
    HasTruncatedGlobalSections X t n := by
  have := hX.connectivityAmbient.quasicategory
  rintro x hxc ⟨k, hk⟩
  obtain ⟨φ⟩ := nonempty_globalSection_of_subsingleton hX ht hn hG hV (k + 2).toNat x hxc
    (hk.mono (by omega))
  exact nonempty_edge_of_hom φ

/-- **HTT Theorem 7.2.2.29.** Let `X` be an `∞`-topos with final object `t` and let `n ≥ 2`. Then
`X` has cohomological dimension `≤ n` (every Eilenberg-MacLane object of degree `k > n` has, up to
homotopy, at most one global section) if and only if every `n`-connective truncated object of `X`
has a global section. The implication from right to left is unconditional
(`HasTruncatedGlobalSections.subsingleton_of_isEilenbergMacLaneObject`); the other one assumes the
classification of gerbes, HTT Corollary 7.2.2.27 with Remark 7.2.2.28 (`GerbeObstructionClasses`). -/
theorem IsInfinityTopos.subsingleton_iff_hasTruncatedGlobalSections
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t) :
    (∀ k : ℕ, n < k → ∀ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) ↔
      HasTruncatedGlobalSections X t n :=
  ⟨hX.hasTruncatedGlobalSections_of_subsingleton ht hn hG, fun h _ hk _ hp ↦
    h.subsingleton_of_isEilenbergMacLaneObject hX.connectivityAmbient ht hk hp⟩

end Converse

end

end HigherToposTheory
