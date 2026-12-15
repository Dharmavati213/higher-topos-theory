module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.SmoothMaps
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# Cofinal maps of simplicial sets

HTT Definition 4.1.1.1, Remark 4.1.1.2, Warning 4.1.1.4 and Corollaries
4.1.1.11 and 4.1.1.12 (April 9, 2017, printed pp. 223–228,
[PDF pp. 241–246](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=241)),
and Definition 4.1.2.9 (printed p. 232, PDF p. 250).

The Book predicates use the Book right fibrations and right anodyne maps.
They are equivalent to the shared predicates
`LeanFormalizations.Quasicategories.IsRightCofinal` and
`LeanFormalizations.Quasicategories.smoothMaps`, whose theorems we reuse.

All simplicial sets lie in `SSet.{u}`. Cofinality of a map in `SSet.{u}`
tests the right fibrations whose total space also lies in `SSet.{u}`. The
universe `u` plays the role of the universe U(κ) fixed in HTT §1.2.15, whose
members are called small. By Corollary 4.1.1.12 the test is expected to be
insensitive to enlarging the universe, but that invariance is not formalized
here. The colimit criterion of Proposition 4.1.1.8, which quantifies over
large ∞-categories such as the ∞-category of spaces, is not treated here.

We also record assertions (1) and (4) of Proposition 4.1.1.3 and the case of
assertion (2) in which the first map is right anodyne. The general assertion
(2) is in `HigherToposTheory.Chapter4.CofinalComposition`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed MorphismProperty
open LeanFormalizations.Quasicategories
  (IsRightCofinal HasSimplicialHomotopyInverse sectionSpace sectionSpaceRestriction
   rightFibrations rightHornInclusions rightAnodyneExtensions smoothMaps
   isRightCofinal_of_rightAnodyne isRightCofinal_of_rlp_monomorphisms
   isRightCofinal_comp_iff_of_rightAnodyne isRightCofinal_iff_rlp_rightFactor
   isRightCofinal_terminalEndpoint not_isRightCofinal_initialEndpoint
   terminalHornIso_hom_ι)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet

/-- HTT Definition 4.1.1.1. A map `p : S ⟶ T` is cofinal if for every
right fibration `q : X ⟶ T` restriction along `p` from the simplicial set of
sections `Map_T(T, X)` to `Map_T(S, X)` is a homotopy equivalence, that is,
it has an inverse up to simplicial homotopy. Both section spaces are the
actual fibers of the function-space maps `X^T ⟶ T^T` and `X^S ⟶ T^S` over the
vertices `𝟙 T` and `p ≫ 𝟙 T`. They are Kan complexes by Remark 4.1.1.2, so
simplicial homotopy is an equivalence relation on maps into them. The total
spaces `X` range over `SSet.{u}`. -/
def IsCofinal {S T : SSet.{u}} (p : S ⟶ T) : Prop :=
  ∀ ⦃X : SSet.{u}⦄ (q : X ⟶ T), IsRightFibration q →
    HasSimplicialHomotopyInverse (sectionSpaceRestriction p q (𝟙 T))

/-- The Book cofinality predicate is the shared right cofinality test. -/
theorem isCofinal_iff_isRightCofinal {S T : SSet.{u}} (p : S ⟶ T) :
    IsCofinal p ↔ IsRightCofinal p :=
  ⟨fun h _ q hq ↦ h q ((isRightFibration_iff_rightFibrations q).2 hq),
    fun h _ q hq ↦ h q ((isRightFibration_iff_rightFibrations q).1 hq)⟩

/-- A right fibration `q : X ⟶ T` induces a right fibration `X^S ⟶ T^S` of
simplicial function spaces (HTT Remark 4.1.1.2). -/
theorem isRightFibration_ihom_map (S : SSet.{u}) {X T : SSet.{u}} {q : X ⟶ T}
    (hq : IsRightFibration q) : IsRightFibration ((ihom S).map q) :=
  (isRightFibration_iff_rightFibrations _).2
    (rightFibrations_ihom_map S ((isRightFibration_iff_rightFibrations q).1 hq))

/-- HTT Remark 4.1.1.2. For a right fibration `q : X ⟶ T` and a map
`g : S ⟶ T`, the simplicial set of sections `Map_T(S, X)` is the fiber of
`X^S ⟶ T^S` over the vertex `g` and is a Kan complex. Taking `g = 𝟙 T` gives
`Map_T(T, X)`. -/
theorem kanComplex_sectionSpace_of_isRightFibration {S T X : SSet.{u}} {q : X ⟶ T}
    (hq : IsRightFibration q) (g : S ⟶ T) : (sectionSpace q g).KanComplex :=
  sectionSpace_kanComplex_of_rightFibration q ((isRightFibration_iff_rightFibrations q).1 hq) g

private theorem trivialKanFibrations_iff_rlp {X Y : SSet.{u}} (p : X ⟶ Y) :
    trivialKanFibrations p ↔ (monomorphisms SSet.{u}).rlp p := by
  rw [SSet.rlp_monomorphisms]

/-- Right anodyne maps are cofinal (the "if" direction of HTT
Proposition 4.1.1.3(4)). -/
theorem isCofinal_of_isRightAnodyne {S T : SSet.{u}} {i : S ⟶ T} (hi : IsRightAnodyne i) :
    IsCofinal i :=
  (isCofinal_iff_isRightCofinal i).2
    (isRightCofinal_of_rightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions i).1 hi))

/-- Trivial Kan fibrations are cofinal. -/
theorem isCofinal_of_trivialKanFibrations {S T : SSet.{u}} {p : S ⟶ T}
    (hp : trivialKanFibrations p) : IsCofinal p :=
  (isCofinal_iff_isRightCofinal p).2
    (isRightCofinal_of_rlp_monomorphisms ((trivialKanFibrations_iff_rlp p).1 hp))

/-- Isomorphisms are cofinal (HTT Proposition 4.1.1.3(1)). -/
theorem isCofinal_of_isIso {S T : SSet.{u}} (p : S ⟶ T) [IsIso p] : IsCofinal p :=
  isCofinal_of_trivialKanFibrations (rlp_of_isIso _ p)

/-- Precomposition with a right anodyne map preserves and reflects
cofinality (the case of HTT Proposition 4.1.1.3(2) with `f` right anodyne). -/
theorem isCofinal_comp_iff_of_isRightAnodyne {A S T : SSet.{u}} {i : A ⟶ S}
    (hi : IsRightAnodyne i) (f : S ⟶ T) : IsCofinal (i ≫ f) ↔ IsCofinal f := by
  rw [isCofinal_iff_isRightCofinal, isCofinal_iff_isRightCofinal]
  exact isRightCofinal_comp_iff_of_rightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions i).1 hi) f

/-- Trivial Kan fibrations are right fibrations. -/
theorem isRightFibration_of_trivialKanFibrations {X S : SSet.{u}} {p : X ⟶ S}
    (hp : trivialKanFibrations p) : IsRightFibration p :=
  fun _ _ _ ↦ (trivialKanFibrations_iff_rlp p).1 hp _ (monomorphisms.infer_property _)

/-- HTT Corollary 4.1.1.11. A map of simplicial sets is a cofinal right
fibration if and only if it is a trivial Kan fibration. -/
theorem isCofinal_and_isRightFibration_iff_trivialKanFibrations {X S : SSet.{u}}
    (p : X ⟶ S) : IsCofinal p ∧ IsRightFibration p ↔ trivialKanFibrations p :=
  ⟨fun ⟨h, hp⟩ ↦ (trivialKanFibrations_iff_rlp p).2
      (((isCofinal_iff_isRightCofinal p).1 h).rlp_of_rightFibrations
        ((isRightFibration_iff_rightFibrations p).1 hp)),
    fun h ↦ ⟨isCofinal_of_trivialKanFibrations h, isRightFibration_of_trivialKanFibrations h⟩⟩

/-- HTT Corollary 4.1.1.11 for a given right fibration. -/
theorem isCofinal_iff_trivialKanFibrations_of_isRightFibration {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsRightFibration p) : IsCofinal p ↔ trivialKanFibrations p :=
  ⟨fun h ↦ (isCofinal_and_isRightFibration_iff_trivialKanFibrations p).1 ⟨h, hp⟩,
    isCofinal_of_trivialKanFibrations⟩

/-- HTT Corollary 4.1.1.12. A map `f : X ⟶ Z` is cofinal if and only if it
factors as a right anodyne map `X ⟶ Y` followed by a trivial Kan fibration
`Y ⟶ Z`. -/
theorem isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations {X Z : SSet.{u}}
    (f : X ⟶ Z) :
    IsCofinal f ↔ ∃ (Y : SSet.{u}) (i : X ⟶ Y) (g : Y ⟶ Z),
      IsRightAnodyne i ∧ trivialKanFibrations g ∧ i ≫ g = f := by
  constructor
  · intro h
    let F := factorizationData rightAnodyneExtensions rightFibrations f
    exact ⟨F.Z, F.i, F.p, (isRightAnodyne_iff_rightAnodyneExtensions F.i).2 F.hi,
      (trivialKanFibrations_iff_rlp F.p).2
        ((isRightCofinal_iff_rlp_rightFactor f F).1 ((isCofinal_iff_isRightCofinal f).1 h)),
      F.fac⟩
  · rintro ⟨Y, i, g, hi, hg, rfl⟩
    exact (isCofinal_comp_iff_of_isRightAnodyne hi g).2 (isCofinal_of_trivialKanFibrations hg)

/-- An inclusion of simplicial sets is cofinal if and only if it is right
anodyne (HTT Proposition 4.1.1.3(4)). -/
theorem isCofinal_iff_isRightAnodyne_of_mono {K K' : SSet.{u}} (i : K ⟶ K') [Mono i] :
    IsCofinal i ↔ IsRightAnodyne i := by
  refine ⟨fun h ↦ ?_, isCofinal_of_isRightAnodyne⟩
  obtain ⟨Y, j, q, hj, hq, fac⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations i).1 h
  have sq : CommSq j i q (𝟙 K') := ⟨by rw [fac, Category.comp_id]⟩
  have : HasLiftingProperty i q :=
    (trivialKanFibrations_iff_rlp q).1 hq i (monomorphisms.infer_property i)
  let retract : RetractArrow i j :=
    { i := Arrow.homMk (𝟙 K) sq.lift (by simp)
      r := Arrow.homMk (𝟙 K) q (by simp [fac])
      retract := by ext <;> simp }
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at hj ⊢
  exact rightFibrations.llp.of_retract retract hj

private theorem isRightAnodyne_terminalEndpoint :
    IsRightAnodyne (stdSimplex.{u}.δ (0 : Fin 2)) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions, ← terminalHornIso_hom_ι]
  apply rightFibrations.llp.comp_mem _ _ (llp_of_isIso _ _)
  exact fun _ _ q hq ↦ hq _ (rightHornInclusions.intro (1 : Fin 2) (by decide))

/-- The terminal vertex `{1} ⊆ Δ[1]` is cofinal. -/
theorem isCofinal_terminalEndpoint : IsCofinal (stdSimplex.{u}.δ (0 : Fin 2)) :=
  (isCofinal_iff_isRightCofinal _).2 isRightCofinal_terminalEndpoint

/-- The initial vertex `{0} ⊆ Δ[1]` is not cofinal. -/
theorem not_isCofinal_initialEndpoint : ¬ IsCofinal (stdSimplex.{u}.δ (1 : Fin 2)) :=
  fun h ↦ not_isRightCofinal_initialEndpoint ((isCofinal_iff_isRightCofinal _).1 h)

/-- The collapse of `Δ[1]` to the point is cofinal. It is not a
monomorphism. -/
theorem isCofinal_stdSimplexOne_toPoint (g : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : IsCofinal g := by
  rw [← isCofinal_comp_iff_of_isRightAnodyne isRightAnodyne_terminalEndpoint,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ g) (𝟙 _)]
  exact isCofinal_of_isIso _

/-- HTT Warning 4.1.1.4. Cofinal maps do not satisfy two-out-of-three:
there are maps `f : K ⟶ K'` and `g : K' ⟶ K''` such that `g` and `f ≫ g` are
cofinal but `f` is not. Here `f` is the initial vertex of `Δ[1]` and `g` is
the collapse of `Δ[1]` to the point. -/
theorem exists_isCofinal_comp_not_isCofinal :
    ∃ (K K' K'' : SSet.{u}) (f : K ⟶ K') (g : K' ⟶ K''),
      IsCofinal g ∧ IsCofinal (f ≫ g) ∧ ¬ IsCofinal f := by
  refine ⟨Δ[0], Δ[1], Δ[0], stdSimplex.δ 1, stdSimplex.isTerminalObj₀.from _,
    isCofinal_stdSimplexOne_toPoint _, ?_, not_isCofinal_initialEndpoint⟩
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ _) (𝟙 _)]
  exact isCofinal_of_isIso _

/-- HTT Definition 4.1.2.9, through condition (1) of Proposition 4.1.2.8.
A map `p : X ⟶ Y` is smooth if for every right anodyne map `i : A ⟶ B` over
`Y` the induced map `A ×_Y X ⟶ B ×_Y X` is right anodyne. -/
def IsSmooth {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ ⦃A B : Over Y⦄ (i : A ⟶ B), IsRightAnodyne i.left →
    IsRightAnodyne ((Over.pullback p).map i).left

/-- The Book smoothness predicate is the shared one. -/
theorem isSmooth_iff_smoothMaps {X Y : SSet.{u}} (p : X ⟶ Y) : IsSmooth p ↔ smoothMaps p :=
  ⟨fun h _ _ i hi ↦ (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (h i ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hi)),
    fun h _ _ i hi ↦ (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (h i ((isRightAnodyne_iff_rightAnodyneExtensions _).1 hi))⟩

end HigherToposTheory
