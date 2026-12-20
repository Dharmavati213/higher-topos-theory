module

public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Relative colimits and categorical equivalences

[HTT Remark 4.3.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=279)
(April 2017, printed p. 261). Let `f : C ⟶ D` be an inner fibration and `p : K ⋆ Δ⁰ ⟶ C` a cone
with base `p₀`. The cone is an `f`-colimit diagram (Definition 4.3.1.1) exactly when the relative
undercategory comparison `φ : C_{p/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f p/}` is a categorical
equivalence. Indeed `φ` is a left fibration (Proposition 2.1.2.1), hence a coCartesian fibration
(Proposition 2.4.2.4) and a categorical fibration over its original base (the dual of
Proposition 3.3.1.7), and a categorical fibration that is a categorical equivalence lifts against
all monomorphisms. This first assertion holds for arbitrary simplicial sets `K`, `C` and `D`.

The second assertion compares `φ` with the Joyal homotopy pullback of the square of
undercategories. Here `D` is assumed to be a quasicategory. Then `C` and all four undercategories
are quasicategories, and restriction `D_{f p/} ⟶ D_{f p₀/}` is a left fibration
(`isLeftFibration_simplicialUndercategoryRestrict`), so a categorical fibration. The strict pullback
is therefore a Joyal homotopy pullback, and the square is homotopy Cartesian in the sense of
`IsJoyalHomotopyCartesian` exactly when `φ` is a categorical equivalence. The printed argument for
the restriction map uses Proposition 2.1.2.1 for `D ⟶ Δ⁰`, which needs `D` to be an ∞-category,
and `IsJoyalHomotopyCartesian` is the fixed-base test for quasicategories.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For a monomorphic diagram restriction `k` and an inner fibration `q`, the relative
undercategory comparison is a trivial Kan fibration exactly when it is a weak categorical
equivalence. It is a left fibration (HTT Proposition 2.1.2.1), hence a categorical fibration
over its original base, and categorical fibrations that are categorical equivalences are the maps
lifting against all monomorphisms. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y) [InnerFibration q] :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q) ↔
      categoricalEquivalences (simplicialUndercategoryRelativeComparison k p q) := by
  have hφ : categoricalFibrations (simplicialUndercategoryRelativeComparison k p q) :=
    (isLeftFibration_simplicialUndercategoryRelativeComparison k p q).isCocartesianFibration
      |>.categoricalFibrations_of_arbitrary_base
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hφ, h⟩⟩

/-- **HTT Remark 4.3.1.2, first assertion.** For an inner fibration `f : C ⟶ D` and a cone
`p : K ⋆ Δ⁰ ⟶ C`, `p` is an `f`-colimit diagram exactly when the relative undercategory comparison
`C_{p/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f p/}` is a categorical equivalence in the sense of HTT
Definition 1.1.5.14. All simplicial sets are arbitrary and lie in one universe. -/
theorem isPRelativeColimitDiagram_iff_isCategoricalEquivalence {K C D : SSet.{u}} (f : C ⟶ D)
    [InnerFibration f] (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔ SimplicialMap.IsCategoricalEquivalence
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f) := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_categoricalEquivalences
    _ p f

/-- HTT Remark 4.3.1.2, first assertion, with the weak categorical equivalences
`SSet.categoricalEquivalences`. -/
theorem isPRelativeColimitDiagram_iff_categoricalEquivalences {K C D : SSet.{u}} (f : C ⟶ D)
    [InnerFibration f] (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔ categoricalEquivalences
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) p f) := by
  rw [isPRelativeColimitDiagram_iff_isCategoricalEquivalence,
    SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]

section HomotopyCartesian

/-- Restriction `S_{qp/} ⟶ S_{qpi/}` of undercategories of a quasicategory along a monomorphism is a
categorical fibration. -/
private theorem categoricalFibrations_restrict {A B X S : SSet.{u}} [S.Quasicategory]
    (i : A ⟶ B) [Mono i] (p : B ⟶ X) (q : X ⟶ S) :
    categoricalFibrations
      (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)) :=
  (isLeftFibration_simplicialUndercategoryRestrict i (p ≫ q)).isCocartesianFibration
    |>.categoricalFibrations_of_arbitrary_base

private theorem quasicategory_restrictedSource {A B X S : SSet.{u}} [S.Quasicategory]
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) [InnerFibration q] :
    (simplicialUndercategory (i ≫ p)).Quasicategory := by
  let : X.Quasicategory := quasicategory_of_innerFibration q
  exact quasicategory_simplicialUndercategory (i ≫ p)

/-- HTT Remark 4.3.1.2 for an ∞-category `S`: the strict pullback
`X_{pi/} ×_{S_{qpi/}} S_{qp/}` is a Joyal homotopy pullback. The cospan leg from `S_{qp/}` is the
restriction `S_{qp/} ⟶ S_{qpi/}`, a categorical fibration. -/
theorem isJoyalHomotopyCartesian_relativeSimplicialUndercategory {A B X S : SSet.{u}}
    [S.Quasicategory] (i : A ⟶ B) [Mono i] (p : B ⟶ X) (q : X ⟶ S) [InnerFibration q] :
    IsJoyalHomotopyCartesian
      (pullback.snd (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)))
      (pullback.fst (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)))
      (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))
      (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp)) := by
  let := quasicategory_restrictedSource i p q
  exact IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (categoricalFibrations_restrict i p q)

/-- For an ∞-category `S`, the square of undercategories with vertices `X_{p/}`, `S_{qp/}`,
`X_{pi/}` and `S_{qpi/}` is Joyal homotopy Cartesian exactly when the relative undercategory
comparison is a weak categorical equivalence. -/
theorem isJoyalHomotopyCartesian_simplicialUndercategory_iff_categoricalEquivalences
    {A B X S : SSet.{u}} [S.Quasicategory] (i : A ⟶ B) [Mono i] (p : B ⟶ X) (q : X ⟶ S)
    [InnerFibration q] :
    IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp))
        (simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))
        (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp)) ↔
      categoricalEquivalences (simplicialUndercategoryRelativeComparison i p q) := by
  let := quasicategory_restrictedSource i p q
  let := quasicategory_simplicialUndercategory (i ≫ p ≫ q)
  let φ := simplicialUndercategoryRelativeComparison i p q
  let bottom := simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp)
  let right := simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp)
  have sq : CommSq (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp))
      (simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp)) right bottom := ⟨by
    have h := simplicialUndercategoryRelativeComparison i p q ≫= pullback.condition
    simp only [simplicialUndercategoryRelativeComparison_fst_assoc,
      simplicialUndercategoryRelativeComparison_snd_assoc] at h
    exact h.symm⟩
  rw [isJoyalHomotopyCartesian_iff_of_fibrantCospan sq (𝟙 _) (𝟙 _) (Category.id_comp _)
    (Category.id_comp _) (categoricalFibrations_restrict i p q) (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _)]
  have hgap : joyalPullbackGap sq (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _) =
      φ ≫ (pullbackSymmetry bottom right).hom := by
    apply pullback.hom_ext <;> simp [φ, bottom, right]
  rw [hgap]
  exact categoricalEquivalences.cancel_right_of_respectsIso _ _

end HomotopyCartesian

/-- **HTT Remark 4.3.1.2, second assertion, for an ∞-category `D`.** Let `f : C ⟶ D` be an inner
fibration into a quasicategory and `p : K ⋆ Δ⁰ ⟶ C` a cone with base `p₀`. Then `p` is an
`f`-colimit diagram exactly when the square of undercategories
`C_{p/} ⟶ D_{f p/}`, `C_{p/} ⟶ C_{p₀/}`, `D_{f p/} ⟶ D_{f p₀/}`, `C_{p₀/} ⟶ D_{f p₀/}`
is Joyal homotopy Cartesian. -/
theorem isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian {K C D : SSet.{u}}
    [D.Quasicategory] (f : C ⟶ D) [InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔
      IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := p ≫ f) p (𝟙 _) f (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p) p
          (simplicialJoinInl K Δ[0]) (𝟙 C) (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f) (p ≫ f)
          (simplicialJoinInl K Δ[0]) (𝟙 D) (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl K Δ[0] ≫ p ≫ f)
          (simplicialJoinInl K Δ[0] ≫ p) (𝟙 K) f (by simp)) := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  rw [isPRelativeColimitDiagram_iff_categoricalEquivalences,
    isJoyalHomotopyCartesian_simplicialUndercategory_iff_categoricalEquivalences]

end HigherToposTheory
