module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Joyal homotopy pullbacks along Cartesian fibrations

[HTT Corollary 3.3.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=224),
April 2017 edition, printed p. 206. Replace the base by a quasicategory, extend the Cartesian
fibration, and factor the other leg over the replacement base. The comparison from the
original pullback to the pullback of this fibrant cospan retains both original projections.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {P X B Y : SSet.{u}} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

/-- The gap from the original square to the pullback of a cospan over a new base. -/
noncomputable def joyalPullbackGapOver (sq : CommSq a b p q)
    {X' B' Y' : SSet.{u}} {p' : X' ⟶ Y'} {q' : B' ⟶ Y'} (k : Y ⟶ Y')
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p ≫ k) (hj : j ≫ q' = q ≫ k) :
    P ⟶ pullback p' q' :=
  pullback.lift (a ≫ i) (b ≫ j) (by rw [Category.assoc, Category.assoc, hi, hj, sq.w_assoc])

@[reassoc (attr := simp)]
theorem joyalPullbackGapOver_fst (sq : CommSq a b p q)
    {X' B' Y' : SSet.{u}} {p' : X' ⟶ Y'} {q' : B' ⟶ Y'} (k : Y ⟶ Y')
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p ≫ k) (hj : j ≫ q' = q ≫ k) :
    joyalPullbackGapOver sq k i j hi hj ≫ pullback.fst p' q' = a ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem joyalPullbackGapOver_snd (sq : CommSq a b p q)
    {X' B' Y' : SSet.{u}} {p' : X' ⟶ Y'} {q' : B' ⟶ Y'} (k : Y ⟶ Y')
    (i : X ⟶ X') (j : B ⟶ B') (hi : i ≫ p' = p ≫ k) (hj : j ≫ q' = q ≫ k) :
    joyalPullbackGapOver sq k i j hi hj ≫ pullback.snd p' q' = b ≫ j :=
  pullback.lift_snd _ _ _

/-- The Joyal homotopy Cartesian condition for a square of arbitrary simplicial sets. The
replacement cospan has a quasicategory base and two categorical fibrations, and the comparison
is a categorical equivalence on each cospan entry and on the induced gap map. -/
structure IsJoyalHomotopyCartesianOver (a : P ⟶ X) (b : P ⟶ B) (p : X ⟶ Y) (q : B ⟶ Y) :
    Prop extends CommSq a b p q where
  exists_replacement :
    ∃ (X' B' Y' : SSet.{u}) (_ : Y'.Quasicategory) (p' : X' ⟶ Y') (q' : B' ⟶ Y')
      (k : Y ⟶ Y') (i : X ⟶ X') (j : B ⟶ B')
      (hi : i ≫ p' = p ≫ k) (hj : j ≫ q' = q ≫ k),
      categoricalFibrations p' ∧ categoricalFibrations q' ∧
        categoricalEquivalences k ∧ categoricalEquivalences i ∧ categoricalEquivalences j ∧
        categoricalEquivalences (joyalPullbackGapOver ⟨w⟩ k i j hi hj)

private theorem extension_baseChange_equivalence
    {V : SSet.{u}} {r : V ⟶ Y} {m : X ⟶ V} (hm : m ≫ r = p)
    (hp : IsCartesianFibration p) (hr : IsCartesianFibration r)
    (he : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge r (e ≫ m))
    (hf : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hm v)) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap hm q) := by
  subst p
  exact categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers m r q hp hr he
    (fun v ↦ hf (SSet.const v))

/-- **HTT Corollary 3.3.1.4.** A strict pullback along a Cartesian fibration is Joyal
homotopy Cartesian over any simplicial base. -/
theorem IsJoyalHomotopyCartesianOver.of_isPullback (sq : IsPullback a b p q)
    (hp : IsCartesianFibration p) : IsJoyalHomotopyCartesianOver a b p q := by
  let k := quasicategoryReplacementUnit.app Y
  obtain ⟨X', p', hp', hr, f, hFib⟩ := hp.exists_extension_of_innerAnodyne
    (innerAnodyneExtensions_quasicategoryReplacementUnit Y)
  let m : X ⟶ pullback p' k := f.left.hom
  have hm : m ≫ pullback.snd p' k = p := congrArg MarkedSSet.Hom.hom (Over.w f)
  have hEdges (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsCartesianEdge p e) :
      IsCartesianEdge (pullback.snd p' k) (e ≫ m) := f.left.map_mem he
  have hTotal : SimplicialMap.IsCategoricalEquivalence m :=
    ((cartesianFibrationEquivalence_tfae hp hr m hm hEdges).out 2 1).1 hFib
  have hk := (innerAnodyneExtensions_quasicategoryReplacementUnit Y).categoricalEquivalence
  let i := m ≫ pullback.fst p' k
  have hi : i ≫ p' = p ≫ k := by
    dsimp only [i]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hm]
  have hiEquiv := hTotal.comp
    (hp'.isCategoricalEquivalence_pullback_fst (.of_categoricalEquivalences _ hk))
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations (q ≫ k)
  have hj := (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
  have hCart := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p' d.p) hp'
  have hLast := hCart.isCategoricalEquivalence_pullback_fst (.of_categoricalEquivalences _ hj)
  let extend := (pullbackLeftPullbackSndIso p' k q).hom
  let reindex := (pullback.congrHom (f₁ := p') rfl d.fac.symm).hom
  let finish := (pullbackLeftPullbackSndIso p' d.p d.i).inv
  have hgap : joyalPullbackGapOver sq.toCommSq k i d.i hi d.fac =
      sq.isoPullback.hom ≫ baseChangeMap hm q ≫ extend ≫ reindex ≫ finish ≫
        pullback.fst (pullback.snd p' d.p) d.i := by
    apply pullback.hom_ext
    · simp [extend, reindex, finish, i]
    · simp [extend, reindex, finish]
  refine ⟨sq.toCommSq, X', d.Z, _, inferInstance, p', d.p, k, i, d.i, hi, d.fac,
    hp'.categoricalFibrations_of_arbitrary_base, categoricalFibrations_of_quasicategoryIsofibrations
      d.hp, hk, hiEquiv.categoricalEquivalences, hj, ?_⟩
  rw [hgap]
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  refine categoricalEquivalences.comp_mem _ _
    (extension_baseChange_equivalence hm hp hr hEdges hFib).categoricalEquivalences ?_
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso extend) ?_
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso reindex) ?_
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso finish)
    hLast.categoricalEquivalences

end HigherToposTheory
