module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange

import LeanFormalizations.Quasicategories.CategoricalAnodyneSequential
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CovariantMappingSimplexInnerHorn
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting

/-!
# Inner-anodyne base change of Cartesian fibrations

In the inner-anodyne case of [HTT Proposition 3.3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=223),
a Cartesian mapping-simplex comparison gives a categorical equivalence on the
pullback along a middle horn. The covariant calculation on the reversed
mapping simplex supplies the horn test. The slice lifting criterion for
pullback then extends the test to every inner-anodyne map over the base.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem categoricalEquivalences_cartesianMappingSimplex_horn {n : ℕ}
    (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 2)) (hi : 0 < i)
    (hiLast : i < Fin.last (n + 1)) :
    categoricalEquivalences (pullback.fst (cartesianMappingSimplexProjection D)
      (horn (n + 1) i).ι) := by
  let A := cartesianMappingSimplexCovariantDiagram D
  let p := covariantMappingSimplexProjection A
  let h := (horn.{u} (n + 1) i.rev).ι
  let j := (horn.{u} (n + 1) i.rev.rev).ι
  let test (k : Fin (n + 2)) : Prop :=
    categoricalEquivalences (pullback.fst (cartesianMappingSimplexProjection D) (horn (n + 1) k).ι)
  suffices hc : test i.rev.rev by
    exact (congrArg test (Fin.rev_rev i)).mp hc
  change categoricalEquivalences (pullback.fst (cartesianMappingSimplexProjection D) j)
  let e := cartesianMappingSimplexOppositeIso D
  let a := opHornIso.{u} (n + 1) i.rev
  let eHorn := asIso a.hom.left
  let eBase := stdSimplex.opIso.{u} ⦋n + 1⦌
  have hh : (opFunctor.map h) ≫ eBase.hom = eHorn.hom ≫ j := a.hom.w.symm
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let s₀ := (IsPullback.of_hasPullback p h).map opFunctor
  have s : IsPullback (opFunctor.map (pullback.fst p h) ≫ e.inv)
      (opFunctor.map (pullback.snd p h) ≫ eHorn.hom)
      (cartesianMappingSimplexProjection D) j := by
    apply s₀.of_iso (Iso.refl _) e.symm eHorn eBase
    · simp
    · simp
    · change opFunctor.map p ≫ eBase.hom = e.inv ≫ cartesianMappingSimplexProjection D
      rw [← cartesianMappingSimplexOppositeIso_projection D, Iso.inv_hom_id_assoc]
    · exact hh
  have hiRev : 0 < i.rev := by
    rw [← Fin.rev_last, Fin.rev_lt_rev]
    exact hiLast
  have hiRevLast : i.rev < Fin.last (n + 1) := by
    rw [← Fin.rev_zero, Fin.rev_lt_rev]
    exact hi
  have hc : categoricalEquivalences (opFunctor.map (pullback.fst p h)) :=
    (categoricalEquivalences_op_iff _).2
      (innerAnodyneExtensions_covariantMappingSimplex_horn A i.rev hiRev hiRevLast).categoricalEquivalence
  apply categoricalEquivalences.of_precomp s.isoPullback.hom _
    (categoricalEquivalences.of_isIso _)
  rw [s.isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ hc (categoricalEquivalences.of_isIso _)

private theorem categoricalEquivalences_pullback_innerHorn_of_isCartesianFibration {n : ℕ}
    {X : SSet.{u}} {p : X ⟶ Δ[n + 1]} (hp : IsCartesianFibration p)
    (i : Fin (n + 2)) (hi : 0 < i) (hiLast : i < Fin.last (n + 1)) :
    categoricalEquivalences (pullback.fst p (horn (n + 1) i).ι) := by
  obtain ⟨D, q, hq⟩ := exists_cartesianMappingSimplexQuasiEquivalence hp
  let j := (horn.{u} (n + 1) i).ι
  apply categoricalEquivalences.of_precomp (baseChangeMap hq.overBase j) _
    (hq.categoricalEquivalences_baseChangeMap j)
  rw [baseChangeMap_fst]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_cartesianMappingSimplex_horn D i hi hiLast)
    (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence hq)

private theorem categoricalEquivalences_of_categoricalFibrations_llp {A B : SSet.{u}}
    (i : A ⟶ B) (hi : categoricalFibrations.llp i) : categoricalEquivalences i := by
  intro Q hQ
  apply bijective_hoIsoClasses_of_rlp_monomorphisms
  intro K L k hk
  let : Mono k := hk
  exact hasLiftingProperty_pre_swap k i
    (hi _ (categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_pre_of_mono k Q)))

/-- Pullback along a Cartesian fibration carries any inner-anodyne map in the
slice to a categorical equivalence of the underlying simplicial sets. -/
theorem categoricalEquivalences_cartesianSlicePullback_of_innerAnodyne {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) {A B : Over S}
    (i : A ⟶ B) (hi : innerAnodyneExtensions i.left) :
    categoricalEquivalences ((Over.pullback p).map i).left := by
  apply categoricalEquivalences_of_categoricalFibrations_llp
  refine (slicePullback_llp_iff_generators p innerHornInclusions categoricalFibrations).2 ?_ i hi
  intro U V j hj b
  obtain @⟨n, k, hk, hn⟩ := hj
  let j := (horn.{u} (n + 2) k).ι
  let i := (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)
  let q := pullback.fst b p
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback b p).flip hp
  let e := pullbackRightPullbackFstIso b p j
  let s := pullbackSymmetry j q
  have hm : e.inv ≫ s.hom ≫ pullback.fst q j = ((Over.pullback p).map i).left := by
    apply pullback.hom_ext <;> simp [e, s, i, q, Over.pullback_map_left]
  have hc : categoricalEquivalences ((Over.pullback p).map i).left := by
    rw [← hm]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_pullback_innerHorn_of_isCartesianFibration hq k hk hn))
  let : Mono j := inferInstance
  let : Mono i := Over.mono_of_mono_left i
  have hmono : Mono ((Over.pullback p).map i).left := Over.mono_left_of_mono _
  exact le_llp_rlp categoricalAnodyneExtensions _ ⟨hmono, hc⟩

/-- Inner-anodyne case of HTT Proposition 3.3.1.3. The comparison is the
projection from the original simplicial pullback. -/
theorem isCategoricalEquivalence_pullback_fst_of_isCartesianFibration_of_innerAnodyne
    {X T S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    {j : T ⟶ S} (hj : innerAnodyneExtensions j) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p j) := by
  let i : Over.mk j ⟶ Over.mk (𝟙 S) := Over.homMk j (by simp)
  have hi : categoricalEquivalences ((Over.pullback p).map i).left :=
    categoricalEquivalences_cartesianSlicePullback_of_innerAnodyne hp i hj
  have he : ((Over.pullback p).map i).left ≫ pullback.snd (𝟙 S) p = pullback.snd j p := by
    simp [i, Over.pullback_map_left]
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  rw [← pullbackSymmetry_hom_comp_snd (f := p) (g := j), ← he]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hi (categoricalEquivalences.of_isIso _))

end

end HigherToposTheory
