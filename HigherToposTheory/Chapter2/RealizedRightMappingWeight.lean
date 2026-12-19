module

public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import HigherToposTheory.Chapter5.CollapsedPrefixCubeQuotient
public import LeanFormalizations.Quasicategories.MixedPathQuotient
import all HigherToposTheory.Chapter1.RealizedBooleanCube

/-!
# The realized coherent Q-weight

For [HTT Remark 2.2.2.6, p. 76](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=94),
coordinate zero is present in every path from the first vertex to the cone tip.
The other vertices give the free Boolean coordinates. The singular adjunction
descends the retained-product map through the shared subdivision quotient.
Conversely, resetting the prefix to zero on a saturated face realizes the
same identifications. The zero coface inserts a free coordinate at one,
whereas each other coface inserts a free coordinate at zero.
-/

public section

open CategoryTheory Limits Opposite PartialOrder SSet Convexity
open LeanFormalizations.Quasicategories
open scoped Simplicial Classical

universe u

namespace HigherToposTheory.RealizedRightMappingWeight
noncomputable section

open MixedPathQuotient (pt tip)

/-- The pinned subdivision quotient modeling the coherent weight. -/
abbrev Q (n : ℕ) := subdivisionCollapseQuotient.{u}.obj ⦋n⦌

private def pack {n : ℕ} (s : Set (ULift.{u} (Fin n))) :
    pt.{u} (0 : Fin (n + 1)) ⟶ tip n where
  I := {k | k = ⟨0⟩ ∨ k = ⟨Fin.last (n + 1)⟩ ∨
    ∃ i : Fin n, k = ⟨i.succ.castSucc⟩ ∧ ULift.up i ∈ s}
  left := Or.inl rfl
  right := Or.inr (Or.inl rfl)
  left_le _ _ := Fin.zero_le _
  le_right _ _ := Fin.le_last _

/-- Adjoin the two fixed endpoints to the free coordinates of each vertex. -/
def extremeCube (n : ℕ) : simplicialCube.{u} n ⟶ (pt (0 : Fin (n + 1)) ⟶[SSet.{u}] tip n) :=
  nerveMap (show Set (ULift.{u} (Fin n)) ⥤ _ from
    { obj := pack
      map := fun h => ⟨⟨⟨by
        rintro k (e | e | ⟨i, e, hi⟩)
        exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr ⟨i, e, h.le hi⟩)]⟩⟩⟩ })

private abbrev expand (n : ℕ) := extremeCube.{u} n ≫ MixedPathQuotient.chain 0

private def free (n : ℕ) : SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ simplicialCube n :=
  nerveMap (Monotone.functor
    (f := fun s : NonemptyFiniteChains (MixedPathQuotient.Index.{u} n) =>
      Set.ofPred (fun i : ULift.{u} (Fin n) => ULift.up i.down.succ ∈ s.finset))
    (fun _ _ h _ hi => (NonemptyFiniteChains.le_iff _ _).mp h hi))

private theorem mem_expand_zero {n d : ℕ} (x : (simplicialCube.{u} n) _⦋d⦌)
    (l : Fin (d + 1)) :
    ULift.up (0 : Fin (n + 1)) ∈ (((expand n).app (op ⦋d⦌) x).obj l).finset := by
  apply (MixedPathQuotient.mem_prefix _ 0).mpr
  exact Or.inl rfl

private theorem mem_expand_succ {n d : ℕ} (x : (simplicialCube.{u} n) _⦋d⦌)
    (l : Fin (d + 1)) (i : Fin n) :
    ULift.up i.succ ∈ (((expand n).app (op ⦋d⦌) x).obj l).finset ↔
      ULift.up i ∈ x.obj l := by
  change ULift.up i.succ ∈ (MixedPathQuotient.pathPrefix (pack (x.obj l))).finset ↔ _
  rw [MixedPathQuotient.mem_prefix]
  simp [pack, Fin.castSucc_ne_last]

private theorem mem_free {n d : ℕ} (x : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌)
    (l : Fin (d + 1)) (i : Fin n) :
    ULift.up i ∈ (((free n).app (op ⦋d⦌) x).obj l) ↔ ULift.up i.succ ∈ (x.obj l).finset :=
  Iff.rfl

/-- The actual quotient map from the Boolean extreme path chart. -/
def cubeToQuotient (n : ℕ) : simplicialCube.{u} n ⟶ Q.{u} n :=
  extremeCube n ≫ MixedPathQuotient.toQuotient 0

private theorem cubeToQuotient_eq (n : ℕ) :
    cubeToQuotient.{u} n = expand n ≫ SubdivisionCollapseQuotient.mk n := by
  exact (Category.assoc _ _ _).symm

private theorem free_cubeToQuotient (n : ℕ) :
    free.{u} n ≫ cubeToQuotient n = SubdivisionCollapseQuotient.mk n := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  change (SubdivisionCollapseQuotient.mk n).app (op d)
      ((expand n).app _ ((free n).app _ x)) = (SubdivisionCollapseQuotient.mk n).app _ x
  obtain ⟨i, hi⟩ := SubdivisionCollapse.exists_refl x
  refine SubdivisionCollapseQuotient.mk_eq_iff.mpr ⟨i, fun l => ⟨?_, (hi l).1, ?_⟩⟩
  · cases i using Fin.cases with
    | zero => exact mem_expand_zero _ _
    | succ j => exact (mem_expand_succ _ _ _).mpr (hi l).1
  · intro j hj
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hj).elim
    | succ j => exact (mem_expand_succ _ _ _).trans (mem_free _ _ _)

/-- In each degree, equality of classes is agreement on a suffix beginning at
a coordinate present throughout both chains, with coordinate zero implicit. -/
theorem cubeToQuotient_app_eq_iff {n d : ℕ} (x y : (simplicialCube.{u} n) _⦋d⦌) :
    (cubeToQuotient n).app (op ⦋d⦌) x = (cubeToQuotient n).app (op ⦋d⦌) y ↔
      x = y ∨ ∃ i : Fin n, (∀ l, ULift.up i ∈ x.obj l) ∧
        ∀ j : Fin n, i ≤ j → ∀ l, ULift.up j ∈ x.obj l ↔ ULift.up j ∈ y.obj l := by
  rw [cubeToQuotient_eq]
  change (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌) ((expand n).app _ x) =
    (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌) ((expand n).app _ y) ↔ _
  rw [SubdivisionCollapseQuotient.mk_eq_iff]
  constructor
  · rintro ⟨i, h⟩
    cases i using Fin.cases with
    | zero =>
      left
      apply nerve.ext_of_isThin
      funext l
      ext ⟨j⟩
      exact (mem_expand_succ x l j).symm.trans
        (((h l).2.2 j.succ (Fin.succ_pos _)).trans (mem_expand_succ y l j))
    | succ i =>
      right
      refine ⟨i, fun l => (mem_expand_succ x l i).mp (h l).1, fun j hj l => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact iff_of_true ((mem_expand_succ x l i).mp (h l).1)
          ((mem_expand_succ y l i).mp (h l).2.1)
      · exact (mem_expand_succ x l j).symm.trans
          (((h l).2.2 j.succ (Fin.succ_lt_succ_iff.mpr hj)).trans (mem_expand_succ y l j))
  · rintro (rfl | ⟨i, hi, h⟩)
    · exact SubdivisionCollapse.exists_refl _
    · refine ⟨i.succ, fun l => ⟨(mem_expand_succ x l i).mpr (hi l),
        (mem_expand_succ y l i).mpr ((h i le_rfl l).mp (hi l)), ?_⟩⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hj).elim
      | succ j =>
        exact (mem_expand_succ x l j).trans
          ((h j (Fin.succ_lt_succ_iff.mp hj).le l).trans (mem_expand_succ y l j).symm)

private theorem cubeToQuotient_surjective (n d : ℕ) :
    Function.Surjective ((cubeToQuotient.{u} n).app (op ⦋d⦌)) := by
  rintro ⟨x⟩
  exact ⟨(free n).app _ x,
    congrArg (fun f : _ ⟶ Q n => f.app (op ⦋d⦌) x) (free_cubeToQuotient n)⟩

private theorem expand_free (n : ℕ) : expand.{u} n ≫ free n = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply nerve.ext_of_isThin
  funext l
  ext ⟨i⟩
  exact (mem_free _ _ _).trans (mem_expand_succ _ _ _)

open scoped unitInterval

private theorem coordinate_eq {n d : ℕ} (x y : (simplicialCube.{u} n) _⦋d⦌)
    (i : Fin n) (h : ∀ l, ULift.up i ∈ x.obj l ↔ ULift.up i ∈ y.obj l)
    (w : StdSimplex ℝ (Fin (d + 1))) :
    RealizedBooleanCube.homeo n (realizationPoint x w) i =
      RealizedBooleanCube.homeo n (realizationPoint y w) i := by
  simp only [RealizedBooleanCube.homeo_apply, realizationPoint_naturality]
  congr 2
  ext l : 1
  simp only [RealizedBooleanCube.projection_apply, h]

private theorem coordinate_one {n d : ℕ} (x : (simplicialCube.{u} n) _⦋d⦌)
    (i : Fin n) (h : ULift.up i ∈ x.obj 0) (w : StdSimplex ℝ (Fin (d + 1))) :
    RealizedBooleanCube.homeo n (realizationPoint x w) i = 1 := by
  have hr : realizationPoint x w ∈ Set.range (toTop.map (simplicialCubeUpperFace i).ι) :=
    ⟨realizationPoint ⟨x, h⟩ w, realizationPoint_naturality _ _ _⟩
  rwa [RealizedBooleanCube.range_upperFace] at hr

private theorem suffix_relation {n d : ℕ} {x y : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌}
    {i : Fin (n + 1)} (h : SubdivisionCollapse i x y) (w : StdSimplex ℝ (Fin (d + 1))) :
    CollapsedPrefixCube.Rel
      (RealizedBooleanCube.homeo n (realizationPoint ((free n).app (op ⦋d⦌) x) w))
      (RealizedBooleanCube.homeo n (realizationPoint ((free n).app (op ⦋d⦌) y) w)) := by
  cases i using Fin.cases with
  | zero =>
    left
    funext j
    apply coordinate_eq
    intro l
    exact (mem_free _ _ _).trans (((h l).2.2 _ (Fin.succ_pos j)).trans (mem_free _ _ _).symm)
  | succ i =>
    refine Or.inr ⟨i, coordinate_one _ i ((mem_free _ _ _).mpr (h 0).1) w, ?_⟩
    intro j hj
    apply coordinate_eq
    intro l
    apply (mem_free _ _ _).trans (Iff.trans ?_ (mem_free _ _ _).symm)
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact iff_of_true (h l).1 (h l).2.1
    · exact (h l).2.2 _ (Fin.succ_lt_succ_iff.mpr hj)

private def cubeChart (n : ℕ) : |simplicialCube.{u} n| ⟶ |(Δ[n] : SSet.{u})| :=
  TopCat.ofHom ⟨fun z => ⦋n⦌.toTopHomeo.symm
    (CollapsedPrefixCube.toSimplex n (RealizedBooleanCube.homeo n z)),
    ⦋n⦌.toTopHomeo.symm.continuous.comp
      ((CollapsedPrefixCube.toSimplex n).continuous.comp (RealizedBooleanCube.homeo n).continuous)⟩

private def singularChart (n : ℕ) : simplicialCube.{u} n ⟶ TopCat.toSSet.obj |(Δ[n] : SSet.{u})| :=
  sSetTopAdj.homEquiv _ _ (cubeChart n)

private theorem singularChart_respects {n d : ℕ} {x y : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌}
    {i : Fin (n + 1)} (h : SubdivisionCollapse i x y) :
    (free n ≫ singularChart n).app (op ⦋d⦌) x =
      (free n ≫ singularChart n).app (op ⦋d⦌) y := by
  apply (|(Δ[n] : SSet.{u})|.toSSetObjEquiv _).injective
  ext w
  change (|(Δ[n] : SSet.{u})|.toSSetObjEquiv _)
    ((singularChart n).app (op ⦋d⦌) ((free n).app _ x)) w =
    (|(Δ[n] : SSet.{u})|.toSSetObjEquiv _)
      ((singularChart n).app (op ⦋d⦌) ((free n).app _ y)) w
  unfold singularChart
  rw [← realizationPoint_homEquiv_apply (cubeChart n),
    ← realizationPoint_homEquiv_apply (cubeChart n)]
  exact congrArg (⦋n⦌.toTopHomeo.symm : _ → |(Δ[n] : SSet.{u})|)
    ((CollapsedPrefixCube.toSimplex_eq_iff _ _).mpr (suffix_relation h w))

private def quotientChart (n : ℕ) : |Q.{u} n| ⟶ |(Δ[n] : SSet.{u})| :=
  (sSetTopAdj.homEquiv _ _).symm
    (SubdivisionCollapseQuotient.desc (free n ≫ singularChart n) (fun _ _ _ _ h =>
      singularChart_respects h))

private theorem quotientChart_comp (n : ℕ) :
    toTop.map (cubeToQuotient.{u} n) ≫ quotientChart n = cubeChart n := by
  let T := |(Δ[n] : SSet.{u})|
  let χ := SubdivisionCollapseQuotient.desc (free n ≫ singularChart n)
    (fun _ _ _ _ h => singularChart_respects h)
  apply (sSetTopAdj.homEquiv _ T).injective
  rw [Adjunction.homEquiv_naturality_left]
  change cubeToQuotient n ≫ (sSetTopAdj.homEquiv (Q n) T) ((sSetTopAdj.homEquiv (Q n) T).symm χ) =
    singularChart n
  calc
    _ = cubeToQuotient n ≫ χ := congrArg _ ((sSetTopAdj.homEquiv (Q n) T).apply_symm_apply χ)
    _ = expand n ≫ (free n ≫ singularChart n) := by
      rw [cubeToQuotient_eq, Category.assoc]
      rfl
    _ = _ := by rw [← Category.assoc, expand_free, Category.id_comp]

private def resetPrefix {n : ℕ} (i : Fin n) : simplicialCube.{u} n ⟶ simplicialCube n :=
  nerveMap (Monotone.functor (f := fun s : Set (ULift.{u} (Fin n)) =>
    {j | i ≤ j.down ∧ j ∈ s}) (fun _ _ h _ hj => ⟨hj.1, h hj.2⟩))

private abbrev upperFace {n : ℕ} (i : Fin n) := simplicialCubeUpperFace.{u} i

private theorem resetPrefix_eq_on_ι {n : ℕ} (i : Fin n) :
    (upperFace.{u} i).ι ≫ resetPrefix i ≫ cubeToQuotient n =
      (upperFace i).ι ≫ cubeToQuotient n := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply (cubeToQuotient_app_eq_iff _ _).mpr
  refine Or.inr ⟨i, fun l => ⟨le_rfl, ?_⟩, fun j hj l => and_iff_right hj⟩
  exact leOfHom (x.val.map (homOfLE (Fin.zero_le l))) x.prop

private theorem resetPrefix_coordinates {n : ℕ} (i j : Fin n) (z : |simplicialCube.{u} n|) :
    RealizedBooleanCube.homeo n (toTop.map (resetPrefix i) z) j =
      if i ≤ j then RealizedBooleanCube.homeo n z j else 0 := by
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
    rw [realizationPoint_naturality]
    exact coordinate_eq _ _ _ (fun _ => and_iff_right h) _
  · rw [ite_eq_right h]
    apply (show toTop.map (resetPrefix i) z ∈ {z | RealizedBooleanCube.homeo n z j = 0} → _
      from id)
    rw [← RealizedBooleanCube.range_lowerFace]
    obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
    let a : (simplicialCubeLowerFace j : SSet.{u}) _⦋d⦌ :=
      ⟨(resetPrefix i).app _ x, fun ht => h ht.1⟩
    refine ⟨realizationPoint a w, ?_⟩
    rw [realizationPoint_naturality, realizationPoint_naturality]
    rfl

private theorem resetPrefix_eq_of_saturated {n : ℕ} (i : Fin n) (z : |simplicialCube.{u} n|)
    (h : RealizedBooleanCube.homeo n z i = 1) :
    toTop.map (cubeToQuotient n) (toTop.map (resetPrefix i) z) =
      toTop.map (cubeToQuotient n) z := by
  have hr : z ∈ Set.range (toTop.map (upperFace i).ι) := by
    rw [RealizedBooleanCube.range_upperFace]
    exact h
  obtain ⟨t, rfl⟩ := hr
  rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, ← toTop.map_comp_apply,
    resetPrefix_eq_on_ι]

/-- The actual realization has exactly the topological saturated suffix fibers. -/
theorem realized_cubeToQuotient_eq_iff {n : ℕ} (x y : |simplicialCube.{u} n|) :
    toTop.map (cubeToQuotient n) x = toTop.map (cubeToQuotient n) y ↔
      CollapsedPrefixCube.Rel (RealizedBooleanCube.homeo n x) (RealizedBooleanCube.homeo n y) := by
  constructor
  · intro h
    apply (CollapsedPrefixCube.toSimplex_eq_iff _ _).mp
    apply (SimplexCategory.toTopHomeo.{u} ⦋n⦌).symm.injective
    change cubeChart n x = cubeChart n y
    rw [← quotientChart_comp]
    exact congrArg (quotientChart n) h
  · rintro (h | ⟨i, hi, hs⟩)
    · exact congrArg _ ((RealizedBooleanCube.homeo n).injective h)
    · have he : toTop.map (resetPrefix i) x = toTop.map (resetPrefix i) y := by
        apply (RealizedBooleanCube.homeo n).injective
        funext j
        rw [resetPrefix_coordinates, resetPrefix_coordinates]
        by_cases hj : i ≤ j
        · rw [ite_eq_left hj, ite_eq_left hj, hs j hj]
        · rw [ite_eq_right hj, ite_eq_right hj]
      have hy : RealizedBooleanCube.homeo n y i = 1 := (hs i le_rfl).symm.trans hi
      rw [← resetPrefix_eq_of_saturated i x hi, ← resetPrefix_eq_of_saturated i y hy, he]

private theorem realized_cubeToQuotient_surjective (n : ℕ) :
    Function.Surjective (toTop.map (cubeToQuotient.{u} n)) := by
  intro z
  obtain ⟨d, q, w, rfl⟩ := exists_realizationPoint z
  obtain ⟨x, rfl⟩ := cubeToQuotient_surjective n d q
  exact ⟨realizationPoint x w, realizationPoint_naturality _ _ _⟩

/-- The usual topology on the actual realized subdivision quotient is the
topology of the standard simplex, in the retained-product coordinates. -/
def quotientHomeo (n : ℕ) : |Q.{u} n| ≃ₜ StdSimplex ℝ (Fin (n + 1)) := by
  let h : |Q.{u} n| → StdSimplex ℝ (Fin (n + 1)) := ⦋n⦌.toTopHomeo ∘ quotientChart n
  have he (x : |simplicialCube.{u} n|) :
      h (toTop.map (cubeToQuotient n) x) = CollapsedPrefixCube.toSimplex n
        (RealizedBooleanCube.homeo n x) := by
    change ⦋n⦌.toTopHomeo ((toTop.map (cubeToQuotient n) ≫ quotientChart n) x) = _
    rw [quotientChart_comp]
    exact ⦋n⦌.toTopHomeo.apply_symm_apply _
  have hs := realized_cubeToQuotient_surjective.{u} n
  have hb : Function.Bijective h := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs y
      rw [he, he] at hxy
      exact (realized_cubeToQuotient_eq_iff _ _).mpr
        ((CollapsedPrefixCube.toSimplex_eq_iff _ _).mp hxy)
    · intro w
      obtain ⟨p, rfl⟩ := CollapsedPrefixCube.toSimplex_surjective n w
      exact ⟨toTop.map (cubeToQuotient n) ((RealizedBooleanCube.homeo n).symm p),
        (he _).trans (congrArg _ ((RealizedBooleanCube.homeo n).apply_symm_apply p))⟩
  letI := compactSpace_realization (simplicialCube.{u} n)
  letI : CompactSpace |Q.{u} n| :=
    isCompact_univ_iff.mp (hs.range_eq ▸ isCompact_range (toTop.map (cubeToQuotient n)).hom.continuous)
  letI : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hb)
    (⦋n⦌.toTopHomeo.continuous.comp (quotientChart n).hom.continuous)

theorem quotientHomeo_cubeToQuotient (n : ℕ) (x : |simplicialCube.{u} n|) :
    quotientHomeo n (toTop.map (cubeToQuotient n) x) =
      CollapsedPrefixCube.toSimplex n (RealizedBooleanCube.homeo n x) := by
  change ⦋n⦌.toTopHomeo ((toTop.map (cubeToQuotient n) ≫ quotientChart n) x) = _
  rw [quotientChart_comp]
  exact ⦋n⦌.toTopHomeo.apply_symm_apply _

/-- The realized cube map is a topological quotient map for the saturated suffix relation. -/
theorem isQuotientMap_realized_cubeToQuotient (n : ℕ) :
    Topology.IsQuotientMap (toTop.map (cubeToQuotient.{u} n)) := by
  let := compactSpace_realization (simplicialCube.{u} n)
  let : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  let := (quotientHomeo.{u} n).symm.t2Space
  exact Topology.IsQuotientMap.of_surjective_continuous
    (realized_cubeToQuotient_surjective n) (toTop.map (cubeToQuotient n)).hom.continuous

/-- The actual Book coherent Q-weight realizes to the ordinary standard simplex. -/
def homeo (n : ℕ) :
    |(rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso).obj ⦋n⦌|
      ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (TopCat.homeoOfIso (toTop.mapIso (coherentRightMappingWeightIso.app ⦋n⦌))).trans (quotientHomeo n)

/-- The extreme cube maps into the actual coherent Hom weight via the Book's
identification with the subdivision quotient. -/
def cubeToCoherentWeight (n : ℕ) : simplicialCube.{u} n ⟶
    (rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso).obj ⦋n⦌ :=
  cubeToQuotient n ≫ coherentRightMappingWeightIso.inv.app ⦋n⦌

theorem homeo_cubeToCoherentWeight (n : ℕ) (z : |simplicialCube.{u} n|) :
    homeo n (toTop.map (cubeToCoherentWeight n) z) =
      CollapsedPrefixCube.toSimplex n (RealizedBooleanCube.homeo n z) := by
  change quotientHomeo n
    (toTop.map (coherentRightMappingWeightIso.hom.app ⦋n⦌)
      (toTop.map (cubeToCoherentWeight n) z)) = _
  rw [← toTop.map_comp_apply, cubeToCoherentWeight, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  exact quotientHomeo_cubeToQuotient n z

private def cubeMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    simplicialCube.{u} n ⟶ simplicialCube m :=
  expand n ≫ SimplexCategory.sd.map f ≫ free m

private theorem cubeMap_quotient {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    cubeMap.{u} f ≫ cubeToQuotient m = cubeToQuotient n ≫ subdivisionCollapseQuotient.map f := by
  calc
    _ = expand n ≫ (SimplexCategory.sd.map f ≫ (free m ≫ cubeToQuotient m)) := by
      simp only [cubeMap, Category.assoc]
    _ = expand n ≫ (SubdivisionCollapseQuotient.mk n ≫ subdivisionCollapseQuotient.map f) := by
      rw [free_cubeToQuotient]
      rfl
    _ = _ := (Category.assoc _ _ _).symm

private theorem mem_cubeMap {n m d : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (x : (simplicialCube.{u} n) _⦋d⦌) (l : Fin (d + 1)) (j : Fin m) :
    ULift.up j ∈ (((cubeMap f).app (op ⦋d⦌) x).obj l) ↔
      f.toOrderHom 0 = j.succ ∨ ∃ k : Fin n, ULift.up k ∈ x.obj l ∧ f.toOrderHom k.succ = j.succ := by
  change ULift.up j ∈ ((free m).app (op ⦋d⦌)
    ((SimplexCategory.sd.map f).app _ ((expand n).app _ x))).obj l ↔ _
  rw [mem_free]
  change ULift.up j.succ ∈ ((((expand n).app (op ⦋d⦌) x).obj l).map
    f.toOrderHom.uliftMap).finset ↔ _
  apply (NonemptyFiniteChains.mem_map_iff _ _ _).trans
  constructor
  · rintro ⟨⟨k⟩, hk, he⟩
    have h := congrArg ULift.down he
    cases k using Fin.cases with
    | zero => exact Or.inl h
    | succ k => exact Or.inr ⟨k, (mem_expand_succ x l k).mp hk, h⟩
  · rintro (h | ⟨k, hk, h⟩)
    · exact ⟨ULift.up (0 : Fin (n + 1)), mem_expand_zero x l, congrArg ULift.up h⟩
    · exact ⟨ULift.up k.succ, (mem_expand_succ x l k).mpr hk, congrArg ULift.up h⟩

private theorem coordinate_zero {n d : ℕ} (x : (simplicialCube.{u} n) _⦋d⦌) (i : Fin n)
    (h : ULift.up i ∉ x.obj (Fin.last d)) (w : StdSimplex ℝ (Fin (d + 1))) :
    RealizedBooleanCube.homeo n (realizationPoint x w) i = 0 := by
  have hr : realizationPoint x w ∈ Set.range (toTop.map (simplicialCubeLowerFace i).ι) :=
    ⟨realizationPoint ⟨x, h⟩ w, realizationPoint_naturality _ _ _⟩
  rwa [RealizedBooleanCube.range_lowerFace] at hr

private theorem coface_free_zero {n : ℕ} (z : |simplicialCube.{u} n|) :
    RealizedBooleanCube.homeo (n + 1)
      (toTop.map (cubeMap (SimplexCategory.δ 0)) z) 0 = 1 := by
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizationPoint_naturality]
  apply coordinate_one
  exact (mem_cubeMap _ _ _ _).mpr (Or.inl rfl)

private theorem coface_free_zero_succ {n : ℕ} (z : |simplicialCube.{u} n|) (j : Fin n) :
    RealizedBooleanCube.homeo (n + 1)
      (toTop.map (cubeMap (SimplexCategory.δ 0)) z) j.succ = RealizedBooleanCube.homeo n z j := by
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizationPoint_naturality, RealizedBooleanCube.homeo_apply, RealizedBooleanCube.homeo_apply,
    realizationPoint_naturality, realizationPoint_naturality]
  congr 2
  ext l : 1
  simp only [RealizedBooleanCube.projection_apply, mem_cubeMap]
  change (if (0 : Fin (n + 2)).succAbove 0 = j.succ.succ ∨
      ∃ k : Fin n, ULift.up k ∈ x.obj l ∧ (0 : Fin (n + 2)).succAbove k.succ = j.succ.succ
    then 1 else 0) = (if ULift.up j ∈ x.obj l then 1 else 0)
  have h : (1 : Fin (n + 2)) ≠ j.succ.succ := by
    change (0 : Fin (n + 1)).succ ≠ j.succ.succ
    exact fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e).symm
  simp [h]

private theorem coface_free_succ {n : ℕ} (z : |simplicialCube.{u} n|) (i : Fin (n + 1)) :
    RealizedBooleanCube.homeo (n + 1)
      (toTop.map (cubeMap (SimplexCategory.δ i.succ)) z) i = 0 := by
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizationPoint_naturality]
  apply coordinate_zero
  rw [mem_cubeMap]
  rintro (h | ⟨k, _, h⟩)
  · exact Fin.succAbove_ne i.succ 0 h
  · exact Fin.succAbove_ne i.succ k.succ h

private theorem coface_free_succAbove {n : ℕ} (z : |simplicialCube.{u} n|)
    (i : Fin (n + 1)) (j : Fin n) :
    RealizedBooleanCube.homeo (n + 1)
      (toTop.map (cubeMap (SimplexCategory.δ i.succ)) z) (i.succAbove j) =
      RealizedBooleanCube.homeo n z j := by
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizationPoint_naturality, RealizedBooleanCube.homeo_apply, RealizedBooleanCube.homeo_apply,
    realizationPoint_naturality, realizationPoint_naturality]
  congr 2
  ext l : 1
  simp only [RealizedBooleanCube.projection_apply, mem_cubeMap]
  change (if i.succ.succAbove 0 = (i.succAbove j).succ ∨
      ∃ k : Fin n, ULift.up k ∈ x.obj l ∧ i.succ.succAbove k.succ = (i.succAbove j).succ
    then 1 else 0) = (if ULift.up j ∈ x.obj l then 1 else 0)
  have h : (0 : Fin (n + 2)) ≠ (i.succAbove j).succ := (Fin.succ_ne_zero _).symm
  simp [h]

open scoped BigOperators

private theorem weight_coface_zero {n : ℕ} {x : Fin n → I} {y : Fin (n + 1) → I}
    (hy₀ : y 0 = 1) (hy : ∀ j, y j.succ = x j) :
    CollapsedPrefixCube.toSimplex (n + 1) y =
      (CollapsedPrefixCube.toSimplex n x).map (Fin.succAbove 0) := by
  apply StdSimplex.ext
  ext k
  cases k using Fin.cases with
  | zero =>
    rw [CollapsedPrefixCube.toSimplex_weights,
      (CollapsedPrefixCube.weight_zero_eq_zero y).mpr ⟨0, hy₀⟩,
      StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne 0 j hj
  | succ k =>
    change _ = ((CollapsedPrefixCube.toSimplex n x).weights.mapDomain (Fin.succAbove 0))
      (Fin.succAbove 0 k)
    rw [Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := 0)),
      CollapsedPrefixCube.toSimplex_weights, CollapsedPrefixCube.toSimplex_weights]
    cases k using Fin.cases with
    | zero =>
      rw [CollapsedPrefixCube.weight_succ, CollapsedPrefixCube.weight_zero, hy₀,
        Finset.prod_filter, Fin.prod_univ_succ]
      simp [hy]
    | succ j =>
      rw [CollapsedPrefixCube.weight_succ, CollapsedPrefixCube.weight_succ, hy,
        Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
      simp [hy]

private theorem weight_coface_succ {n : ℕ} (i : Fin (n + 1)) {x : Fin n → I}
    {y : Fin (n + 1) → I} (hi : y i = 0) (hy : ∀ j, y (i.succAbove j) = x j) :
    CollapsedPrefixCube.toSimplex (n + 1) y =
      (CollapsedPrefixCube.toSimplex n x).map (Fin.succAbove i.succ) := by
  apply StdSimplex.ext
  ext k
  induction k using Fin.succAboveCases i.succ with
  | x =>
    rw [CollapsedPrefixCube.toSimplex_weights,
      (CollapsedPrefixCube.weight_succ_eq_zero y i).mpr (Or.inl hi),
      StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne _ _ hj
  | p k =>
    rw [StdSimplex.weights_map,
      Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
      CollapsedPrefixCube.toSimplex_weights, CollapsedPrefixCube.toSimplex_weights]
    cases k using Fin.cases with
    | zero =>
      rw [Fin.succ_succAbove_zero, CollapsedPrefixCube.weight_zero,
        CollapsedPrefixCube.weight_zero, Fin.prod_univ_succAbove _ i]
      simp [hi, hy]
    | succ j =>
      rw [Fin.succ_succAbove_succ, CollapsedPrefixCube.weight_succ,
        CollapsedPrefixCube.weight_succ, hy, Finset.prod_filter, Finset.prod_filter,
        Fin.prod_univ_succAbove _ i]
      simp [hi, hy, Fin.succAbove_lt_succAbove_iff]

private theorem quotientHomeo_coface {n : ℕ} (i : Fin (n + 2)) (z : |Q.{u} n|) :
    quotientHomeo (n + 1) (toTop.map (subdivisionCollapseQuotient.map (SimplexCategory.δ i)) z) =
      (quotientHomeo n z).map (Fin.succAbove i) := by
  obtain ⟨t, rfl⟩ := realized_cubeToQuotient_surjective n z
  rw [← toTop.map_comp_apply, ← cubeMap_quotient, toTop.map_comp_apply,
    quotientHomeo_cubeToQuotient, quotientHomeo_cubeToQuotient]
  cases i using Fin.cases with
  | zero => exact weight_coface_zero (coface_free_zero t) (coface_free_zero_succ t)
  | succ i => exact weight_coface_succ i (coface_free_succ t i) (coface_free_succAbove t i)

/-- The homeomorphisms intertwine every actual Book coface with the corresponding
standard simplex coface, including the face opposite vertex zero. -/
theorem homeo_coface {n : ℕ} (i : Fin (n + 2))
    (z : |(rightMappingCoherentWeight coherentRealization.{u} coherentRealizationObjectsIso).obj ⦋n⦌|) :
    homeo (n + 1)
      (toTop.map ((rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso).map
        (SimplexCategory.δ i)) z) =
      (homeo n z).map (Fin.succAbove i) := by
  change quotientHomeo (n + 1)
    (toTop.map (coherentRightMappingWeightIso.hom.app ⦋n + 1⦌)
      (toTop.map ((rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso).map
        (SimplexCategory.δ i)) z)) = _
  rw [← toTop.map_comp_apply, coherentRightMappingWeightIso.hom.naturality, toTop.map_comp_apply]
  exact quotientHomeo_coface i _

private theorem coordinate_weight {n d : ℕ} (x : (simplicialCube.{u} n) _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) (i : Fin n) :
    (RealizedBooleanCube.homeo n (realizationPoint x w) i : ℝ) =
      ∑ l : Fin (d + 1), if ULift.up i ∈ x.obj l then w.weights l else 0 := by
  rw [RealizedBooleanCube.homeo_apply, realizationPoint_naturality]
  rw [RealizedBooleanCube.interval, stdSimplex.toTopObjIsoI, TopCat.of_isoOfHomeo]
  simp only [Homeomorph.trans_apply, TopCat.stdSimplexHomeomorphI]
  change (StdSimplex.homeomorphI
    (⦋1⦌.toTopHomeo (realizationPoint ((RealizedBooleanCube.projection i).app _ x) w))).val = _
  rw [StdSimplex.homeomorphI_apply_coe]
  rw [realizationPoint_stdSimplex, StdSimplex.weights_map, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype _ _ (by intro; simp)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finsupp.single_apply]
  change (if _ then w.weights l else 0) = _
  by_cases h : ULift.up i ∈ x.obj l <;> simp [RealizedBooleanCube.projection_apply, h]

private def witnessChain (n : ℕ) : (simplicialCube.{u} (n + 2)) _⦋2⦌ :=
  (show Fin 3 →o Set (ULift.{u} (Fin (n + 2))) from
    ⟨fun l => {j | (j.down = 0 ∧ l = 2) ∨ (j.down = Fin.last (n + 1) ∧ l ≠ 0)},
      by
        intro l m h j hj
        rcases hj with ⟨e, hl⟩ | ⟨e, hl⟩
        · exact Or.inl ⟨e, by omega⟩
        · exact Or.inr ⟨e, by omega⟩⟩).toFunctor

private def witnessWeights (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2) :
    StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2 - a, a]
  nonneg := by
    intro i
    fin_cases i <;> simp <;> linarith
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp
    ring

private def witness (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2) :
    |simplicialCube.{u} (n + 2)| :=
  realizationPoint (witnessChain n) (witnessWeights a ha hb)

private theorem witness_coordinates (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2)
    (i : Fin (n + 2)) :
    (RealizedBooleanCube.homeo (n + 2) (witness.{u} n a ha hb) i : ℝ) =
      if i = 0 then a else if i = Fin.last (n + 1) then 1 / 2 else 0 := by
  rw [witness, coordinate_weight]
  have hm (l : Fin 3) : ULift.up i ∈ (witnessChain.{u} n).obj l ↔
      (i = 0 ∧ l = 2) ∨ (i = Fin.last (n + 1) ∧ l ≠ 0) := Iff.rfl
  change (∑ l : Fin 3, if ULift.up i ∈ (witnessChain.{u} n).obj l
    then (witnessWeights a ha hb).weights l else 0) = _
  calc
    _ = ∑ l : Fin 3, if (i = 0 ∧ l = 2) ∨ (i = Fin.last (n + 1) ∧ l ≠ 0)
        then (witnessWeights a ha hb).weights l else 0 := by
      exact Finset.sum_congr rfl (fun l _ => if_congr (hm l) rfl rfl)
    _ = _ := ?_
  rw [Fin.sum_univ_three]
  by_cases h₀ : i = 0
  · subst i
    have hl : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := ne_of_lt Fin.last_pos'
    simp [witnessWeights, hl]
  · by_cases h₁ : i = Fin.last (n + 1)
    · simp [witnessWeights, h₁]
    · simp [h₀, h₁]

private theorem witness_image_coordinate (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2)
    (f : ⦋n + 2⦌ ⟶ ⦋1⦌) :
    (RealizedBooleanCube.homeo 1 (toTop.map (cubeMap f) (witness.{u} n a ha hb)) 0 : ℝ) =
      if f.toOrderHom 0 = 1 then 1 else if f.toOrderHom (Fin.last (n + 2)) = 1 then 1 / 2 else 0 := by
  rw [witness, realizationPoint_naturality, coordinate_weight]
  have hm (l : Fin 3) : ULift.up (0 : Fin 1) ∈ ((cubeMap f).app (op ⦋2⦌) (witnessChain n)).obj l ↔
      f.toOrderHom 0 = 1 ∨ f.toOrderHom (Fin.last (n + 2)) = 1 ∧ l ≠ 0 := by
    rw [mem_cubeMap]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨k, hk, hf⟩
      change (k = 0 ∧ l = 2) ∨ (k = Fin.last (n + 1) ∧ l ≠ 0) at hk
      have hle := f.toOrderHom.monotone (Fin.le_last k.succ)
      rw [hf] at hle
      refine ⟨le_antisymm (Fin.le_last _) hle, ?_⟩
      rcases hk with ⟨_, rfl⟩ | ⟨_, hl⟩
      · decide
      · exact hl
    · rintro ⟨hf, hl⟩
      refine ⟨Fin.last (n + 1), Or.inr ⟨rfl, hl⟩, ?_⟩
      exact hf
  change (∑ l : Fin 3, if ULift.up (0 : Fin 1) ∈
    ((cubeMap f).app (op ⦋2⦌) (witnessChain n)).obj l
    then (witnessWeights a ha hb).weights l else 0) = _
  calc
    _ = ∑ l : Fin 3, if f.toOrderHom 0 = 1 ∨ f.toOrderHom (Fin.last (n + 2)) = 1 ∧ l ≠ 0
        then (witnessWeights a ha hb).weights l else 0 := by
      exact Finset.sum_congr rfl (fun l _ => if_congr (hm l) rfl rfl)
    _ = _ := ?_
  rw [Fin.sum_univ_three]
  by_cases h₀ : f.toOrderHom 0 = 1
  · simp [h₀, witnessWeights]
    ring
  · by_cases h₁ : f.toOrderHom (Fin.last (n + 2)) = 1
    · simp [h₀, h₁, witnessWeights]
    · simp [h₀, h₁]

private theorem witness_ne (n : ℕ) :
    toTop.map (cubeToQuotient.{u} (n + 2)) (witness n (1 / 4) (by norm_num) (by norm_num)) ≠
      toTop.map (cubeToQuotient (n + 2)) (witness n (1 / 8) (by norm_num) (by norm_num)) := by
  intro h
  rcases (realized_cubeToQuotient_eq_iff _ _).mp h with h | ⟨i, hi, _⟩
  · have h₀ := congrArg (fun x : Fin (n + 2) → I => (x 0 : ℝ)) h
    rw [witness_coordinates, witness_coordinates] at h₀
    norm_num at h₀
  · have hi' := congrArg Subtype.val hi
    rw [witness_coordinates] at hi'
    by_cases h₀ : i = 0
    · norm_num [h₀] at hi'
    · by_cases h₁ : i = Fin.last (n + 1)
      · norm_num [h₁] at hi'
      · simp [h₀, h₁] at hi'

/-- In every dimension at least two, two different points in the actual realized
coherent weight have the same image under every simplex operator to dimension one.
In particular the two codegeneracies from dimension two are jointly noninjective. -/
theorem exists_ne_same_images_to_one (n : ℕ) :
    ∃ x y : |(rightMappingCoherentWeight coherentRealization.{u}
      coherentRealizationObjectsIso).obj ⦋n + 2⦌|, x ≠ y ∧
      ∀ f : ⦋n + 2⦌ ⟶ ⦋1⦌,
        toTop.map ((rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso).map f) x =
          toTop.map ((rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso).map f) y := by
  let lift := toTop.map (coherentRightMappingWeightIso.inv.app ⦋n + 2⦌)
  let p := witness.{u} n (1 / 4) (by norm_num) (by norm_num)
  let q := witness.{u} n (1 / 8) (by norm_num) (by norm_num)
  refine ⟨lift (toTop.map (cubeToQuotient _) p), lift (toTop.map (cubeToQuotient _) q), ?_, ?_⟩
  · exact fun h => witness_ne n
      ((TopCat.homeoOfIso (toTop.mapIso (coherentRightMappingWeightIso.symm.app ⦋n + 2⦌))).injective h)
  · intro f
    have he : toTop.map (cubeMap f) p = toTop.map (cubeMap f) q := by
      apply (RealizedBooleanCube.homeo 1).injective
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply Subtype.ext
      exact (witness_image_coordinate n _ _ _ f).trans (witness_image_coordinate n _ _ _ f).symm
    have hnat (z : |Q.{u} (n + 2)|) :
        toTop.map ((rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso).map f) (lift z) =
          toTop.map (coherentRightMappingWeightIso.inv.app ⦋1⦌)
            (toTop.map (subdivisionCollapseQuotient.map f) z) := by
      dsimp only [lift]
      rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, coherentRightMappingWeightIso.inv.naturality]
    have hq (z : |simplicialCube.{u} (n + 2)|) :
        toTop.map (subdivisionCollapseQuotient.map f) (toTop.map (cubeToQuotient _) z) =
          toTop.map (cubeToQuotient 1) (toTop.map (cubeMap f) z) := by
      rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, cubeMap_quotient]
    rw [hnat, hnat, hq, hq, he]

private theorem standard_pair_injective (x y : StdSimplex ℝ (Fin 3))
    (h : ∀ i : Fin 2, x.map i.predAbove = y.map i.predAbove) : x = y := by
  have w (s : StdSimplex ℝ (Fin 3)) (i : Fin 2) :
      (s.map i.predAbove).weights 1 = ∑ j : Fin 3, if i.predAbove j = 1 then s.weights j else 0 := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply,
      Finsupp.sum_fintype _ _ (by intro; simp)]
    exact Finset.sum_congr rfl (fun j _ => Finsupp.single_apply)
  have h₀ := congrArg (fun z : StdSimplex ℝ (Fin 2) => z.weights 1) (h 0)
  have h₁ := congrArg (fun z : StdSimplex ℝ (Fin 2) => z.weights 1) (h 1)
  rw [w, w, Fin.sum_univ_three, Fin.sum_univ_three] at h₀ h₁
  have v₀ : x.weights 2 = y.weights 2 := by simpa using h₀
  have v₁ : x.weights 1 = y.weights 1 := by
    have ha : (1 : Fin 2).predAbove (0 : Fin 3) = 0 := by decide
    have hb : (1 : Fin 2).predAbove (1 : Fin 3) = 1 := by decide
    have hc : (1 : Fin 2).predAbove (2 : Fin 3) = 1 := by decide
    have he : x.weights 1 + x.weights 2 = y.weights 1 + y.weights 2 := by
      simpa only [ha, hb, hc, Fin.zero_ne_one, ite_false, ite_true, zero_add] using h₁
    linarith
  have sx := x.total_of_fintype
  have sy := y.total_of_fintype
  rw [Fin.sum_univ_three] at sx sy
  apply StdSimplex.ext
  ext i
  fin_cases i
  · change x.weights 0 = y.weights 0
    linarith
  · exact v₁
  · exact v₀

/-- The realized coherent Q-weight and the realized standard simplex are
not isomorphic as cosimplicial spaces. -/
theorem not_nonempty_cosimplicialIso :
    ¬ Nonempty ((rightMappingCoherentWeight coherentRealization.{u}
      coherentRealizationObjectsIso ⋙ toTop) ≅ (SSet.stdSimplex.{u} ⋙ toTop)) := by
  rintro ⟨e⟩
  obtain ⟨x, y, hxy, h⟩ := exists_ne_same_images_to_one.{u} 0
  apply hxy
  apply (TopCat.homeoOfIso (e.app ⦋2⦌)).injective
  apply (SimplexCategory.toTopHomeo.{u} ⦋2⦌).injective
  apply standard_pair_injective
  intro i
  let f := SimplexCategory.σ i
  have hx := SimplexCategory.toTopHomeo_naturality_apply.{u} f (e.hom.app ⦋2⦌ x)
  have hy := SimplexCategory.toTopHomeo_naturality_apply.{u} f (e.hom.app ⦋2⦌ y)
  change _ = (⦋2⦌.toTopHomeo (e.hom.app ⦋2⦌ x)).map i.predAbove at hx
  change _ = (⦋2⦌.toTopHomeo (e.hom.app ⦋2⦌ y)).map i.predAbove at hy
  refine hx.symm.trans (Eq.trans ?_ hy)
  have he := e.hom.naturality f
  change toTop.map ((rightMappingCoherentWeight coherentRealization coherentRealizationObjectsIso).map f) ≫
    e.hom.app ⦋1⦌ = e.hom.app ⦋2⦌ ≫ toTop.map (SSet.stdSimplex.map f) at he
  have h' : ((e.hom.app ⦋2⦌) ≫ toTop.map (SSet.stdSimplex.map f)) x =
      ((e.hom.app ⦋2⦌) ≫ toTop.map (SSet.stdSimplex.map f)) y := by
    rw [← he]
    exact congrArg (e.hom.app ⦋1⦌) (h f)
  exact congrArg (SimplexCategory.toTopHomeo.{u} ⦋1⦌) h'

end
end HigherToposTheory.RealizedRightMappingWeight
