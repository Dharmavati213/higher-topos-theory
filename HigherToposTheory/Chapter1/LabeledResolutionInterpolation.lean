/-
Copyright (c) 2026 Joël Riou. All rights reserved.
The finite-simplex continuity argument follows the Apache-2.0 proof of
`Convexity.StdSimplex.continuous_convexCombPair` in pinned Mathlib:
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/PathConnectedSpaceStdSimplex.lean#L21-L42
The bundled Apache-2.0 text in LICENSES/TauCeti-Apache-2.0.txt is identical
to the Mathlib license at that revision. Both barycentric vectors vary here
as well as the interval coordinate.
-/
module

public import HigherToposTheory.Chapter1.LabeledResolutionPositiveFaces
import all HigherToposTheory.Chapter1.LabeledResolutionPositiveFaces
import all HigherToposTheory.Chapter1.LabeledResolutionPositiveSupport

/-!
# Interpolation to an actual labeled simplex face

The positive labels of a realized point allow interpolation to the actual
recorded face at any barycentric weights. The interpolation is compatible
with the inclusions of smaller label sets. This supplies the geometric
interpolation used in the relative approximation behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

private def labelingOn (S : Finset ℕ) (hS : S.Nonempty) : Labeling (labelOrdinal S) :=
  ⟨fun i => (orderedLabels S hS i).val, fun _ _ h => (orderedLabels S hS).monotone h⟩

private theorem labelingOn_shape {S : Finset ℕ} (hS : S.Nonempty) :
    (labelingOn S hS).shape = labelOrdinal S :=
  Labeling.shape_of_injective fun _ _ h => (orderedLabels S hS).injective (Subtype.ext h)

private theorem labelingOn_projection {S : Finset ℕ} (hS : S.Nonempty) :
    (labelingOn S hS).projection ≫ eqToHom (labelingOn_shape hS) = 𝟙 (labelOrdinal S) := by
  let : IsIso (eqToHom (labelingOn_shape hS)) := by infer_instance
  exact SimplexCategory.eq_id_of_epi _

private theorem labelingOn_restrict_subsetMap {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T) :
    (labelingOn T (hS.mono hST)).restrict (labelSubsetMap hS hST) = labelingOn S hS := by
  apply OrderHom.ext
  funext i
  exact orderedLabels_subsetMap hS hST i

private theorem labelingOn_restrict_projection {n : SimplexCategory} (l : Labeling n)
    (hl : l.labels.Nonempty) : (labelingOn l.labels hl).restrict l.projection = l := by
  apply OrderHom.ext
  funext i
  exact l.ordered_projection i

/-- Place an actual simplex on the strictly increasing labels of a finite nonempty set. -/
def simplexOnLabels {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty) (x : K.obj (op (labelOrdinal S))) :
    (functor.obj K).obj (op (labelOrdinal S)) :=
  ⟨labelingOn S hS, K.map (eqToHom (labelingOn_shape hS)).op x⟩

private theorem projection_restrict_labelingOn {m : SimplexCategory} {S : Finset ℕ} (hS : S.Nonempty)
    (f : m ⟶ labelOrdinal S) {l : Labeling m} (h : (labelingOn S hS).restrict f = l) :
    l.projection ≫ (eqToHom (congrArg Labeling.shape h.symm) ≫
      (labelingOn S hS).imageFace f ≫ eqToHom (labelingOn_shape hS)) = f := by
  subst l
  change ((labelingOn S hS).restrict f).projection ≫ 𝟙 _ ≫
    (labelingOn S hS).imageFace f ≫ eqToHom (labelingOn_shape hS) = f
  rw [Category.id_comp, ← Category.assoc, ← Labeling.projection_naturality,
    Category.assoc, labelingOn_projection, Category.comp_id]

private theorem map_simplexOnLabels {K : SSet.{u}} {m : SimplexCategory} {S : Finset ℕ}
    (hS : S.Nonempty) (x : K.obj (op (labelOrdinal S))) (f : m ⟶ labelOrdinal S)
    {l : Labeling m} (h : (labelingOn S hS).restrict f = l) (y : K.obj (op l.shape))
    (hy : K.map (eqToHom (congrArg Labeling.shape h.symm) ≫
      (labelingOn S hS).imageFace f ≫ eqToHom (labelingOn_shape hS)).op x = y) :
    (functor.obj K).map f.op (simplexOnLabels hS x) = ⟨l, y⟩ := by
  subst l
  change K.map (𝟙 _ ≫ (labelingOn S hS).imageFace f ≫ eqToHom (labelingOn_shape hS)).op x = y at hy
  rw [Category.id_comp, op_comp, CategoryTheory.Functor.map_comp_apply] at hy
  exact congrArg (Sigma.mk ((labelingOn S hS).restrict f)) hy

private theorem labelSet_nonempty {n : SimplexCategory} (l : Labeling n) : l.labels.Nonempty :=
  ⟨l 0, (l.mem_labels _).mpr ⟨0, rfl⟩⟩

/-- Pulling a labeled simplex back from its distinct labels recovers the actual simplex. -/
theorem simplexOnLabels_projection {K : SSet.{u}} {n : SimplexCategory}
    (x : (functor.obj K).obj (op n)) (hx : x.1.labels.Nonempty) :
    (functor.obj K).map x.1.projection.op (simplexOnLabels hx x.2) = x := by
  rcases x with ⟨l, x⟩
  have h := labelingOn_restrict_projection l hx
  apply map_simplexOnLabels hx x l.projection h x
  have he := (cancel_epi l.projection).mp ((projection_restrict_labelingOn hx l.projection h).trans
    (Category.comp_id l.projection).symm)
  exact (congrArg (fun g : l.shape ⟶ l.shape => K.map g.op x) he).trans
    (ConcreteCategory.congr_hom (K.map_id (op l.shape)) x)

/-- Restricting the strictly labeled simplex along an ordered inclusion gives
its actual selected face with the smaller set of labels. -/
theorem simplexOnLabels_subsetMap {K : SSet.{u}} {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T)
    (x : K.obj (op (labelOrdinal T))) :
    (functor.obj K).map (labelSubsetMap hS hST).op (simplexOnLabels (hS.mono hST) x) =
      simplexOnLabels hS (K.map (labelSubsetMap hS hST).op x) := by
  have h := labelingOn_restrict_subsetMap hS hST
  apply map_simplexOnLabels (hS.mono hST) x (labelSubsetMap hS hST) h
  have he := (cancel_epi (labelingOn S hS).projection).mp
    ((projection_restrict_labelingOn (hS.mono hST) (labelSubsetMap hS hST) h).trans
      (show (labelSubsetMap hS hST) = (labelingOn S hS).projection ≫
          eqToHom (labelingOn_shape hS) ≫ labelSubsetMap hS hST by
        rw [← Category.assoc, labelingOn_projection, Category.id_comp]))
  exact (congrArg (fun g : (labelingOn S hS).shape ⟶ labelOrdinal T => K.map g.op x) he).trans
    (K.map_comp_apply _ _ _)

private def mixWeights {ι : Type*} (x y : StdSimplex ℝ ι) (t : I) : StdSimplex ℝ ι :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _)
    (by simp) x y

private theorem mixWeights_zero {ι : Type*} (x y : StdSimplex ℝ ι) : mixWeights x y 0 = x := by
  simp [mixWeights]

private theorem mixWeights_one {ι : Type*} (x y : StdSimplex ℝ ι) : mixWeights x y 1 = y := by
  simp [mixWeights]

private theorem mixWeights_self {ι : Type*} (x : StdSimplex ℝ ι) (t : I) : mixWeights x x t = x := by
  ext i
  simp only [mixWeights, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
  ring

private theorem mixWeights_map {ι κ : Type*} (f : ι → κ) (x y : StdSimplex ℝ ι) (t : I) :
    (mixWeights x y t).map f = mixWeights (x.map f) (y.map f) t :=
  (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair _ _ _ _ _

private theorem continuous_mixWeights {ι : Type*} [Finite ι] :
    Continuous (fun p : StdSimplex ℝ ι × StdSimplex ℝ ι × I => mixWeights p.1 p.2.1 p.2.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply, mixWeights, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ht : Continuous (fun p : StdSimplex ℝ ι × StdSimplex ℝ ι × I => (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact ((continuous_const.sub ht).mul
    ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst)).add
      (ht.mul ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_fst.comp continuous_snd)))

private theorem imageFace_eq_labelSubsetMap {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) :
    l.imageFace f = labelSubsetMap (labelSet_nonempty (l.restrict f)) (l.labels_restrict_subset f) := by
  let hS := labelSet_nonempty (l.restrict f)
  have hm : Mono (labelSubsetMap hS (show (l.restrict f).labels ⊆ (l.restrict f).labels from fun _ h => h)) :=
    mono_labelSubsetMap hS _
  have he := @SimplexCategory.eq_id_of_mono _ _ hm
  have h := labelSubsetMap_imageFace hS l f (show (l.restrict f).labels ⊆ (l.restrict f).labels from fun _ h => h)
  exact (Category.id_comp (l.imageFace f)).symm.trans
    ((congrArg (fun a : (l.restrict f).shape ⟶ (l.restrict f).shape => a ≫ l.imageFace f) he).symm.trans h)

/-- Barycentric vectors on the ordinal of the selected labels. -/
abbrev LabelWeightsOn (S : Finset ℕ) := StdSimplex ℝ (Fin ((labelOrdinal S).len + 1))

private def chartInterpolation {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : SimplexCategory} (x : (functor.obj K).obj (op n)) (hx : S ⊆ x.1.labels)
    (w : StdSimplex ℝ (Fin (n.len + 1))) (a : LabelWeightsOn S) (t : I) : |functor.obj K| :=
  realizationPoint (simplexOnLabels (labelSet_nonempty x.1) x.2)
    (mixWeights (w.map x.1.projection.toOrderHom) (a.map (labelSubsetMap hS hx).toOrderHom) t)

private theorem continuous_chartInterpolation {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : SimplexCategory} (x : (functor.obj K).obj (op n)) (hx : S ⊆ x.1.labels) :
    Continuous (fun p : StdSimplex ℝ (Fin (n.len + 1)) × LabelWeightsOn S × I =>
      chartInterpolation hS x hx p.1 p.2.1 p.2.2) := by
  let wProj : C(StdSimplex ℝ (Fin (n.len + 1)), LabelWeightsOn x.1.labels) :=
    ⟨StdSimplex.map x.1.projection.toOrderHom, StdSimplex.continuous_map ℝ _⟩
  let aProj : C(LabelWeightsOn S, LabelWeightsOn x.1.labels) :=
    ⟨StdSimplex.map (labelSubsetMap hS hx).toOrderHom, StdSimplex.continuous_map ℝ _⟩
  let p : C(StdSimplex ℝ (Fin (n.len + 1)) × LabelWeightsOn S × I,
      LabelWeightsOn x.1.labels × LabelWeightsOn x.1.labels × I) :=
    (wProj.comp ContinuousMap.fst).prodMk ((aProj.comp
      (ContinuousMap.fst.comp ContinuousMap.snd)).prodMk (ContinuousMap.snd.comp ContinuousMap.snd))
  have hm := (@continuous_mixWeights (Fin ((labelOrdinal x.1.labels).len + 1)) inferInstance).comp p.continuous
  exact (continuous_realizationPoint (X := functor.obj K) (d := (labelOrdinal x.1.labels).len)
    (simplexOnLabels (labelSet_nonempty x.1) x.2)).comp hm

private theorem chartInterpolation_zero {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : SimplexCategory} (x : (functor.obj K).obj (op n)) (hx : S ⊆ x.1.labels)
    (w : StdSimplex ℝ (Fin (n.len + 1))) (a : LabelWeightsOn S) :
    chartInterpolation hS x hx w a 0 = realizationPoint x w := by
  rw [chartInterpolation, mixWeights_zero]
  exact (realizationPoint_map x.1.projection (simplexOnLabels (labelSet_nonempty x.1) x.2) w).symm.trans
    (congrArg (fun y => realizationPoint y w) (simplexOnLabels_projection x (labelSet_nonempty x.1)))

private theorem chartInterpolation_one {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : SimplexCategory} (x : (functor.obj K).obj (op n)) (hx : S ⊆ x.1.labels)
    (w : StdSimplex ℝ (Fin (n.len + 1))) (a : LabelWeightsOn S) :
    chartInterpolation hS x hx w a 1 = realizationPoint (simplexOnLabels hS
      (K.map (labelSubsetMap hS hx).op x.2)) a := by
  rw [chartInterpolation, mixWeights_one]
  exact (realizationPoint_map (labelSubsetMap hS hx) (simplexOnLabels (labelSet_nonempty x.1) x.2) a).symm.trans
    (congrArg (fun y => realizationPoint y a) (simplexOnLabels_subsetMap hS hx x.2))

private theorem chartInterpolation_map {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (functor.obj K) _⦋n⦌) (hx : S ⊆ (x.1.restrict f).labels)
    (w : StdSimplex ℝ (Fin (m + 1))) (a : LabelWeightsOn S) (t : I) :
    chartInterpolation hS ((functor.obj K).map f.op x) hx w a t =
      chartInterpolation hS x (hx.trans (x.1.labels_restrict_subset f)) (w.map f.toOrderHom) a t := by
  let y := (functor.obj K).map f.op x
  let g := x.1.imageFace f
  have he : g = labelSubsetMap (labelSet_nonempty y.1) (x.1.labels_restrict_subset f) :=
    imageFace_eq_labelSubsetMap x.1 f
  have hy : simplexOnLabels (labelSet_nonempty y.1) y.2 =
      (functor.obj K).map g.op (simplexOnLabels (labelSet_nonempty x.1) x.2) := by
    change simplexOnLabels (labelSet_nonempty y.1) (K.map g.op x.2) = _
    rw [he]
    exact (simplexOnLabels_subsetMap (labelSet_nonempty y.1) (x.1.labels_restrict_subset f) x.2).symm
  have hw : (w.map y.1.projection.toOrderHom).map g.toOrderHom =
      (w.map f.toOrderHom).map x.1.projection.toOrderHom := by
    exact ((StdSimplex.map_comp w y.1.projection.toOrderHom g.toOrderHom).symm.trans
      (congrArg (fun θ : ⦋m⦌ ⟶ x.1.shape => w.map θ.toOrderHom)
        (Labeling.projection_naturality x.1 f).symm)).trans
          (StdSimplex.map_comp w f.toOrderHom x.1.projection.toOrderHom)
  have ha : (a.map (labelSubsetMap hS hx).toOrderHom).map g.toOrderHom =
      a.map (labelSubsetMap hS (hx.trans (x.1.labels_restrict_subset f))).toOrderHom :=
    (StdSimplex.map_comp a _ _).symm.trans
      (congrArg (fun θ : labelOrdinal S ⟶ x.1.shape => a.map θ.toOrderHom)
        (labelSubsetMap_imageFace hS x.1 f hx))
  let b := mixWeights (w.map y.1.projection.toOrderHom) (a.map (labelSubsetMap hS hx).toOrderHom) t
  calc
    _ = realizationPoint ((functor.obj K).map g.op (simplexOnLabels (labelSet_nonempty x.1) x.2)) b :=
      congrArg (fun z => realizationPoint z b) hy
    _ = realizationPoint (simplexOnLabels (labelSet_nonempty x.1) x.2) (b.map g.toOrderHom) :=
      realizationPoint_map g _ b
    _ = _ := by
      change realizationPoint (simplexOnLabels (labelSet_nonempty x.1) x.2)
        ((mixWeights (w.map y.1.projection.toOrderHom) (a.map (labelSubsetMap hS hx).toOrderHom) t).map
          g.toOrderHom) = _
      exact congrArg (fun q => realizationPoint (simplexOnLabels (labelSet_nonempty x.1) x.2) q)
        ((mixWeights_map g.toOrderHom (w.map y.1.projection.toOrderHom)
          (a.map (labelSubsetMap hS hx).toOrderHom) t).trans
          (congrArg₂ (fun x y => mixWeights x y t) hw ha))

private theorem chartInterpolation_subset {K : SSet.{u}} {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T)
    {n : SimplexCategory} (x : (functor.obj K).obj (op n)) (hx : T ⊆ x.1.labels)
    (w : StdSimplex ℝ (Fin (n.len + 1))) (a : LabelWeightsOn S) (t : I) :
    chartInterpolation hS x (hST.trans hx) w a t =
      chartInterpolation (hS.mono hST) x hx w (a.map (labelSubsetMap hS hST).toOrderHom) t := by
  have h := (congrArg (fun θ : labelOrdinal S ⟶ x.1.shape => a.map θ.toOrderHom)
      (labelSubsetMap_comp hS hST hx).symm).trans
        (StdSimplex.map_comp a (labelSubsetMap hS hST).toOrderHom
          (labelSubsetMap (hS.mono hST) hx).toOrderHom)
  exact congrArg (fun q => realizationPoint (simplexOnLabels (labelSet_nonempty x.1) x.2)
    (mixWeights (w.map x.1.projection.toOrderHom) q t)) h

private abbrev InterpolationParams (S : Finset ℕ) := LabelWeightsOn S × I

private def InterpolationTarget (K : SSet.{u}) : TopCat.{u} :=
  @TopCat.of (Option |functor.obj K|) (pointAdjoinedTopology _)

private def partialChartInterpolation {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (p : StdSimplex ℝ (Fin (n + 1)) × InterpolationParams S) :
    InterpolationTarget K := by
  classical
  exact if h : realizationPoint x p.1 ∈ positiveLabelIntersection K S then
    some (chartInterpolation hS x (labels_subset_of_realizationPoint h) p.1 p.2.1 p.2.2) else none

private theorem partialChartInterpolation_of_mem {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (p : StdSimplex ℝ (Fin (n + 1)) × InterpolationParams S)
    (h : realizationPoint x p.1 ∈ positiveLabelIntersection K S) :
    partialChartInterpolation hS x p =
      some (chartInterpolation hS x (labels_subset_of_realizationPoint h) p.1 p.2.1 p.2.2) := by
  unfold partialChartInterpolation
  exact dite_eq_left h

private theorem partialChartInterpolation_of_notMem {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (p : StdSimplex ℝ (Fin (n + 1)) × InterpolationParams S)
    (h : realizationPoint x p.1 ∉ positiveLabelIntersection K S) :
    partialChartInterpolation hS x p = none := by
  unfold partialChartInterpolation
  exact dite_eq_right h

private theorem continuous_partialChartInterpolation {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) : Continuous (partialChartInterpolation hS x) := by
  apply continuous_def.mpr
  intro U hU
  have hnU : none ∈ U → U = Set.univ := hU.1
  by_cases hn : none ∈ U
  · rw [hnU hn, Set.preimage_univ]
    exact isOpen_univ
  by_cases hx : S ⊆ x.1.labels
  · let P : Set (StdSimplex ℝ (Fin (n + 1)) × InterpolationParams S) :=
      {p | realizationPoint x p.1 ∈ positiveLabelIntersection K S}
    let f : StdSimplex ℝ (Fin (n + 1)) × InterpolationParams S → |functor.obj K| :=
      fun p => chartInterpolation hS x hx p.1 p.2.1 p.2.2
    have hP : IsOpen P := (isOpen_positiveLabelIntersection K S).preimage
      ((continuous_realizationPoint x).comp continuous_fst)
    have hf : IsOpen (f ⁻¹' (Option.some ⁻¹' U)) :=
      hU.2.preimage (continuous_chartInterpolation hS x hx)
    convert hP.inter hf using 1
    ext p
    change partialChartInterpolation hS x p ∈ U ↔
      realizationPoint x p.1 ∈ positiveLabelIntersection K S ∧ some (f p) ∈ U
    by_cases hp : realizationPoint x p.1 ∈ positiveLabelIntersection K S
    · rw [partialChartInterpolation_of_mem hS x p hp]
      exact ⟨fun h => ⟨hp, h⟩, And.right⟩
    · rw [partialChartInterpolation_of_notMem hS x p hp]
      exact iff_of_false hn (fun h => hp h.1)
  · have hEmpty : partialChartInterpolation hS x ⁻¹' U = ∅ := by
      ext p
      change partialChartInterpolation hS x p ∈ U ↔ False
      have hp : realizationPoint x p.1 ∉ positiveLabelIntersection K S := fun h =>
        hx (labels_subset_of_realizationPoint h)
      rw [partialChartInterpolation_of_notMem hS x p hp]
      exact iff_false_intro hn
    rw [hEmpty]
    exact isOpen_empty

private abbrev InterpolationMapSpace (K : SSet.{u}) (S : Finset ℕ) : TopCat.{u} :=
  TopCat.of C(InterpolationParams S, InterpolationTarget K)

private def chartInterpolationMap {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) : C(StdSimplex ℝ (Fin (n + 1)), InterpolationMapSpace K S) :=
  (⟨partialChartInterpolation hS x, continuous_partialChartInterpolation hS x⟩ :
    C(StdSimplex ℝ (Fin (n + 1)) × InterpolationParams S, InterpolationTarget K)).curry

private theorem chartInterpolationMap_map {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    chartInterpolationMap hS ((functor.obj K).map f.op x) w =
      chartInterpolationMap hS x (w.map f.toOrderHom) := by
  apply ContinuousMap.ext
  intro p
  change partialChartInterpolation hS ((functor.obj K).map f.op x) (w, p) =
    partialChartInterpolation hS x (w.map f.toOrderHom, p)
  by_cases h : realizationPoint ((functor.obj K).map f.op x) w ∈ positiveLabelIntersection K S
  · have h' : realizationPoint x (w.map f.toOrderHom) ∈ positiveLabelIntersection K S :=
      realizationPoint_map f x w ▸ h
    refine (partialChartInterpolation_of_mem hS _ (w, p) h).trans ?_
    refine Eq.trans ?_ (partialChartInterpolation_of_mem hS _ (w.map f.toOrderHom, p) h').symm
    exact congrArg some (chartInterpolation_map hS f x (labels_subset_of_realizationPoint h) w p.1 p.2)
  · have h' : realizationPoint x (w.map f.toOrderHom) ∉ positiveLabelIntersection K S :=
      realizationPoint_map f x w ▸ h
    exact (partialChartInterpolation_of_notMem hS _ (w, p) h).trans
      (partialChartInterpolation_of_notMem hS x (w.map f.toOrderHom, p) h').symm

private def singularInterpolationMap (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    functor.obj K ⟶ TopCat.toSSet.obj (InterpolationMapSpace K S) where
  app m := ↾fun x => (TopCat.toSSetObjEquiv _ m).symm (chartInterpolationMap hS x)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro w
    change TopCat.toSSetObjEquiv _ n ((TopCat.toSSetObjEquiv _ n).symm
      (chartInterpolationMap hS ((functor.obj K).map f x))) w =
      TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj (InterpolationMapSpace K S)).map f
        ((TopCat.toSSetObjEquiv _ m).symm (chartInterpolationMap hS x))) w
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := InterpolationMapSpace K S) f.unop
      ((TopCat.toSSetObjEquiv _ m).symm (chartInterpolationMap hS x)) w
    change TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj (InterpolationMapSpace K S)).map f
      ((TopCat.toSSetObjEquiv _ m).symm (chartInterpolationMap hS x))) w = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, h]
    exact chartInterpolationMap_map hS f.unop x w

private def realizedInterpolationMap (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    |functor.obj K| ⟶ InterpolationMapSpace K S :=
  (sSetTopAdj.homEquiv _ _).symm (singularInterpolationMap K hS)

private theorem realizedInterpolationMap_realizationPoint {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    realizedInterpolationMap K hS (realizationPoint x w) = chartInterpolationMap hS x w := by
  rw [realizationPoint_homEquiv_apply, realizedInterpolationMap, Equiv.apply_symm_apply]
  change TopCat.toSSetObjEquiv (InterpolationMapSpace K S) (op ⦋n⦌)
    ((TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm (chartInterpolationMap hS x)) w = _
  rw [Equiv.apply_symm_apply]

private def partialInterpolation (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    C(positiveLabelIntersection K S × InterpolationParams S, InterpolationTarget K) := by
  let : T2Space (LabelWeightsOn S) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact (realizedInterpolationMap K hS).hom.uncurry.comp
    ((ContinuousMap.subtypeVal (positiveLabelIntersection K S)).prodMap (ContinuousMap.id _))

private theorem partialInterpolation_realizationPoint {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1)))
    (h : realizationPoint x w ∈ positiveLabelIntersection K S) (a : LabelWeightsOn S) (t : I) :
    partialInterpolation K hS (⟨realizationPoint x w, h⟩, (a, t)) =
      some (chartInterpolation hS x (labels_subset_of_realizationPoint h) w a t) := by
  change (realizedInterpolationMap K hS (realizationPoint x w)) (a, t) = _
  exact (DFunLike.congr_fun (realizedInterpolationMap_realizationPoint hS x w) (a, t)).trans
    (partialChartInterpolation_of_mem hS x (w, (a, t)) h)

private theorem partialInterpolation_isSome {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    (p : positiveLabelIntersection K S × InterpolationParams S) :
    (partialInterpolation K hS p : Option _).isSome := by
  obtain ⟨⟨z, hz⟩, a, t⟩ := p
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint z
  rw [partialInterpolation_realizationPoint hS x w hz a t]
  rfl

/-- Interpolate continuously from an actual realized point to its recorded
face at the given barycentric weights on the selected labels. -/
def positiveInterpolation (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    C(positiveLabelIntersection K S × (LabelWeightsOn S × I), |functor.obj K|) where
  toFun p := (partialInterpolation K hS p : Option _).get (partialInterpolation_isSome hS p)
  continuous_toFun := continuous_get_of_isSome (partialInterpolation K hS)
    (partialInterpolation K hS).continuous (partialInterpolation_isSome hS)

private theorem positiveInterpolation_realizationPoint {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1)))
    (h : realizationPoint x w ∈ positiveLabelIntersection K S) (a : LabelWeightsOn S) (t : I) :
    positiveInterpolation K hS (⟨realizationPoint x w, h⟩, (a, t)) =
      chartInterpolation hS x (labels_subset_of_realizationPoint h) w a t := by
  apply Option.some.inj
  exact (Option.some_get (partialInterpolation_isSome hS (⟨realizationPoint x w, h⟩, (a, t)))).trans
    (partialInterpolation_realizationPoint hS x w h a t)

/-- Interpolation starts at the original realized point. -/
theorem positiveInterpolation_zero {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    (z : positiveLabelIntersection K S) (a : LabelWeightsOn S) :
    positiveInterpolation K hS (z, (a, 0)) = z.val := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint z
  exact (positiveInterpolation_realizationPoint hS x w hz a 0).trans
    (chartInterpolation_zero hS x (labels_subset_of_realizationPoint hz) w a)

/-- Interpolation ends at the actual recorded simplex with the chosen weights. -/
theorem positiveInterpolation_one {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    (z : positiveLabelIntersection K S) (a : LabelWeightsOn S) :
    positiveInterpolation K hS (z, (a, 1)) = realizationPoint (simplexOnLabels hS (positiveFaceRecord K hS z)) a := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint z
  exact ((positiveInterpolation_realizationPoint hS x w hz a 1).trans
    (chartInterpolation_one hS x (labels_subset_of_realizationPoint hz) w a)).trans
    (congrArg (fun y => realizationPoint (simplexOnLabels hS y) a)
      (positiveFaceRecord_realizationPoint hS x w hz).symm)

/-- Including the weights on a smaller label set gives the same interpolation
on the larger positive intersection. -/
theorem positiveInterpolation_subset {K : SSet.{u}} {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T)
    (z : positiveLabelIntersection K T) (a : LabelWeightsOn S) (t : I) :
    positiveInterpolation K hS (⟨z.val, positiveLabelIntersection_antitone K hST z.prop⟩, (a, t)) =
      positiveInterpolation K (hS.mono hST) (z, (a.map (labelSubsetMap hS hST).toOrderHom, t)) := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint z
  have h := positiveLabelIntersection_antitone K hST hz
  exact ((positiveInterpolation_realizationPoint hS x w h a t).trans
    (chartInterpolation_subset hS hST x (labels_subset_of_realizationPoint hz) w a t)).trans
    (positiveInterpolation_realizationPoint (hS.mono hST) x w hz
      (a.map (labelSubsetMap hS hST).toOrderHom) t).symm

/-- The zero-labeled lift is in the singleton intersection for label zero. -/
theorem mem_positiveLabelIntersection_vertex {K : SSet.{u}} (v : K _⦋0⦌) :
    realizedVertex (vertex v) ∈ positiveLabelIntersection K ({0} : Finset ℕ) := by
  apply mem_positiveLabelIntersection.mpr
  intro k
  exact (mem_positiveLabelLocus_vertex v k.val).mpr (Finset.mem_singleton.mp k.prop)

/-- Interpolation on label zero fixes the realized zero-labeled lift of a vertex. -/
theorem positiveInterpolation_vertex {K : SSet.{u}} (v : K _⦋0⦌)
    (a : LabelWeightsOn ({0} : Finset ℕ)) (t : I) :
    positiveInterpolation K (Finset.singleton_nonempty 0)
      (⟨realizedVertex (vertex v), mem_positiveLabelIntersection_vertex v⟩, (a, t)) =
        realizedVertex (vertex v) := by
  let x := vertex v
  let w : StdSimplex ℝ (Fin 1) := .single 0
  have hx : realizedVertex x = realizationPoint x w := realizedVertex_realizationPoint x
  have hp : realizationPoint x w ∈ positiveLabelIntersection K ({0} : Finset ℕ) :=
    hx ▸ mem_positiveLabelIntersection_vertex v
  have hs : Subsingleton (LabelWeightsOn x.1.labels) := by
    change Subsingleton (StdSimplex ℝ (Fin ((Labeling.constant ⦋0⦌ 0).shape.len + 1)))
    rw [Labeling.shape_constant]
    infer_instance
  let f := labelSubsetMap (Finset.singleton_nonempty 0) (labels_subset_of_realizationPoint hp)
  have ha : a.map f.toOrderHom = w.map x.1.projection.toOrderHom := hs.elim _ _
  have hEq : chartInterpolation (Finset.singleton_nonempty 0) x (labels_subset_of_realizationPoint hp) w a t =
      chartInterpolation (Finset.singleton_nonempty 0) x (labels_subset_of_realizationPoint hp) w a 0 := by
    let c := w.map x.1.projection.toOrderHom
    exact congrArg (fun b => realizationPoint (simplexOnLabels (labelSet_nonempty x.1) x.2) b)
      (((congrArg (fun q => mixWeights c q t) ha).trans (mixWeights_self c t)).trans
        (mixWeights_zero c (a.map f.toOrderHom)).symm)
  have hChart := positiveInterpolation_realizationPoint (Finset.singleton_nonempty 0) x w hp a t
  have hZero := chartInterpolation_zero (Finset.singleton_nonempty 0) x (labels_subset_of_realizationPoint hp) w a
  have hz : (⟨realizedVertex x, mem_positiveLabelIntersection_vertex v⟩ :
      positiveLabelIntersection K ({0} : Finset ℕ)) = ⟨realizationPoint x w, hp⟩ := Subtype.ext hx
  exact (congrArg (fun z => positiveInterpolation K (Finset.singleton_nonempty 0) (z, (a, t))) hz).trans
    (((hChart.trans hEq).trans hZero).trans hx.symm)

end

end HigherToposTheory.LabeledSimplicialResolution
