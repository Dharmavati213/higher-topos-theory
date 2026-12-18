module

public import HigherToposTheory.Chapter1.RelativeGridLabels
public import HigherToposTheory.Chapter1.LabeledResolutionInterpolation
public import HigherToposTheory.Chapter1.LabeledResolutionBasedSection
import all HigherToposTheory.Chapter1.LabeledResolutionPositiveFaces
import all HigherToposTheory.Chapter1.LabeledResolutionPositiveSupport
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Relative simplicial approximation of based cubes

The positive face record is constant on a characteristic grid simplex and
restricts along every actual simplex operator. The resulting simplicial map
represents the end of the interpolation, which is fixed on the entire cubical
boundary. This gives relative simplicial representatives for the ordinary
realization comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Opposite SSet Simplicial Convexity
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace HigherToposTheory.RealizedGrid

open LabeledSimplicialResolution

noncomputable section

variable {K : SSet.{u}} {n d : ℕ} {g : C(I^(Fin d), |functor.obj K|)}

private theorem labelNonempty {m : SimplexCategory} (l : Labeling m) : l.labels.Nonempty :=
  ⟨l 0, (l.mem_labels _).mpr ⟨0, rfl⟩⟩

private def chartPos (L : RelativeGridLabels n g) {m : SimplexCategory}
    (x : (cubicalGrid.{u} n d).obj (op m)) :
    C(StdSimplex ℝ (Fin (m.len + 1)), positiveLabelIntersection K (L.label x).labels) :=
  ⟨fun w => ⟨g (cubicalHomeomorph n d (realizationPoint x w)), L.positive x w⟩,
    (g.continuous.comp ((cubicalHomeomorph n d).continuous.comp (continuous_realizationPoint x))).subtype_mk _⟩

private def chartRecord (L : RelativeGridLabels n g) {m : SimplexCategory}
    (x : (cubicalGrid.{u} n d).obj (op m)) : K.obj (op (L.label x).shape) :=
  positiveFaceRecord K (labelNonempty (L.label x)) (chartPos L x (.single 0))

private theorem chartRecord_eq (L : RelativeGridLabels n g) {m : SimplexCategory}
    (x : (cubicalGrid.{u} n d).obj (op m)) (w : StdSimplex ℝ (Fin (m.len + 1))) :
    positiveFaceRecord K (labelNonempty (L.label x)) (chartPos L x w) = chartRecord L x := by
  exact ((positiveFaceRecord K _).continuous.comp (chartPos L x).continuous).isConst_of_preconnectedSpace w _

private theorem chartLabels_subset (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    (L.label ((cubicalGrid n d).map f.op x)).labels ⊆ (L.label x).labels := by
  rw [L.naturality]
  exact (L.label x).labels_restrict_subset f

private def chartLabelInclusion (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    (L.label ((cubicalGrid n d).map f.op x)).shape ⟶ (L.label x).shape :=
  labelSubsetMap (labelNonempty _) (chartLabels_subset L f x)

private theorem projection_comp_subsetMap {r m : SimplexCategory} {l : Labeling m} {l' : Labeling r}
    {f : r ⟶ m} (hl : l' = l.restrict f) (hs : l'.labels ⊆ l.labels) :
    l'.projection ≫ labelSubsetMap (labelNonempty l') hs = f ≫ l.projection := by
  subst l'
  have h : labelSubsetMap (labelNonempty (l.restrict f)) hs = l.imageFace f := by
    unfold labelSubsetMap Labeling.imageFace orderedLabels Labeling.ordered
    rfl
  exact h.symm ▸ (Labeling.projection_naturality l f).symm

private theorem gridProjection_label_natural (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    (L.label ((cubicalGrid n d).map f.op x)).projection ≫ chartLabelInclusion L f x =
      f ≫ (L.label x).projection :=
  projection_comp_subsetMap (L.naturality f x) (chartLabels_subset L f x)

private theorem chartPos_map_val (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) (w : StdSimplex ℝ (Fin (r.len + 1))) :
    (chartPos L ((cubicalGrid n d).map f.op x) w).val = (chartPos L x (w.map f.toOrderHom)).val :=
  congrArg (fun z => g (cubicalHomeomorph n d z)) (realizationPoint_map f x w)

private theorem chartRecord_map (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    chartRecord L ((cubicalGrid n d).map f.op x) = K.map (chartLabelInclusion L f x).op (chartRecord L x) := by
  let w : StdSimplex ℝ (Fin (r.len + 1)) := .single 0
  let z := chartPos L x (w.map f.toOrderHom)
  let hs := chartLabels_subset L f x
  have hz : chartPos L ((cubicalGrid n d).map f.op x) w =
      ⟨z.val, positiveLabelIntersection_antitone K hs z.prop⟩ :=
    Subtype.ext (chartPos_map_val L f x w)
  change positiveFaceRecord K _ (chartPos L ((cubicalGrid n d).map f.op x) w) = _
  rw [hz, positiveFaceRecord_subset (labelNonempty _) hs z]
  exact congrArg (K.map (chartLabelInclusion L f x).op) (chartRecord_eq L x (w.map f.toOrderHom))

private def approximationSimplex (L : RelativeGridLabels n g) {m : SimplexCategory}
    (x : (cubicalGrid.{u} n d).obj (op m)) : (functor.obj K).obj (op m) :=
  (functor.obj K).map (L.label x).projection.op (simplexOnLabels (labelNonempty _) (chartRecord L x))

private theorem approximationSimplex_map (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) :
    approximationSimplex L ((cubicalGrid n d).map f.op x) = (functor.obj K).map f.op (approximationSimplex L x) := by
  let E := functor.obj K
  let y := (cubicalGrid n d).map f.op x
  let l := L.label x
  let l' := L.label y
  let z := simplexOnLabels (labelNonempty l) (chartRecord L x)
  let e := chartLabelInclusion L f x
  have hface : simplexOnLabels (labelNonempty l') (chartRecord L y) = E.map e.op z :=
    (congrArg (simplexOnLabels (labelNonempty l')) (chartRecord_map L f x)).trans
      (simplexOnLabels_subsetMap (labelNonempty l') (chartLabels_subset L f x) (chartRecord L x)).symm
  calc
    approximationSimplex L y = E.map l'.projection.op (E.map e.op z) :=
      congrArg (E.map l'.projection.op) hface
    _ = E.map (l'.projection ≫ e).op z := (E.map_comp_apply e.op l'.projection.op z).symm
    _ = E.map (f ≫ l.projection).op z :=
      congrArg (fun k : r ⟶ l.shape => E.map k.op z) (gridProjection_label_natural L f x)
    _ = E.map f.op (approximationSimplex L x) := E.map_comp_apply l.projection.op f.op z

private def approximationMap (L : RelativeGridLabels n g) : cubicalGrid.{u} n d ⟶ functor.obj K where
  app _ := ↾fun x => approximationSimplex L x
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (approximationSimplex_map L f.unop)

private theorem simplexOnRecord_eq_of_realizationPoint {m : ℕ}
    (l : Labeling ⦋m⦌) (q : positiveLabelIntersection K l.labels)
    (z : (functor.obj K) _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1)))
    (hl : l = z.1) (hq : q.val = realizationPoint z w) :
    (functor.obj K).map l.projection.op
      (simplexOnLabels (labelNonempty l) (positiveFaceRecord K (labelNonempty l) q)) = z := by
  subst l
  have hp : realizationPoint z w ∈ positiveLabelIntersection K z.1.labels := hq ▸ q.prop
  have he : q = ⟨realizationPoint z w, hp⟩ := Subtype.ext hq
  have hid : labelSubsetMap (labelNonempty z.1) (labels_subset_of_realizationPoint hp) = 𝟙 _ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply (orderedLabels z.1.labels (labelNonempty z.1)).injective
    apply Subtype.ext
    exact orderedLabels_subsetMap (labelNonempty z.1) (labels_subset_of_realizationPoint hp) i
  rw [he, positiveFaceRecord_realizationPoint, hid, op_id, K.map_id]
  exact simplexOnLabels_projection z (labelNonempty z.1)

private theorem chartPos_boundary_val (v : K _⦋0⦌)
    (p : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v)))
    (L : RelativeGridLabels n p.val) {m : ℕ} (x : (gridBoundary n d : SSet.{u}) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    (chartPos L ((gridBoundary n d).ι.app (op ⦋m⦌) x) w).val = realizedVertex (vertex v) := by
  apply GenLoop.boundary p
  rw [← Set.mem_preimage, ← range_realization_gridBoundary]
  exact ⟨realizationPoint x w, realizationPoint_naturality (gridBoundary n d).ι x w⟩

private theorem approximationMap_boundary (v : K _⦋0⦌)
    (p : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v)))
    (L : RelativeGridLabels n p.val) :
    (gridBoundary n d).ι ≫ approximationMap L = SSet.const (vertex v) := by
  apply NatTrans.ext
  funext j
  obtain ⟨⟨m⟩⟩ := j
  apply ConcreteCategory.hom_ext
  intro x
  let y := (gridBoundary n d).ι.app (op ⦋m⦌) x
  let w : StdSimplex ℝ (Fin (m + 1)) := .single 0
  let z : (functor.obj K) _⦋m⦌ :=
    (functor.obj K).map (⦋m⦌.const ⦋0⦌ 0).op (vertex v)
  change approximationSimplex L y = z
  have hl : L.label y = z.1 := L.boundary y x.prop
  have hz : realizationPoint z w = realizedVertex (vertex v) := by
    dsimp only [z]
    rw [realizationPoint_map, realizedVertex_realizationPoint]
    congr 1
    exact Subsingleton.elim _ _
  exact simplexOnRecord_eq_of_realizationPoint (L.label y) (chartPos L y w) z w hl
    ((chartPos_boundary_val v p L x w).trans hz.symm)

private def chartWeights (L : RelativeGridLabels n g) {m : SimplexCategory}
    (x : (cubicalGrid.{u} n d).obj (op m)) (w : StdSimplex ℝ (Fin (m.len + 1))) :
    LabelWeightsOn (L.label x).labels :=
  w.map (L.label x).projection.toOrderHom

private theorem chartWeights_map (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) (w : StdSimplex ℝ (Fin (r.len + 1))) :
    (chartWeights L ((cubicalGrid n d).map f.op x) w).map (chartLabelInclusion L f x).toOrderHom =
      chartWeights L x (w.map f.toOrderHom) := by
  let e := chartLabelInclusion L f x
  let l := L.label x
  let l' := L.label ((cubicalGrid n d).map f.op x)
  calc
    _ = w.map (l'.projection ≫ e).toOrderHom :=
      (StdSimplex.map_comp w l'.projection.toOrderHom e.toOrderHom).symm
    _ = w.map (f ≫ l.projection).toOrderHom :=
      congrArg (fun k : r ⟶ l.shape => w.map k.toOrderHom) (gridProjection_label_natural L f x)
    _ = _ := StdSimplex.map_comp w f.toOrderHom l.projection.toOrderHom

private def chartHomotopy (L : RelativeGridLabels n g) {m : SimplexCategory}
    (x : (cubicalGrid.{u} n d).obj (op m)) :
    C(StdSimplex ℝ (Fin (m.len + 1)) × I, |functor.obj K|) :=
  (positiveInterpolation K (labelNonempty (L.label x))).comp
    ⟨fun p => (chartPos L x p.1, (chartWeights L x p.1, p.2)),
      ((chartPos L x).continuous.comp continuous_fst).prodMk
        (((StdSimplex.continuous_map ℝ _).comp continuous_fst).prodMk continuous_snd)⟩

private theorem chartHomotopy_map (L : RelativeGridLabels n g) {r m : SimplexCategory}
    (f : r ⟶ m) (x : (cubicalGrid.{u} n d).obj (op m)) (w : StdSimplex ℝ (Fin (r.len + 1))) (t : I) :
    chartHomotopy L ((cubicalGrid n d).map f.op x) (w, t) = chartHomotopy L x (w.map f.toOrderHom, t) := by
  let y := (cubicalGrid n d).map f.op x
  let hs := chartLabels_subset L f x
  let z := chartPos L x (w.map f.toOrderHom)
  have hz : chartPos L y w = ⟨z.val, positiveLabelIntersection_antitone K hs z.prop⟩ :=
    Subtype.ext (chartPos_map_val L f x w)
  change positiveInterpolation K _ (chartPos L y w, (chartWeights L y w, t)) =
    positiveInterpolation K _ (z, (chartWeights L x (w.map f.toOrderHom), t))
  rw [hz, positiveInterpolation_subset (labelNonempty _) hs z, ← chartWeights_map L f x w]
  rfl

private abbrev pathSpace (K : SSet.{u}) : TopCat.{u} := TopCat.of C(I, |functor.obj K|)

private def singularApproximationHomotopy (L : RelativeGridLabels n g) :
    cubicalGrid.{u} n d ⟶ TopCat.toSSet.obj (pathSpace K) where
  app m := ↾fun x => (TopCat.toSSetObjEquiv (pathSpace K) m).symm (chartHomotopy L x).curry
  naturality m r f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv (pathSpace K) r).injective
    apply ContinuousMap.ext
    intro w
    apply ContinuousMap.ext
    intro t
    change TopCat.toSSetObjEquiv (pathSpace K) r ((TopCat.toSSetObjEquiv (pathSpace K) r).symm
      (chartHomotopy L ((cubicalGrid n d).map f x)).curry) w t =
      TopCat.toSSetObjEquiv (pathSpace K) r ((TopCat.toSSet.obj (pathSpace K)).map f
        ((TopCat.toSSetObjEquiv (pathSpace K) m).symm (chartHomotopy L x).curry)) w t
    rw [Equiv.apply_symm_apply]
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := pathSpace K) f.unop
      ((TopCat.toSSetObjEquiv (pathSpace K) m).symm (chartHomotopy L x).curry) w
    change TopCat.toSSetObjEquiv (pathSpace K) r ((TopCat.toSSet.obj (pathSpace K)).map f
      ((TopCat.toSSetObjEquiv (pathSpace K) m).symm (chartHomotopy L x).curry)) w = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact chartHomotopy_map L f.unop x w t

private def realizedApproximationHomotopy (L : RelativeGridLabels n g) :
    C(|cubicalGrid.{u} n d| × I, |functor.obj K|) :=
  ((sSetTopAdj.homEquiv _ (pathSpace K)).symm (singularApproximationHomotopy L)).hom.uncurry

private theorem realizedApproximationHomotopy_realizationPoint (L : RelativeGridLabels n g)
    {m : ℕ} (x : (cubicalGrid.{u} n d) _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) (t : I) :
    realizedApproximationHomotopy L (realizationPoint x w, t) = chartHomotopy L x (w, t) := by
  change ((sSetTopAdj.homEquiv _ (pathSpace K)).symm (singularApproximationHomotopy L))
    (realizationPoint x w) t = _
  rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
  change TopCat.toSSetObjEquiv (pathSpace K) (op ⦋m⦌) ((TopCat.toSSetObjEquiv (pathSpace K) (op ⦋m⦌)).symm
    (chartHomotopy L x).curry) w t = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem realizedApproximationHomotopy_zero (L : RelativeGridLabels n g) (z : |cubicalGrid.{u} n d|) :
    realizedApproximationHomotopy L (z, 0) = g (cubicalHomeomorph n d z) := by
  obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizedApproximationHomotopy_realizationPoint]
  exact positiveInterpolation_zero (labelNonempty _) (chartPos L x w) (chartWeights L x w)

private theorem realizedApproximationHomotopy_one (L : RelativeGridLabels n g) (z : |cubicalGrid.{u} n d|) :
    realizedApproximationHomotopy L (z, 1) = toTop.map (approximationMap L) z := by
  obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint z
  rw [realizedApproximationHomotopy_realizationPoint, realizationPoint_naturality]
  change positiveInterpolation K _ (chartPos L x w, (chartWeights L x w, 1)) =
    realizationPoint (approximationSimplex L x) w
  rw [positiveInterpolation_one, chartRecord_eq, approximationSimplex]
  exact (realizationPoint_map (L.label x).projection
    (simplexOnLabels (labelNonempty _) (chartRecord L x)) w).symm

private theorem realizedApproximationHomotopy_boundary (v : K _⦋0⦌)
    (p : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v))) (L : RelativeGridLabels n p.val)
    (z : |cubicalGrid.{u} n d|) (hz : z ∈ Set.range (toTop.map (gridBoundary n d).ι)) (t : I) :
    realizedApproximationHomotopy L (z, t) = realizedVertex (vertex v) := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint a
  let y := (gridBoundary n d).ι.app (op ⦋m⦌) x
  have hy : y ∈ (gridBoundary n d).obj (op ⦋m⦌) := x.prop
  have hlabels : (L.label y).labels = {0} := by rw [L.boundary y hy, Labeling.labels_constant]
  have hS : (L.label y).labels ⊆ ({0} : Finset ℕ) := hlabels.le
  let zb : positiveLabelIntersection K ({0} : Finset ℕ) :=
    ⟨realizedVertex (vertex v), mem_positiveLabelIntersection_vertex v⟩
  have hpos : chartPos L y w = ⟨zb.val, positiveLabelIntersection_antitone K hS zb.prop⟩ :=
    Subtype.ext (chartPos_boundary_val v p L x w)
  rw [realizationPoint_naturality, realizedApproximationHomotopy_realizationPoint]
  change positiveInterpolation K _ (chartPos L y w, (chartWeights L y w, t)) = _
  rw [hpos, positiveInterpolation_subset (labelNonempty _) hS zb]
  exact positiveInterpolation_vertex v _ t

private theorem exists_labeledRepresentative (v : K _⦋0⦌)
    (p : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v))) :
    ∃ (n : ℕ) (a : cubicalGrid.{u} n d ⟶ functor.obj K)
      (r : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v))),
      (gridBoundary n d).ι ≫ a = SSet.const (vertex v) ∧
        (∀ z : |cubicalGrid.{u} n d|, toTop.map a z = r (cubicalHomeomorph n d z)) ∧
        GenLoop.Homotopic p r := by
  obtain ⟨n, ⟨L⟩⟩ := exists_relativeGridLabels v d p
  let e := cubicalHomeomorph.{u} n d
  let a := approximationMap L
  have hbd (z : I^(Fin d)) (hz : z ∈ Cube.boundary (Fin d)) :
      e.symm z ∈ Set.range (toTop.map (gridBoundary n d).ι) := by
    rw [range_realization_gridBoundary]
    change e (e.symm z) ∈ Cube.boundary (Fin d)
    rwa [Homeomorph.apply_symm_apply]
  let r : GenLoop (Fin d) |functor.obj K| (realizedVertex (vertex v)) :=
    ⟨(toTop.map a).hom.comp ⟨e.symm, e.symm.continuous⟩, fun z hz =>
      (realizedApproximationHomotopy_one L (e.symm z)).symm.trans
        (realizedApproximationHomotopy_boundary v p L (e.symm z) (hbd z hz) 1)⟩
  refine ⟨n, a, r, approximationMap_boundary v p L, ?_, ⟨{ toHomotopy := ?_, prop' := ?_ }⟩⟩
  · intro z
    change toTop.map a z = toTop.map a (e.symm (e z))
    rw [Homeomorph.symm_apply_apply]
  · refine { toFun := fun z => realizedApproximationHomotopy L (e.symm z.2, z.1)
             continuous_toFun := (realizedApproximationHomotopy L).continuous.comp
               ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst)
             map_zero_left := fun z => ?_
             map_one_left := fun z => realizedApproximationHomotopy_one L (e.symm z) }
    rw [realizedApproximationHomotopy_zero]
    exact congrArg p.val (e.apply_symm_apply z)
  · intro t z hz
    change realizedApproximationHomotopy L (e.symm z, t) = p z
    rw [realizedApproximationHomotopy_boundary v p L _ (hbd z hz), GenLoop.boundary p z hz]

/-- A based cube in a simplicial realization has a finite grid representative
whose restriction to the whole boundary is the constant simplicial map. -/
theorem exists_simplicialRepresentative_const_boundary (v : K _⦋0⦌) (d : ℕ)
    (q : GenLoop (Fin d) |K| (realizedVertex v)) :
    ∃ (n : ℕ) (a : cubicalGrid.{u} n d ⟶ K) (r : GenLoop (Fin d) |K| (realizedVertex v)),
      (gridBoundary n d).ι ≫ a = SSet.const v ∧
        (∀ z : |cubicalGrid.{u} n d|, toTop.map a z = r (cubicalHomeomorph n d z)) ∧
        GenLoop.Homotopic q r := by
  obtain ⟨p, hp⟩ := exists_basedCubeLift v q
  obtain ⟨n, a, r, hboundary, ha, hr⟩ := exists_labeledRepresentative v p
  let f := toTop.map (counit.app K)
  let r' : GenLoop (Fin d) |K| (realizedVertex v) :=
    ⟨f.hom.comp r.val, fun z hz => by
      change f (r z) = _
      rw [GenLoop.boundary r z hz, realizedVertex_naturality, counit_vertex]⟩
  refine ⟨n, a ≫ counit.app K, r', ?_, ?_, ?_⟩
  · rw [← Category.assoc, hboundary, SSet.const_comp, counit_vertex]
  · intro z
    rw [toTop.map_comp_apply]
    exact congrArg f (ha z)
  · exact hp.symm.trans (hr.comp_continuousMap f.hom)

/-- Every based cube in an ordinary simplicial realization is homotopic
relative to its whole boundary to the realization of an actual simplicial
map from a finite cubical grid. -/
theorem exists_simplicialRepresentative (v : K _⦋0⦌) (d : ℕ)
    (q : GenLoop (Fin d) |K| (realizedVertex v)) :
    ∃ (n : ℕ) (a : cubicalGrid.{u} n d ⟶ K) (r : GenLoop (Fin d) |K| (realizedVertex v)),
      (∀ z : |cubicalGrid.{u} n d|, toTop.map a z = r (cubicalHomeomorph n d z)) ∧
        GenLoop.Homotopic q r := by
  obtain ⟨n, a, r, _, ha, hr⟩ := exists_simplicialRepresentative_const_boundary v d q
  exact ⟨n, a, r, ha, hr⟩

end

end HigherToposTheory.RealizedGrid
