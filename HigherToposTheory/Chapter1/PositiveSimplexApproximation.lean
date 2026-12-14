module

public import HigherToposTheory.Chapter1.LabeledResolutionPositiveFaces
import all HigherToposTheory.Chapter1.LabeledResolutionPositiveSupport
import all HigherToposTheory.Chapter1.LabeledSimplicialResolution
import all HigherToposTheory.Chapter1.LabeledResolutionApproximation
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Simplicial approximation with compatible positive labels

On each characteristic simplex the positive labels select a face and
the natural label vector pulls it back to the original dimension.
The comparison is strict for maps on both the domain and the target.
In particular it survives maps that identify vertices or higher simplices.
-/

public section

open CategoryTheory SSet Opposite Convexity
open scoped Simplicial Topology

universe u

namespace HigherToposTheory
namespace LabeledSimplicialResolution

variable {K L : SSet.{u}} {S : Finset ℕ}

/-- Any simplicial map preserves and reflects simultaneous label positivity. -/
theorem mem_positiveLabelIntersection_map (f : K ⟶ L) (z : |functor.obj K|) :
    toTop.map (functor.map f) z ∈ positiveLabelIntersection L S ↔
      z ∈ positiveLabelIntersection K S := by
  simp only [mem_positiveLabelIntersection, mem_positiveLabelLocus_iff_support,
    labelWeights_naturality]

/-- The selected face itself, including its simplex data, is natural. -/
theorem positiveFaceRecord_naturality (f : K ⟶ L) (hS : S.Nonempty)
    (z : positiveLabelIntersection K S) :
    f.app (op (labelOrdinal S)) (positiveFaceRecord K hS z) =
      positiveFaceRecord L hS ⟨toTop.map (functor.map f) z.val,
        (mem_positiveLabelIntersection_map f z.val).mpr z.prop⟩ := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint z
  let y := (functor.map f).app _ x
  have hy : realizationPoint y w ∈ positiveLabelIntersection L S := by
    rw [show realizationPoint y w = _ from (realizationPoint_naturality (functor.map f) x w).symm]
    exact (mem_positiveLabelIntersection_map f _).mpr hz
  have he : (⟨toTop.map (functor.map f) (realizationPoint x w),
      (mem_positiveLabelIntersection_map f _).mpr hz⟩ : positiveLabelIntersection L S) =
      ⟨realizationPoint y w, hy⟩ :=
    Subtype.ext (realizationPoint_naturality (functor.map f) x w)
  rw [he, positiveFaceRecord_realizationPoint, positiveFaceRecord_realizationPoint]
  exact NatTrans.naturality_apply f (labelSubsetMap hS (labels_subset_of_realizationPoint hz)).op x.2

end LabeledSimplicialResolution

namespace RealizedGrid

open LabeledSimplicialResolution

noncomputable section

variable {D D' K L : SSet.{u}}

private def selectSimplex {m : SimplexCategory} (l : Labeling m)
    (z : positiveLabelIntersection K l.labels) : K.obj (op m) :=
  K.map l.projection.op (positiveFaceRecord K (labelNonempty l) z)

private theorem selectSimplex_naturality {m : SimplexCategory} (f : K ⟶ L)
    {l l' : Labeling m} (hl : l = l') (z : positiveLabelIntersection K l.labels)
    (z' : positiveLabelIntersection L l'.labels)
    (hz : toTop.map (functor.map f) z.val = z'.val) :
    f.app (op m) (selectSimplex l z) = selectSimplex l' z' := by
  subst l'
  have he : (⟨toTop.map (functor.map f) z.val,
      (mem_positiveLabelIntersection_map f _).mpr z.prop⟩ :
        positiveLabelIntersection L l.labels) = z' := Subtype.ext hz
  have h := positiveFaceRecord_naturality f (labelNonempty l) z
  rw [he] at h
  exact (NatTrans.naturality_apply f l.projection.op
    (positiveFaceRecord K (labelNonempty l) z)).trans (congrArg (L.map l.projection.op) h)

private theorem selectSimplex_restrict {m r : SimplexCategory} (f : r ⟶ m)
    {l : Labeling m} {l' : Labeling r} (hl : l' = l.restrict f)
    (z : positiveLabelIntersection K l.labels) (z' : positiveLabelIntersection K l'.labels)
    (hz : z'.val = z.val) : selectSimplex l' z' = K.map f.op (selectSimplex l z) := by
  have hs : l'.labels ⊆ l.labels := by rw [hl]; exact l.labels_restrict_subset f
  have he : z' = ⟨z.val, positiveLabelIntersection_antitone K hs z.prop⟩ := Subtype.ext hz
  let x : K.obj (op l.shape) := positiveFaceRecord K (labelNonempty l) z
  rw [he, selectSimplex, positiveFaceRecord_subset (labelNonempty _) hs]
  exact (K.map_comp_apply (labelSubsetMap (labelNonempty l') hs).op l'.projection.op x).symm.trans
    ((congrArg (fun k : r ⟶ l.shape => K.map k.op x) (projection_comp_subsetMap hl hs)).trans
      (K.map_comp_apply l.projection.op f.op x))

/-- Natural label vectors positive everywhere on the corresponding characteristic simplices. -/
structure PositiveLabels (D : SSet.{u}) {K : SSet.{u}} (g : C(|D|, |functor.obj K|)) where
  label : ∀ {m : SimplexCategory}, D.obj (op m) → Labeling m
  naturality {r m : SimplexCategory} (f : r ⟶ m) (x : D.obj (op m)) :
    label (D.map f.op x) = (label x).restrict f
  positive {m : ℕ} (x : D _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    g (realizationPoint x w) ∈ positiveLabelIntersection K (label x).labels

namespace PositiveLabels

variable {g : C(|D|, |functor.obj K|)} {h : C(|D'|, |functor.obj L|)}

/-- Restrict a single choice of labels to a continuous lift on another domain.
The simplicial map on the targets need not be injective. -/
def pull (B : PositiveLabels D' h) (r : D ⟶ D') (f : K ⟶ L)
    (comm : ∀ z, toTop.map (functor.map f) (g z) = h (toTop.map r z)) :
    PositiveLabels D g where
  label x := B.label (r.app _ x)
  naturality i x := by rw [NatTrans.naturality_apply, B.naturality]
  positive x w := by
    rw [← mem_positiveLabelIntersection_map f, comm, realizationPoint_naturality]
    exact B.positive _ _

theorem pull_label (B : PositiveLabels D' h) (r : D ⟶ D') (f : K ⟶ L)
    (comm : ∀ z, toTop.map (functor.map f) (g z) = h (toTop.map r z))
    {m : SimplexCategory} (x : D.obj (op m)) :
    (B.pull r f comm).label x = B.label (r.app _ x) := by rfl

variable (A : PositiveLabels D g)

private def chart {m : SimplexCategory} (x : D.obj (op m)) :
    C(StdSimplex ℝ (Fin (m.len + 1)), positiveLabelIntersection K (A.label x).labels) :=
  ⟨fun w => ⟨g (realizationPoint x w), A.positive x w⟩,
    (g.continuous.comp (continuous_realizationPoint x)).subtype_mk _⟩

private def selected {m : SimplexCategory} (x : D.obj (op m)) : K.obj (op m) :=
  selectSimplex (A.label x) (A.chart x (.single 0))

private theorem selected_eq {m : SimplexCategory} (x : D.obj (op m))
    (w : StdSimplex ℝ (Fin (m.len + 1))) :
    selectSimplex (A.label x) (A.chart x w) = A.selected x := by
  have h := ((positiveFaceRecord K (labelNonempty (A.label x))).continuous.comp
    (A.chart x).continuous).isConst_of_preconnectedSpace w (.single 0)
  exact congrArg (K.map (A.label x).projection.op) h

private theorem selected_map {m r : SimplexCategory} (i : r ⟶ m) (x : D.obj (op m)) :
    A.selected (D.map i.op x) = K.map i.op (A.selected x) := by
  let w : StdSimplex ℝ (Fin (r.len + 1)) := .single 0
  rw [← A.selected_eq x (w.map i.toOrderHom)]
  exact selectSimplex_restrict i (A.naturality i x) _ (A.chart _ w)
    (congrArg g (realizationPoint_map i x w))

/-- The chosen face on each characteristic simplex, pulled back to its
original dimension. Naturality holds for every simplex operator. -/
def approximation : D ⟶ K where
  app _ := ↾fun x => A.selected x
  naturality _ _ i := ConcreteCategory.hom_ext _ _ (A.selected_map i.unop)

/-- Compare two restrictions over a common domain. This applies at the
corners of a prism, including when one target maps non-injectively to the other. -/
@[reassoc]
theorem approximation_compare {X : SSet.{u}} (B : PositiveLabels D' h)
    (r : X ⟶ D) (s : X ⟶ D') (f : K ⟶ L)
    (labels : ∀ {m : SimplexCategory} (x : X.obj (op m)),
      A.label (r.app _ x) = B.label (s.app _ x))
    (comm : ∀ z, toTop.map (functor.map f) (g (toTop.map r z)) = h (toTop.map s z)) :
    r ≫ A.approximation ≫ f = s ≫ B.approximation := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  refine selectSimplex_naturality f (labels x) (A.chart (r.app _ x) (.single 0))
    (B.chart (s.app _ x) (.single 0)) ?_
  have e := comm (realizationPoint x (.single 0))
  rw [realizationPoint_naturality, realizationPoint_naturality] at e
  exact e

/-- Compatible labels and a commutative square give strict equality of
the approximants, even when the target map collapses simplices. -/
@[reassoc]
theorem approximation_naturality (B : PositiveLabels D' h) (r : D ⟶ D') (f : K ⟶ L)
    (labels : ∀ {m : SimplexCategory} (x : D.obj (op m)), A.label x = B.label (r.app _ x))
    (comm : ∀ z, toTop.map (functor.map f) (g z) = h (toTop.map r z)) :
    A.approximation ≫ f = r ≫ B.approximation := by
  rw [← Category.id_comp (A.approximation ≫ f)]
  apply A.approximation_compare B (𝟙 D) r f labels
  intro z
  rw [toTop.map_id]
  exact comm z

/-- Restricting the labels along the given square realizes its strict
simplicial comparison on the same domain. -/
@[reassoc]
theorem pull_approximation (B : PositiveLabels D' h) (r : D ⟶ D') (f : K ⟶ L)
    (comm : ∀ z, toTop.map (functor.map f) (g z) = h (toTop.map r z)) :
    (B.pull r f comm).approximation ≫ f = r ≫ B.approximation :=
  approximation_naturality _ _ r f (pull_label B r f comm) comm

/-- Pointwise membership in a realized labeled subobject suffices. There
is no need to choose a continuous inverse on that subobject. -/
theorem range_approximation_le (r : D' ⟶ D) (U : K.Subcomplex)
    (mem : ∀ z, g (toTop.map r z) ∈ Set.range (toTop.map (functor.map U.ι))) :
    Subcomplex.range (r ≫ A.approximation) ≤ U := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  let y := r.app _ x
  let z := A.chart y (.single 0)
  obtain ⟨p, hp⟩ := mem (realizationPoint x (.single 0))
  rw [realizationPoint_naturality] at hp
  have h : toTop.map (functor.map U.ι) p = z.val := hp
  have hpos : p ∈ positiveLabelIntersection (U : SSet) (A.label y).labels :=
    (mem_positiveLabelIntersection_map U.ι p).mp (h.symm ▸ z.prop)
  have e := selectSimplex_naturality U.ι rfl ⟨p, hpos⟩ z h
  change selectSimplex (A.label y) z ∈ U.obj (op ⦋m⦌)
  exact e ▸ (selectSimplex (A.label y) ⟨p, hpos⟩).prop

end PositiveLabels
end
end RealizedGrid
end HigherToposTheory
