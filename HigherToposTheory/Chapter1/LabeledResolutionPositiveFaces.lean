module

public import HigherToposTheory.Chapter1.LabeledResolutionPositiveSupport

/-!
# Actual simplex faces on positive label intersections

Each finite nonempty collection of positive labels determines an actual
face of the underlying simplex in the labeled resolution. The face varies
continuously into the discrete set of simplices and restricts along smaller
label collections. This is the simplex data used in relative approximation
for the geometric comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Opposite SSet Convexity
open scoped Simplicial

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

/-- The standard ordinal of a finite nonempty set of labels. -/
abbrev labelOrdinal (S : Finset ℕ) : SimplexCategory := ⦋S.card - 1⦌

private def orderedLabels (S : Finset ℕ) (hS : S.Nonempty) :
    Fin ((labelOrdinal S).len + 1) ≃o S :=
  S.orderIsoOfFin (by
    have h := Finset.card_pos.mpr hS
    change S.card = S.card - 1 + 1
    omega)

/-- Include a finite nonempty subset into a larger label set, in increasing order. -/
def labelSubsetMap {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T) :
    labelOrdinal S ⟶ labelOrdinal T :=
  let e := orderedLabels S hS
  let f := orderedLabels T (hS.mono hST)
  SimplexCategory.Hom.mk ⟨fun i => f.symm ⟨e i, hST (e i).prop⟩,
    fun _ _ h => f.symm.monotone (e.monotone h)⟩

private theorem orderedLabels_subsetMap {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T)
    (i : Fin ((labelOrdinal S).len + 1)) :
    (orderedLabels T (hS.mono hST) ((labelSubsetMap hS hST).toOrderHom i)).val =
      (orderedLabels S hS i).val := by
  change ((orderedLabels T (hS.mono hST)) ((orderedLabels T (hS.mono hST)).symm ⟨_, _⟩)).val = _
  rw [OrderIso.apply_symm_apply]

/-- An ordered inclusion of label sets is a simplicial monomorphism. -/
theorem mono_labelSubsetMap {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T) :
    Mono (labelSubsetMap hS hST) := by
  rw [SimplexCategory.mono_iff_injective]
  intro i j h
  apply (orderedLabels S hS).injective
  exact Subtype.ext ((orderedLabels_subsetMap hS hST i).symm.trans
    ((congrArg (fun k => (orderedLabels T (hS.mono hST) k).val) h).trans
      (orderedLabels_subsetMap hS hST j)))

/-- The ordered inclusions compose as the corresponding inclusions of label sets. -/
theorem labelSubsetMap_comp {S T U : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T) (hTU : T ⊆ U) :
    labelSubsetMap hS hST ≫ labelSubsetMap (hS.mono hST) hTU = labelSubsetMap hS (hST.trans hTU) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply (orderedLabels U ((hS.mono hST).mono hTU)).injective
  apply Subtype.ext
  change (orderedLabels U ((hS.mono hST).mono hTU)
      ((labelSubsetMap (hS.mono hST) hTU).toOrderHom ((labelSubsetMap hS hST).toOrderHom i))).val = _
  rw [orderedLabels_subsetMap, orderedLabels_subsetMap, orderedLabels_subsetMap]

private theorem labelSubsetMap_imageFace {S : Finset ℕ} (hS : S.Nonempty)
    {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) (hS' : S ⊆ (l.restrict f).labels) :
    labelSubsetMap hS hS' ≫ l.imageFace f =
      labelSubsetMap hS (hS'.trans (l.labels_restrict_subset f)) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply l.ordered.injective
  apply Subtype.ext
  change (l.ordered ((l.imageFace f).toOrderHom ((labelSubsetMap hS hS').toOrderHom i))).val = _
  exact (Labeling.ordered_imageFace l f ((labelSubsetMap hS hS').toOrderHom i)).trans
    ((orderedLabels_subsetMap hS hS' i).trans
      (orderedLabels_subsetMap hS (hS'.trans (l.labels_restrict_subset f)) i).symm)

/-- The locus where every label in a finite set has positive barycentric weight. -/
def positiveLabelIntersection (K : SSet.{u}) (S : Finset ℕ) : Set |functor.obj K| :=
  ⋂ k : S, positiveLabelLocus K k.val

theorem mem_positiveLabelIntersection {K : SSet.{u}} {S : Finset ℕ} {z : |functor.obj K|} :
    z ∈ positiveLabelIntersection K S ↔ ∀ k : S, z ∈ positiveLabelLocus K k.val :=
  Set.mem_iInter

/-- Every finite intersection of positive label loci is open. -/
theorem isOpen_positiveLabelIntersection (K : SSet.{u}) (S : Finset ℕ) :
    IsOpen (positiveLabelIntersection K S) :=
  isOpen_iInter_of_finite fun k => isOpen_positiveLabelLocus K k.val

/-- Every positive label selected on a characteristic simplex occurs in its label vector. -/
theorem labels_subset_of_realizationPoint {K : SSet.{u}} {n : ℕ}
    {x : (functor.obj K) _⦋n⦌} {w : StdSimplex ℝ (Fin (n + 1))} {S : Finset ℕ}
    (h : realizationPoint x w ∈ positiveLabelIntersection K S) : S ⊆ x.1.labels := by
  intro k hk
  have hp := mem_positiveLabelIntersection.mp h ⟨k, hk⟩
  obtain ⟨i, hi, _⟩ := (mem_positiveLabelLocus_realizationPoint x w k).mp hp
  exact (x.1.mem_labels k).mpr ⟨i, hi⟩

/-- Adjoin a point to a space, making the whole space its only open neighborhood. -/
@[instance_reducible]
private def pointAdjoinedTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace (Option X) where
  IsOpen U := (none ∈ U → U = Set.univ) ∧ IsOpen (Option.some ⁻¹' U)
  isOpen_univ := ⟨fun _ => rfl, by rw [Set.preimage_univ]; exact isOpen_univ⟩
  isOpen_inter U V hU hV := ⟨fun h => by rw [hU.1 h.1, hV.1 h.2, Set.inter_self], hU.2.inter hV.2⟩
  isOpen_sUnion Us hUs := by
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨U, hU, h⟩ := Set.mem_sUnion.mp h
      exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨U, hU, ((hUs U hU).1 h).symm ▸ Set.mem_univ x⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hUs U hU).2

private theorem isOpen_some_image {Y : Type u} [TopologicalSpace Y] {U : Set Y} (hU : IsOpen U) :
    @IsOpen (Option Y) (pointAdjoinedTopology Y) (Option.some '' U) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, _, ha⟩
    cases ha
  · rw [Set.preimage_image_eq U (Option.some_injective Y)]
    exact hU

private theorem continuous_get_of_isSome {X : Type*} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Option Y) (hf : @Continuous X (Option Y) _ (pointAdjoinedTopology Y) f)
    (h : ∀ x, (f x).isSome) : Continuous (fun x => (f x).get (h x)) := by
  let : TopologicalSpace (Option Y) := pointAdjoinedTopology Y
  apply continuous_def.mpr
  intro U hU
  have hpre := (isOpen_some_image hU).preimage hf
  convert hpre using 1
  ext x
  change (f x).get (h x) ∈ U ↔ f x ∈ Option.some '' U
  exact ⟨fun hx => ⟨_, hx, Option.some_get (h x)⟩,
    fun ⟨a, ha, he⟩ => Option.some.inj (he.trans (Option.some_get (h x)).symm) ▸ ha⟩

private def FaceTarget (K : SSet.{u}) (S : Finset ℕ) : TopCat.{u} :=
  @TopCat.of (Option (K.obj (op (labelOrdinal S)))) (@pointAdjoinedTopology _ ⊥)

private def chartFace {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) : FaceTarget K S := by
  classical
  exact if h : realizationPoint x w ∈ positiveLabelIntersection K S then
    some (K.map (labelSubsetMap hS (labels_subset_of_realizationPoint h)).op x.2) else none

private theorem chartFace_of_mem {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1)))
    (h : realizationPoint x w ∈ positiveLabelIntersection K S) :
    chartFace hS x w = some (K.map (labelSubsetMap hS (labels_subset_of_realizationPoint h)).op x.2) := by
  unfold chartFace
  exact dite_eq_left h

private theorem chartFace_of_notMem {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1)))
    (h : realizationPoint x w ∉ positiveLabelIntersection K S) : chartFace hS x w = none := by
  unfold chartFace
  exact dite_eq_right h

private theorem continuous_chartFace {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) : Continuous (chartFace hS x) := by
  classical
  rw [continuous_def]
  intro U hU
  have hNone : none ∈ U → U = Set.univ := hU.1
  by_cases hn : none ∈ U
  · rw [hNone hn, Set.preimage_univ]
    exact isOpen_univ
  by_cases hL : S ⊆ x.1.labels
  · by_cases hF : some (K.map (labelSubsetMap hS hL).op x.2) ∈ U
    · have hOpen := (isOpen_positiveLabelIntersection K S).preimage (continuous_realizationPoint x)
      convert hOpen using 1
      ext w
      change chartFace hS x w ∈ U ↔ realizationPoint x w ∈ positiveLabelIntersection K S
      by_cases hw : realizationPoint x w ∈ positiveLabelIntersection K S
      · rw [chartFace_of_mem hS x w hw]
        exact ⟨fun _ => hw, fun _ => hF⟩
      · rw [chartFace_of_notMem hS x w hw]
        exact iff_of_false hn hw
    · have hEmpty : chartFace hS x ⁻¹' U = ∅ := by
        ext w
        change chartFace hS x w ∈ U ↔ False
        by_cases hw : realizationPoint x w ∈ positiveLabelIntersection K S
        · rw [chartFace_of_mem hS x w hw]
          exact iff_false_intro hF
        · rw [chartFace_of_notMem hS x w hw]
          exact iff_false_intro hn
      rw [hEmpty]
      exact isOpen_empty
  · have hEmpty : chartFace hS x ⁻¹' U = ∅ := by
      ext w
      change chartFace hS x w ∈ U ↔ False
      have hw : realizationPoint x w ∉ positiveLabelIntersection K S := fun h =>
        hL (labels_subset_of_realizationPoint h)
      rw [chartFace_of_notMem hS x w hw]
      exact iff_false_intro hn
    rw [hEmpty]
    exact isOpen_empty

private theorem chartFace_map {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (functor.obj K) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    chartFace hS ((functor.obj K).map f.op x) w = chartFace hS x (w.map f.toOrderHom) := by
  by_cases h : realizationPoint ((functor.obj K).map f.op x) w ∈ positiveLabelIntersection K S
  · have h' : realizationPoint x (w.map f.toOrderHom) ∈ positiveLabelIntersection K S :=
      realizationPoint_map f x w ▸ h
    refine Eq.trans (chartFace_of_mem hS _ _ h) (Eq.trans ?_ (chartFace_of_mem hS x _ h').symm)
    have hS' : S ⊆ (x.1.restrict f).labels := labels_subset_of_realizationPoint h
    change some (K.map (labelSubsetMap hS hS').op (K.map (x.1.imageFace f).op x.2)) = _
    apply congrArg some
    exact (K.map_comp_apply (x.1.imageFace f).op (labelSubsetMap hS hS').op x.2).symm.trans
      (congrArg (fun g : labelOrdinal S ⟶ x.1.shape => K.map g.op x.2)
        (labelSubsetMap_imageFace hS x.1 f hS'))
  · have h' : realizationPoint x (w.map f.toOrderHom) ∉ positiveLabelIntersection K S :=
      realizationPoint_map f x w ▸ h
    exact (chartFace_of_notMem hS _ _ h).trans (chartFace_of_notMem hS x _ h').symm

private def singularFaceRecord (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    functor.obj K ⟶ TopCat.toSSet.obj (FaceTarget K S) where
  app m := ↾fun x => (TopCat.toSSetObjEquiv _ m).symm ⟨chartFace hS x, continuous_chartFace hS x⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro w
    change TopCat.toSSetObjEquiv _ n ((TopCat.toSSetObjEquiv _ n).symm
      ⟨chartFace hS ((functor.obj K).map f x), continuous_chartFace hS _⟩) w =
      TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj (FaceTarget K S)).map f
        ((TopCat.toSSetObjEquiv _ m).symm ⟨chartFace hS x, continuous_chartFace hS x⟩)) w
    have h := TopCat.toSSetObjEquiv_naturality_apply (X := FaceTarget K S) f.unop
      ((TopCat.toSSetObjEquiv _ m).symm ⟨chartFace hS x, continuous_chartFace hS x⟩) w
    change TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj (FaceTarget K S)).map f
      ((TopCat.toSSetObjEquiv _ m).symm ⟨chartFace hS x, continuous_chartFace hS x⟩)) w = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [Equiv.apply_symm_apply, h]
    exact chartFace_map hS f.unop x w

private def realizedFaceRecord (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    |functor.obj K| ⟶ FaceTarget K S :=
  (sSetTopAdj.homEquiv _ _).symm (singularFaceRecord K hS)

private theorem realizedFaceRecord_realizationPoint {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    realizedFaceRecord K hS (realizationPoint x w) = chartFace hS x w := by
  rw [realizationPoint_homEquiv_apply, realizedFaceRecord, Equiv.apply_symm_apply]
  change TopCat.toSSetObjEquiv (FaceTarget K S) (op ⦋n⦌)
    ((TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm ⟨chartFace hS x, continuous_chartFace hS x⟩) w = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem realizedFaceRecord_isSome {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    (z : positiveLabelIntersection K S) : (realizedFaceRecord K hS z.val : Option _).isSome := by
  obtain ⟨n, x, w, h⟩ := exists_realizationPoint z.val
  have h' : realizationPoint x w ∈ positiveLabelIntersection K S := h.symm ▸ z.prop
  rw [← h, realizedFaceRecord_realizationPoint, chartFace_of_mem hS x w h']
  rfl

private def positiveFaceValue (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty)
    (z : positiveLabelIntersection K S) : K.obj (op (labelOrdinal S)) :=
  (realizedFaceRecord K hS z.val : Option _).get (realizedFaceRecord_isSome hS z)

private theorem some_positiveFaceValue {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    (z : positiveLabelIntersection K S) : some (positiveFaceValue K hS z) = realizedFaceRecord K hS z.val :=
  Option.some_get (realizedFaceRecord_isSome hS z)

/-- On a positive label intersection the recorded face is an actual simplex
of the underlying simplicial set, with the discrete topology. -/
def positiveFaceRecord (K : SSet.{u}) {S : Finset ℕ} (hS : S.Nonempty) :
    C(positiveLabelIntersection K S, TopCat.discrete.obj (K.obj (op (labelOrdinal S)))) where
  toFun := positiveFaceValue K hS
  continuous_toFun :=
    @continuous_get_of_isSome _ _ _ ⊥ (fun z : positiveLabelIntersection K S => realizedFaceRecord K hS z.val)
      ((realizedFaceRecord K hS).hom.continuous.comp continuous_subtype_val) (realizedFaceRecord_isSome hS)

/-- The actual simplex record on a characteristic simplex is its face on
the ordered set of the specified labels. -/
theorem positiveFaceRecord_realizationPoint {K : SSet.{u}} {S : Finset ℕ} (hS : S.Nonempty)
    {n : ℕ} (x : (functor.obj K) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1)))
    (h : realizationPoint x w ∈ positiveLabelIntersection K S) :
    positiveFaceRecord K hS ⟨realizationPoint x w, h⟩ =
      K.map (labelSubsetMap hS (labels_subset_of_realizationPoint h)).op x.2 := by
  apply Option.some.inj
  exact ((some_positiveFaceValue hS ⟨realizationPoint x w, h⟩).trans
    (realizedFaceRecord_realizationPoint hS x w)).trans (chartFace_of_mem hS x w h)

/-- Requiring positivity at more labels gives a smaller open locus. -/
theorem positiveLabelIntersection_antitone (K : SSet.{u}) :
    Antitone (positiveLabelIntersection K) := by
  intro S T hST z hz
  exact mem_positiveLabelIntersection.mpr fun k => mem_positiveLabelIntersection.mp hz ⟨k.val, hST k.prop⟩

/-- Restricting a record to a smaller label set gives the record for that set. -/
theorem positiveFaceRecord_subset {K : SSet.{u}} {S T : Finset ℕ} (hS : S.Nonempty) (hST : S ⊆ T)
    (z : positiveLabelIntersection K T) :
    positiveFaceRecord K hS ⟨z.val, positiveLabelIntersection_antitone K hST z.prop⟩ =
      K.map (labelSubsetMap hS hST).op (positiveFaceRecord K (hS.mono hST) z) := by
  obtain ⟨a, ha⟩ := z
  obtain ⟨n, x, w, rfl⟩ := exists_realizationPoint a
  rw [positiveFaceRecord_realizationPoint, positiveFaceRecord_realizationPoint]
  have hT : T ⊆ x.1.labels := labels_subset_of_realizationPoint ha
  exact (congrArg (fun f : labelOrdinal S ⟶ x.1.shape => K.map f.op x.2)
    (labelSubsetMap_comp hS hST hT).symm).trans
      (K.map_comp_apply (labelSubsetMap (hS.mono hST) hT).op (labelSubsetMap hS hST).op x.2)

end

end HigherToposTheory.LabeledSimplicialResolution
