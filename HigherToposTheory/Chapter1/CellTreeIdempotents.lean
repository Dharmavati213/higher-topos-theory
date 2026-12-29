module

public import HigherToposTheory.Chapter1.CellTreePairDescent
public import HigherToposTheory.Chapter1.LowerSubtreeUnion
public import HigherToposTheory.Chapter1.SplitIdempotentColimits
public import HigherToposTheory.Chapter3.SourceWeakSaturation

/-!
# Transfinite exhaustion by compatible idempotents

The construction in [HTT Proposition A.1.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=826)
uses the colimits of lower subtrees in the undercategory of the original root.
At a strict prefix we take the union and descend the preceding idempotents
along its colimit legs. A small lower support then extends this union by the
actual intersection pushout.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {A : Type w} [PartialOrder A] {D : Type u} [Category.{v} D]
  [HasColimitsOfSize.{w,w} D] {F : A ⥤ D}

/-- An idempotent on a lower-subtree colimit compatible with the total idempotent. -/
structure IdempotentStage (F : A ⥤ D)
    (e : colimit (restrict F Set.univ) ⟶ colimit (restrict F Set.univ)) where
  vertices : LowerSet A
  endo : colimit (restrict F (vertices : Set A)) ⟶ colimit (restrict F (vertices : Set A))
  idem : endo ≫ endo = endo
  total : endo ≫ inclusion F (Set.subset_univ (vertices : Set A)) =
    inclusion F (Set.subset_univ (vertices : Set A)) ≫ e

namespace IdempotentStage

variable {e : colimit (restrict F Set.univ) ⟶ colimit (restrict F Set.univ)}

/-- Compatibility along the canonical inclusion of the lower sets. -/
structure Extends (B C : IdempotentStage F e) : Prop where
  subset : (B.vertices : Set A) ⊆ C.vertices
  comm : B.endo ≫ inclusion F subset = inclusion F subset ≫ C.endo

theorem Extends.refl (B : IdempotentStage F e) : B.Extends B :=
  ⟨Set.Subset.rfl, by simp⟩

theorem Extends.trans {B C E : IdempotentStage F e} (h : B.Extends C) (k : C.Extends E) :
    B.Extends E := by
  refine ⟨h.subset.trans k.subset, ?_⟩
  rw [← inclusion_comp F h.subset k.subset, ← Category.assoc, h.comm,
    Category.assoc, k.comm, ← Category.assoc]

section Directed

variable {J : Type w} [PartialOrder J] (B : J → IdempotentStage F e)
  (hB : ∀ ⦃i j⦄, i ≤ j → (B i).Extends (B j))

/-- The diagram of actual lower-subtree colimits. -/
noncomputable abbrev diagram : J ⥤ D :=
  stageDiagram F (fun j ↦ ((B j).vertices : Set A)) (fun _ _ h ↦ (hB h).subset)

/-- The compatible stage idempotents on this diagram. -/
@[expose] noncomputable def naturalIdempotent : diagram B hB ⟶ diagram B hB where
  app j := (B j).endo
  naturality _ _ f := (hB (leOfHom f)).comm.symm

theorem naturalIdempotent_idem : naturalIdempotent B hB ≫ naturalIdempotent B hB =
    naturalIdempotent B hB := by
  ext j
  exact (B j).idem

/-- The union at a limit, with its idempotent induced on the specified colimit.
The same description includes the empty strict prefix. -/
noncomputable def union [IsDirectedOrder J] : IdempotentStage F e := by
  let c := isColimit_stageUnionCocone F (fun j ↦ ((B j).vertices : Set A))
    (fun _ _ h ↦ (hB h).subset)
  let t := SplitIdempotentColimits.colimitEndomorphism c (naturalIdempotent B hB)
  refine
    { vertices := ⟨⋃ j, (B j).vertices, isLowerSet_iUnion fun j ↦ (B j).vertices.lower'⟩
      endo := t
      idem := SplitIdempotentColimits.colimitEndomorphism_idempotent c _
        (naturalIdempotent_idem B hB)
      total := ?_ }
  apply c.hom_ext
  intro j
  have ht := SplitIdempotentColimits.ι_colimitEndomorphism c (naturalIdempotent B hB) j
  change inclusion F (Set.subset_iUnion (fun j ↦ ((B j).vertices : Set A)) j) ≫ t =
    (B j).endo ≫ inclusion F (Set.subset_iUnion (fun j ↦ ((B j).vertices : Set A)) j) at ht
  let h := Set.subset_iUnion (fun j ↦ ((B j).vertices : Set A)) j
  change inclusion F h ≫ t ≫ inclusion F _ = inclusion F h ≫ inclusion F _ ≫ e
  rw [reassoc_of% ht, inclusion_comp_assoc, inclusion_comp]
  exact (B j).total

/-- Each preceding idempotent agrees with the limit idempotent on its actual leg. -/
theorem extends_union [IsDirectedOrder J] (j : J) : (B j).Extends (union B hB) := by
  let stages := fun k ↦ ((B k).vertices : Set A)
  let h := Set.subset_iUnion stages j
  refine ⟨show ((B j).vertices : Set A) ⊆ (union B hB).vertices from h, ?_⟩
  exact (SplitIdempotentColimits.ι_colimitEndomorphism
    (isColimit_stageUnionCocone F stages (fun _ _ h ↦ (hB h).subset))
    (naturalIdempotent B hB) j).symm

end Directed

section Exhaustion

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C] [LocallySmall.{w} C]
  [WellFoundedLT A] {S : MorphismProperty C} {X : C} {T : CellTree S X A}
  {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {e : colimit (restrict T.diagram Set.univ) ⟶ colimit (restrict T.diagram Set.univ)}
  (hT : T.IsKappaGood κ) (hκ : Cardinal.aleph0 < κ) (he : e ≫ e = e)

include hT hκ he in
private theorem smallExtension (B : IdempotentStage T.diagram e) (a : A) :
    ∃ E : IdempotentStage T.diagram e, B.Extends E ∧ a ∈ E.vertices ∧
      HasCardinalLT (↥((E.vertices : Set A) \ (B.vertices : Set A))) κ := by
  obtain ⟨V, hV, ha, hc, p, q, _, hqV, hpB, hpV, hq⟩ :=
    CellTree.IsKappaGood.exists_idempotent_pair_descent hT hκ B.vertices
      (show HasCardinalLT ({a} : Set A) κ by
        rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans hκ) B.idem he B.total
  let m := amalgamateLowerUnion T.diagram B.vertices.lower' hV hpB.symm hpV.symm
  refine ⟨⟨⟨(B.vertices : Set A) ∪ V, B.vertices.lower'.union hV⟩, m,
    amalgamateLowerUnion_idempotent _ _ _ _ _ B.idem hqV,
    amalgamateLowerUnion_inclusion _ _ _ _ _ _ _ e B.total hq⟩,
    ⟨Set.subset_union_left, (inclusion_left_amalgamateLowerUnion _ _ _ _ _).symm⟩,
    Or.inr (ha (Set.mem_singleton a)), ?_⟩
  exact hc.of_injective (Set.inclusion (by
    intro x hx
    exact hx.1.resolve_left hx.2)) (Set.inclusion_injective _)

private instance : WellFoundedLT (WellOrderExtension A) :=
  WellFounded.wellOrderExtension.wellFounded_lt (fun a b : A ↦ a < b)

private def ValidHistory (i : WellOrderExtension A)
    (B : ∀ j : WellOrderExtension A, j < i → IdempotentStage T.diagram e) : Prop :=
  ∀ (j k : Set.Iio i), j ≤ k → (B j.val j.property).Extends (B k.val k.property)

private noncomputable def next (i : WellOrderExtension A)
    (B : ∀ j : WellOrderExtension A, j < i → IdempotentStage T.diagram e) (hB : ValidHistory i B) :
    IdempotentStage T.diagram e := by
  classical
  let P := union (fun j : Set.Iio i ↦ B j.val j.property) (fun _ _ h ↦ hB _ _ h)
  exact if hi : toWellOrderExtension.symm i ∈ P.vertices then P
    else (smallExtension hT hκ he P (toWellOrderExtension.symm i)).choose

private theorem next_spec (i : WellOrderExtension A)
    (B : ∀ j : WellOrderExtension A, j < i → IdempotentStage T.diagram e) (hB : ValidHistory i B) :
    let P := union (fun j : Set.Iio i ↦ B j.val j.property) (fun _ _ h ↦ hB _ _ h)
    P.Extends (next hT hκ he i B hB) ∧
      toWellOrderExtension.symm i ∈ (next hT hκ he i B hB).vertices ∧
      HasCardinalLT (↥(((next hT hκ he i B hB).vertices : Set A) \ (P.vertices : Set A))) κ := by
  classical
  dsimp only [next]
  split_ifs with h
  · refine ⟨Extends.refl _, h, ?_⟩
    rw [Set.sdiff_self, hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_eq_zero (α := ↥(∅ : Set A))]
    exact Cardinal.aleph0_pos.trans hκ
  · exact (smallExtension hT hκ he _ _).choose_spec

private noncomputable def run (i : WellOrderExtension A) : IdempotentStage T.diagram e := by
  classical
  exact wellFounded_lt.fix (fun j previous ↦
    if h : ValidHistory j previous then next hT hκ he j previous h
    else ⟨⊥, 𝟙 _, by simp, by
      apply colimit.hom_ext
      intro a
      exact a.property.elim⟩) i

private theorem run_eq (i : WellOrderExtension A) (h : ValidHistory i (fun j _ ↦ run hT hκ he j)) :
    run hT hκ he i = next hT hκ he i (fun j _ ↦ run hT hκ he j) h := by
  classical
  unfold run
  rw [WellFounded.fix_eq]
  exact dite_eq_left h

private theorem run_extends (i : WellOrderExtension A) :
    ∀ j < i, (run hT hκ he j).Extends (run hT hκ he i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h : ValidHistory i (fun j _ ↦ run hT hκ he j) := by
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · exact ih k.val k.property j.val hlt
      · exact Extends.refl _
    intro j hj
    rw [run_eq hT hκ he i h]
    exact (extends_union (fun j : Set.Iio i ↦ run hT hκ he j.val)
      (fun _ _ h' ↦ h _ _ h') ⟨j, hj⟩).trans (next_spec hT hκ he i _ h).1

private theorem run_valid (i : WellOrderExtension A) : ValidHistory i (fun j _ ↦ run hT hκ he j) := by
  intro j k hjk
  rcases lt_or_eq_of_le hjk with hlt | rfl
  · exact run_extends hT hκ he k.val j.val hlt
  · exact Extends.refl _

/-- The actual transfinite family of lower-subtree idempotents, with its
small strict increments and its exhaustion of the original vertices. -/
structure Exhaustion (T : CellTree S X A) (κ : Cardinal.{w})
    (e : colimit (restrict T.diagram Set.univ) ⟶ colimit (restrict T.diagram Set.univ)) where
  Index : Type w
  [order : LinearOrder Index]
  [wellFounded : WellFoundedLT Index]
  stage : Index → IdempotentStage T.diagram e
  compatible : ∀ ⦃i j⦄, i ≤ j → (stage i).Extends (stage j)
  cover (a : A) : ∃ i, a ∈ (stage i).vertices
  small (i : Index) :
    HasCardinalLT (↥(((stage i).vertices : Set A) \ ⋃ j : Set.Iio i, ((stage j.val).vertices : Set A))) κ
  increases (i : Index) :
    (((stage i).vertices : Set A) \ ⋃ j : Set.Iio i, ((stage j.val).vertices : Set A)).Nonempty

attribute [instance] Exhaustion.order Exhaustion.wellFounded

/-- Construct the family using a well-order on the original vertices. A vertex
already covered contributes no index to the final exhaustion. -/
noncomputable def exhaustion (hT : T.IsKappaGood κ) (hκ : Cardinal.aleph0 < κ)
    (he : e ≫ e = e) : Exhaustion T κ e := by
  let B := run hT hκ he
  let prior (i : WellOrderExtension A) : Set A :=
    ⋃ j : Set.Iio i, ((B j.val).vertices : Set A)
  let Active := {i : WellOrderExtension A // (((B i).vertices : Set A) \ prior i).Nonempty}
  have cover (a : A) : ∃ i, a ∈ (B i).vertices := by
    let i : WellOrderExtension A := toWellOrderExtension a
    let h := run_valid hT hκ he i
    refine ⟨i, ?_⟩
    change a ∈ (run hT hκ he i).vertices
    rw [run_eq hT hκ he i h]
    simpa [i] using (next_spec hT hκ he i _ h).2.1
  have first (a : A) : ∃ k : Active, a ∈ (B k.val).vertices ∧
      ∀ j, a ∈ (B j).vertices → k.val ≤ j := by
    let W := {j : WellOrderExtension A | a ∈ (B j).vertices}
    have hn : W.Nonempty := cover a
    let k := WellFoundedLT.min W hn
    have hk : a ∈ (B k).vertices := wellFounded_lt.min_mem W hn
    have hmin (j) (hj : a ∈ (B j).vertices) : k ≤ j := WellFoundedLT.min_le (s := W) hj
    have hkp : a ∉ prior k := by
      intro ha
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      exact (not_lt_of_ge (hmin j.val hj)) j.property
    exact ⟨⟨k, ⟨a, hk, hkp⟩⟩, hk, hmin⟩
  have prior_eq (i : Active) : prior i.val =
      ⋃ j : Set.Iio i, ((B j.val.val).vertices : Set A) := by
    ext a
    constructor
    · intro ha
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      obtain ⟨k, hk, hmin⟩ := first a
      exact Set.mem_iUnion.mpr ⟨⟨k, lt_of_le_of_lt (hmin j.val hj) j.property⟩, hk⟩
    · intro ha
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨⟨j.val.val, j.property⟩, hj⟩
  refine
    { Index := Active
      order := inferInstance
      wellFounded := inferInstance
      stage := fun i ↦ B i.val
      compatible := ?_
      cover := fun a ↦ let ⟨i, hi, _⟩ := first a; ⟨i, hi⟩
      small := ?_
      increases := fun i ↦ prior_eq i ▸ i.property }
  · intro i j h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact run_extends hT hκ he _ _ hlt
    · exact Extends.refl _
  · intro i
    rw [← prior_eq i]
    let h := run_valid hT hκ he i.val
    have hs := (next_spec hT hκ he i.val _ h).2.2
    change HasCardinalLT (↥(((run hT hκ he i.val).vertices : Set A) \ prior i.val)) κ
    rw [run_eq hT hκ he i.val h]
    exact hs

end Exhaustion
end IdempotentStage

end HigherToposTheory.CellTree

namespace HigherToposTheory.CellTree.IdempotentStage.Exhaustion

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
  {T : CellTree S X A} {κ : Cardinal.{w}}
  {e : colimit (restrict T.diagram Set.univ) ⟶ colimit (restrict T.diagram Set.univ)}
  (E : Exhaustion T κ e)

/-- The stages strictly before the given index, as a lower subset of the original tree. -/
abbrev before (i : E.Index) : Set A :=
  ⋃ j : Set.Iio i, ((E.stage j.val).vertices : Set A)

theorem before_lower (i : E.Index) : IsLowerSet (E.before i) :=
  isLowerSet_iUnion fun j : Set.Iio i ↦ (E.stage j.val).vertices.lower'

theorem before_subset (i : E.Index) : E.before i ⊆ (E.stage i).vertices := by
  intro a ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
  exact (E.compatible j.property.le).subset hj

/-- The colimit of the original stages is the total restricted colimit with
the actual inclusion of each lower subtree as its leg. -/
noncomputable def totalIsColimit :
    IsColimit (stageCocone T.diagram (fun i ↦ ((E.stage i).vertices : Set A))
      (fun _ _ h ↦ (E.compatible h).subset) (fun _ ↦ Set.subset_univ _)) :=
  isColimit_stageCocone T.diagram _ _ _ (fun a ↦ E.cover a.val)

/-- The induced total idempotent is the prescribed one, as seen on each
original cocone leg. -/
theorem totalEndomorphism :
    SplitIdempotentColimits.colimitEndomorphism E.totalIsColimit
      (naturalIdempotent E.stage E.compatible) = e := by
  apply E.totalIsColimit.hom_ext
  intro j
  rw [SplitIdempotentColimits.ι_colimitEndomorphism]
  exact (E.stage j).total

/-- The actual strict-prefix colimit of the stage diagram. -/
noncomputable abbrev prefixCocone (i : E.Index) :
    Cocone (earlierStages (diagram E.stage E.compatible) i) :=
  stageCocone T.diagram (fun j : Set.Iio i ↦ ((E.stage j.val).vertices : Set A))
    (fun _ _ h ↦ (E.compatible h).subset) (Set.subset_iUnion _)

/-- The strict-prefix union gives the universal cocone, also at the first stage. -/
noncomputable def prefixIsColimit (i : E.Index) : IsColimit (E.prefixCocone i) :=
  isColimit_stageUnionCocone T.diagram (fun j : Set.Iio i ↦ ((E.stage j.val).vertices : Set A))
    (fun _ _ h ↦ (E.compatible h).subset)

/-- The index legs from the strict prefix into its vertex. -/
@[expose] noncomputable def prefixIndexCocone (i : E.Index) :
    Cocone (show Set.Iio i ⥤ E.Index from
      (show Monotone ((↑) : Set.Iio i → E.Index) from fun _ _ h ↦ h).functor) where
  pt := i
  ι := { app := fun j ↦ homOfLE j.property.le }

/-- The original comparison is the canonical inclusion of the prefix union. -/
theorem prefixComparison (i : E.Index) :
    (E.prefixIsColimit i).desc ((diagram E.stage E.compatible).mapCocone (E.prefixIndexCocone i)) =
      inclusion T.diagram (E.before_subset i) := by
  apply (E.prefixIsColimit i).hom_ext
  intro j
  rw [(E.prefixIsColimit i).fac]
  change inclusion T.diagram (E.compatible j.property.le).subset =
    inclusion T.diagram (Set.subset_iUnion (fun j : Set.Iio i ↦
      ((E.stage j.val).vertices : Set A)) j) ≫
    inclusion T.diagram (E.before_subset i)
  rw [inclusion_comp]

end HigherToposTheory.CellTree.IdempotentStage.Exhaustion

namespace HigherToposTheory.CellTree.IdempotentStage.Exhaustion

open SplitIdempotentColimits

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
  {T : CellTree S X A} {κ : Cardinal.{w}}
  {e : colimit (restrict T.diagram Set.univ) ⟶ colimit (restrict T.diagram Set.univ)}
  (E : Exhaustion T κ e)

private theorem idempotentComplete_of_hasCoequalizers (D : Type*) [Category* D]
    [HasCoequalizers D] : IsIdempotentComplete D := by
  constructor
  intro Y f hf
  let p := coequalizer.π (𝟙 Y) f
  let i : coequalizer (𝟙 Y) f ⟶ Y :=
    coequalizer.desc f (by simpa only [Category.id_comp] using hf.symm)
  have hpi : p ≫ i = f := coequalizer.π_desc _ _
  refine ⟨_, i, p, ?_, hpi⟩
  apply (cancel_epi p).mp
  rw [← Category.assoc, hpi, Category.comp_id]
  exact (coequalizer.condition (𝟙 Y) f).symm.trans (Category.id_comp p)

/-- The split diagram and its sections and retractions on the original
diagram of lower-subtree colimits. -/
structure Splitting where
  diagram : E.Index ⥤ Under X
  retract : Retract diagram (IdempotentStage.diagram E.stage E.compatible)
  splits : retract.r ≫ retract.i = naturalIdempotent E.stage E.compatible

/-- Split the compatible natural idempotent using coequalizers in the undercategory. -/
noncomputable def splitting : E.Splitting := by
  let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize.{w,w} C
  let : IsIdempotentComplete (Under X) := idempotentComplete_of_hasCoequalizers _
  have h := exists_diagram_retract (naturalIdempotent E.stage E.compatible)
    (naturalIdempotent_idem E.stage E.compatible)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

namespace Splitting

variable {E} (d : E.Splitting)

/-- The split total cocone has the already given image of the total idempotent
as its point. -/
noncomputable abbrev splitTotalCocone {Y : Under X}
    (t : Retract Y (colimit (restrict T.diagram Set.univ))) : Cocone d.diagram :=
  splitCocone (stageCocone T.diagram (fun i ↦ ((E.stage i).vertices : Set A))
    (fun _ _ h ↦ (E.compatible h).subset) (fun _ ↦ Set.subset_univ _)) d.retract t

/-- The given total retract has the colimit universal property, with the
legs given by section, original inclusion, and terminal retraction. -/
noncomputable def splitTotalIsColimit {Y : Under X}
    (t : Retract Y (colimit (restrict T.diagram Set.univ))) (ht : t.r ≫ t.i = e) :
    IsColimit (d.splitTotalCocone t) :=
  isColimit_splitCocone E.totalIsColimit d.retract t (by rw [d.splits, E.totalEndomorphism, ht])

/-- Descend from the given image by its section and the original colimit
universal map, precomposing the test legs by the stage retractions. -/
theorem splitTotalDesc {Y : Under X}
    (t : Retract Y (colimit (restrict T.diagram Set.univ))) (ht : t.r ≫ t.i = e)
    (s : Cocone d.diagram) :
    (d.splitTotalIsColimit t ht).desc s =
      t.i ≫ E.totalIsColimit.desc ((Cocone.precompose d.retract.r).obj s) := by
  unfold splitTotalIsColimit
  rfl

@[reassoc]
theorem splitTotalLeg {Y : Under X}
    (t : Retract Y (colimit (restrict T.diagram Set.univ))) (j : E.Index) :
    (d.splitTotalCocone t).ι.app j =
      d.retract.i.app j ≫ inclusion T.diagram (Set.subset_univ ((E.stage j).vertices : Set A)) ≫
        t.r :=
  splitCocone_ι_app _ _ _ _

noncomputable abbrev prefixRetract (i : E.Index) :=
  d.retract.map ((Functor.whiskeringLeft (Set.Iio i) (E.Index) (Under X)).obj
    (show Set.Iio i ⥤ E.Index from
      (show Monotone ((↑) : Set.Iio i → E.Index) from fun _ _ h ↦ h).functor))

/-- The splitting on the specified prefix colimit. -/
noncomputable def splitPrefix (i : E.Index) :
    Σ Y : Under X, {t : Retract Y (E.prefixCocone i).pt //
      t.r ≫ t.i = colimitEndomorphism (E.prefixIsColimit i)
        ((d.prefixRetract i).r ≫ (d.prefixRetract i).i)} := by
  let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize.{w,w} C
  let : IsIdempotentComplete (Under X) := idempotentComplete_of_hasCoequalizers _
  let f := (d.prefixRetract i).r ≫ (d.prefixRetract i).i
  have hf : f ≫ f = f := by
    change ((d.prefixRetract i).r ≫ (d.prefixRetract i).i) ≫
      (d.prefixRetract i).r ≫ (d.prefixRetract i).i = _
    rw [Category.assoc, ← Category.assoc (d.prefixRetract i).i,
      (d.prefixRetract i).retract, Category.id_comp]
  have h := IsIdempotentComplete.idempotents_split _ (colimitEndomorphism (E.prefixIsColimit i) f)
    (colimitEndomorphism_idempotent _ f hf)
  exact ⟨h.choose, ⟨⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1⟩, h.choose_spec.choose_spec.choose_spec.2⟩⟩

/-- The colimit cocone on the split strict prefix. -/
noncomputable abbrev splitPrefixCocone (i : E.Index) :
    Cocone (earlierStages d.diagram i) :=
  splitCocone (E.prefixCocone i) (d.prefixRetract i) (d.splitPrefix i).2.val

/-- The universal map for the split strict prefix uses the specified original
prefix cocone and the chosen splitting. -/
noncomputable def splitPrefixIsColimit (i : E.Index) :
    IsColimit (d.splitPrefixCocone i) :=
  isColimit_splitCocone (E.prefixIsColimit i) (d.prefixRetract i) _
    (d.splitPrefix i).2.property

/-- The canonical comparison to the split vertex, along its original
strict-prefix index cocone. -/
@[expose] noncomputable def splitComparison (i : E.Index) :
    (d.splitPrefixCocone i).pt ⟶ d.diagram.obj i :=
  (d.splitPrefixIsColimit i).desc (d.diagram.mapCocone (E.prefixIndexCocone i))

/-- The comparison is the actual prefix inclusion, composed with the section
at the prefix and the retraction at the vertex. -/
theorem splitComparison_eq (i : E.Index) :
    d.splitComparison i = (d.splitPrefix i).2.val.i ≫
      inclusion T.diagram (E.before_subset i) ≫ d.retract.r.app i := by
  rw [← E.prefixComparison i]
  exact SplitIdempotentColimits.splitComparison_eq (E.prefixIsColimit i)
    ((IdempotentStage.diagram E.stage E.compatible).mapCocone (E.prefixIndexCocone i))
    (d.prefixRetract i) _ (d.splitPrefix i).2.property
    (d.diagram.mapCocone (E.prefixIndexCocone i)) (d.retract.app (E.prefixIndexCocone i).pt)
    (mapCocone_split_leg (E.prefixIndexCocone i) d.retract)

/-- The canonical comparison of the split diagram is an arrow retract of the
original lower-subtree inclusion. -/
noncomputable def splitComparisonRetract (i : E.Index) :
    RetractArrow (d.splitComparison i) (inclusion T.diagram (E.before_subset i)) := by
  rw [← E.prefixComparison i]
  exact vertexComparisonRetract (E.prefixIndexCocone i) d.retract (E.prefixIsColimit i)
    (d.splitPrefix i).2.val (d.splitPrefix i).2.property

end Splitting

end HigherToposTheory.CellTree.IdempotentStage.Exhaustion
