module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionPositiveSuccessor
public import HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateSuccessor
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma

/-!
# Existence of a pointwise relative left Kan extension

[HTT Definition 4.3.2.2 and Lemma 4.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=300)
(April 2017, printed pp. 271–272 and 282–283) express the extension out of a full
subcategory in terms of relative colimits on the actual comma simplicial sets.
The chosen outside-vertex cones are attached by the suffix filtration. At a positive
nondegenerate index the relative colimit at the first vertex gives the cell lift.
At a degenerate index the previous stage is a categorically equivalent simplicial
subset of the new stage, so the categorical fibration gives the lift.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B D E : SSet.{u}}

variable (P : ObjectProperty B.HomotopyCategory)

/-- The comma simplicial set of the full subcategory on `P` over the vertex `x`. -/
abbrev commaLink (x : B _⦋0⦌) : SSet.{u} :=
  relativeLink (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x)

/-- The comma cone induced by a map on the entire ambient simplicial set. -/
abbrev inducedCommaCone (F : B ⟶ D) (x : B _⦋0⦌) :
    simplicialJoin (commaLink P x) Δ[0] ⟶ D :=
  linkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F

variable (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D) (p : D ⟶ E) (G : B ⟶ E)

/-- A relative comma colimit for the original diagram over the fixed base
map. Both triangles for the cone commute strictly. -/
structure IsRelativeCommaColimit {x : B _⦋0⦌}
    (c : simplicialJoin (commaLink P x) Δ[0] ⟶ D) : Prop where
  prefix_eq : simplicialJoinInl (commaLink P x) Δ[0] ≫ c =
    linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F₀
  base_eq : c ≫ p = inducedCommaCone P G x
  isColimit : IsRelativeColimitDiagram p c

/-- The original diagram admits a relative comma colimit over every ambient vertex. -/
@[expose]
def HasRelativeCommaColimits : Prop :=
  ∀ x : B _⦋0⦌, ∃ c : simplicialJoin (commaLink P x) Δ[0] ⟶ D, IsRelativeCommaColimit P F₀ p G c

/-- **HTT Definition 4.3.2.2.** A strict extension over the base is pointwise
`p`-left Kan when its induced cone is a relative colimit at every vertex. -/
structure IsPointwiseRelativeLeftKanExtension (F : B ⟶ D) : Prop where
  prefix_eq : (fullSubcategory B P).ι ≫ F = F₀
  base_eq : F ≫ p = G
  pointwise : ∀ x : B _⦋0⦌, IsRelativeColimitDiagram p (inducedCommaCone P F x)

variable {P F₀ p G}

/-- A pointwise extension supplies the required relative comma colimit at each vertex. -/
theorem IsPointwiseRelativeLeftKanExtension.hasRelativeCommaColimits {F : B ⟶ D}
    (hF : IsPointwiseRelativeLeftKanExtension P F₀ p G F) : HasRelativeCommaColimits P F₀ p G := by
  intro x
  refine ⟨inducedCommaCone P F x, ?_, ?_, hF.pointwise x⟩
  · rw [inducedCommaCone, ← Category.assoc, linkEvaluation_inl, Category.assoc, hF.prefix_eq]
  · rw [inducedCommaCone, Category.assoc, hF.base_eq]

private theorem SuffixExtensionStage.exists_degenerate_prolongation_for_categoricalFibration
    [B.Quasicategory] {q : OutsideVertexCones P D} (X : SuffixExtensionStage P F₀ p G q)
    (hp : SSet.categoricalFibrations p) (s : OutsideSimplex P)
    (hs : s ∉ X.indices) (hlo : ∀ t : OutsideSimplex P, t.1 < s.1 → t ∈ X.indices)
    (hhi : ∀ t ∈ X.indices, t.1 ≤ s.1) (hdeg : s.2.val ∈ B.degenerate s.1) :
    ∃ f : (suffixStage P (insert s X.indices) : SSet.{u}) ⟶ D,
      suffixStageInclusion P (Set.subset_insert s X.indices) ≫ f = X.diagram ∧
      f ≫ p = (suffixStage P (insert s X.indices)).ι ≫ G := by
  let j := suffixStageInclusion P (Set.subset_insert s X.indices)
  let H := (suffixStage P (insert s X.indices)).ι ≫ G
  have sq : CommSq X.diagram j p H := ⟨by
    rw [X.base_eq]
    exact (SSet.Subcomplex.homOfLE_ι_assoc (suffixStage_mono P (Set.subset_insert s X.indices)) G).symm⟩
  let : HasLiftingProperty j p := hp j ⟨inferInstance,
    categoricalEquivalences_suffixStage_insert_of_degenerate P s hlo hhi hs hdeg⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **HTT Remark 4.3.2.3.** At an included vertex the induced comma cone is automatically
a relative colimit. Its restriction to the right-anodyne identity point is a constant cone. -/
theorem isRelativeColimitDiagram_inducedCommaCone_of_included [B.Quasicategory] [E.Quasicategory]
    (F : B ⟶ D) [SSet.InnerFibration p] (x : B _⦋0⦌) (hx : P (vertexAt x 0)) :
    IsRelativeColimitDiagram p (inducedCommaCone P F x) := by
  have hm : x ∈ (fullSubcategory B P).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_iff_forall_vertexAt]
    intro a
    have ha : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.isLt)
    simpa only [ha] using hx
  let y : (fullSubcategory B P : SSet.{u}) _⦋0⦌ := ⟨x, hm⟩
  let i := (fullSubcategory B P).ι
  let σ := includedVertexMap P y
  have hyx : i.app (op ⦋0⦌) y = x := rfl
  have hvertex : σ = SSet.yonedaEquiv.symm x := by
    change includedVertexMap P y = SSet.yonedaEquiv.symm x
    rw [includedVertexMap_eq_const, hyx, SSet.yonedaEquiv_symm_zero]
  have hi : IsRelativeColimitDiagram p (linkEvaluation i σ ≫ F) := by
    let k := includedVertexCommaIdentityInclusion P y
    have hk := (isRightAnodyne_iff_rightAnodyneExtensions k).1
      (isRightAnodyne_includedVertexCommaIdentityInclusion P y)
    apply isRelativeColimitDiagram_of_rightAnodyne_restrict k hk
    have hc : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation i σ ≫ F =
        (SSet.const (F.app (op ⦋0⦌) x) : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) := by
      change simplicialJoinBifunctor.map
        (includedVertexCommaIdentityInclusion P y ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          linkEvaluation i σ ≫ F = _
      rw [← Category.assoc, includedVertexCommaIdentityInclusion_evaluation, SSet.const_comp, hyx]
    exact hc.symm ▸ isRelativeColimitDiagram_constantPoint p _
  change IsRelativeColimitDiagram p (linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ F)
  exact hvertex ▸ hi

variable (P F₀ p G)

/-- Extend the original diagram over the fixed base while retaining any
specified relative comma colimits at the outside vertices. -/
theorem exists_strictExtension_of_outsideRelativeCommaColimits [B.Quasicategory]
    (hp : SSet.categoricalFibrations p) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (q : OutsideVertexCones P D)
    (hq : ∀ x : OutsideVertex P, IsRelativeCommaColimit P F₀ p G (q x)) :
    ∃ F : B ⟶ D, (fullSubcategory B P).ι ≫ F = F₀ ∧ F ≫ p = G ∧
      ∀ x : OutsideVertex P, inducedCommaCone P F x.val = q x := by
  let : SSet.InnerFibration p :=
    ((SSet.quasicategoryIsofibrations_iff p).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  apply exists_suffixStageExtension P F₀ p G q h
    (fun x ↦ (hq x).prefix_eq) (fun x ↦ (hq x).base_eq)
  intro X s hs hlo hhi hpos
  by_cases hdeg : s.2.val ∈ B.degenerate s.1
  · exact X.exists_degenerate_prolongation_for_categoricalFibration hp s hs hlo hhi hdeg
  · obtain ⟨n, x⟩ := s
    cases n with
    | zero => exact (Nat.not_lt_zero _ hpos).elim
    | succ n =>
      let v := outsideCellFirstVertex P ⟨n + 1, x⟩
      have hnd : x.val ∈ B.nonDegenerate (n + 1) :=
        (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 hdeg
      exact X.exists_positive_nondegenerate_prolongation n x hs hlo hhi hnd
        (hq v).isColimit (hq v).prefix_eq

/-- **HTT Lemma 4.3.2.13.** A strict pointwise relative left Kan extension
along the full inclusion exists if and only if the original diagram has
relative comma colimits over the prescribed base at all vertices. -/
theorem exists_pointwiseRelativeLeftKanExtension_iff [B.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G) :
    (∃ F, IsPointwiseRelativeLeftKanExtension P F₀ p G F) ↔ HasRelativeCommaColimits P F₀ p G := by
  refine ⟨fun ⟨_, hF⟩ ↦ hF.hasRelativeCommaColimits, fun hcolim ↦ ?_⟩
  classical
  let q : OutsideVertexCones P D := fun x ↦ (hcolim x.val).choose
  have hq (x : OutsideVertex P) : IsRelativeCommaColimit P F₀ p G (q x) :=
    (hcolim x.val).choose_spec
  obtain ⟨F, hprefix, hbase, hF⟩ :=
    exists_strictExtension_of_outsideRelativeCommaColimits P F₀ p G hp h q hq
  refine ⟨F, hprefix, hbase, fun x ↦ ?_⟩
  by_cases hx : P (vertexAt x 0)
  · let : SSet.InnerFibration p :=
      ((SSet.quasicategoryIsofibrations_iff p).1
        (SSet.categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
    exact isRelativeColimitDiagram_inducedCommaCone_of_included (p := p) F x hx
  · rw [hF ⟨x, hx⟩]
    exact (hq ⟨x, hx⟩).isColimit

end

end HigherToposTheory.PointwiseKanExtension
