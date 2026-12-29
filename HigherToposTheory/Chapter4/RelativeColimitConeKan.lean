/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
See LICENSES/lean-formalizations-Apache-2.0.txt.
The join comparison uses the interval-coordinate lemmas in
`LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean` at the
pinned shared revision `add9228c0df77a23adcc9653d123929c556bdde1`.
-/
module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
public import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Relative colimit cones as pointwise Kan extensions

[HTT Example 4.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=290)
identifies a relative colimit with the pointwise left Kan extension along
the inclusion of the base in its right cone. The base is the full subcategory
on the vertices in the left block, and the comma object at the cone point is
the original diagram, with the original cone as its joined evaluation.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open LeanFormalizations.Quasicategories
  (color color_ext endpoint inl_color pure_left pure_right
    stdSimplex_hom_ext_on_vertices)

local notation "Cone(" K ")" => simplicialJoin K Δ[0]
local notation "baseι(" K ")" => simplicialJoinInl K Δ[0]
local notation "apexι(" K ")" => simplicialJoinInr K Δ[0]
local notation "apex(" K ")" => SSet.yonedaEquiv (apexι(K))

/-- The objects of the original diagram inside its actual right cone. -/
@[expose] def rightConeBaseObjects (K : SSet.{u}) : ObjectProperty (Cone(K)).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range ((baseι(K)).app (op ⦋0⦌))

private theorem rightConeBase_color (K : SSet.{u}) :
    (fullSubcategory (Cone(K)) (rightConeBaseObjects K)).ι ≫ color K (Δ[0] : SSet.{u}) =
      endpoint _ 0 := by
  apply stdSimplex_hom_ext_on_vertices
  intro z
  obtain ⟨x, hx⟩ := (mem_fullSubcategory_obj_zero (rightConeBaseObjects K) z.val).1 z.property
  change (baseι(K)).app (op ⦋0⦌) x = z.val at hx
  change (color K (Δ[0] : SSet.{u})).app (op ⦋0⦌) z.val = _
  rw [← hx]
  exact congrArg (fun f : K ⟶ Δ[1] ↦ f.app (op ⦋0⦌) x) (inl_color K (Δ[0] : SSet.{u}))

/-- The actual diagram inclusion identifies the base with its full subcategory in the right cone. -/
def rightConeBaseIso (K : SSet.{u}) :
    K ≅ (fullSubcategory (Cone(K)) (rightConeBaseObjects K) : SSet.{u}) := by
  let F := fullSubcategory (Cone(K)) (rightConeBaseObjects K)
  have h : Subcomplex.range (baseι(K)) ≤ F :=
    range_le_fullSubcategory_of_vertices (rightConeBaseObjects K) (baseι(K)) fun x ↦ ⟨x, rfl⟩
  let i := Subcomplex.lift (baseι(K)) h
  have hi : i ≫ F.ι = baseι(K) := Subcomplex.lift_ι _ _
  let j := (pure_left F.ι (rightConeBase_color K)).choose
  have hj : F.ι = j ≫ baseι(K) := (pure_left F.ι (rightConeBase_color K)).choose_spec
  let : Mono (baseι(K)) := LeanFormalizations.Quasicategories.mono_inl _ _
  refine ⟨i, j, (cancel_mono (baseι(K))).1 ?_, (cancel_mono F.ι).1 ?_⟩
  · rw [Category.assoc, ← hj, hi, Category.id_comp]
  · rw [Category.assoc, hi, ← hj, Category.id_comp]

@[reassoc, simp]
theorem rightConeBaseIso_hom_ι (K : SSet.{u}) :
    (rightConeBaseIso K).hom ≫ (fullSubcategory _ (rightConeBaseObjects K)).ι = baseι(K) := by
  rfl

@[reassoc, simp]
theorem rightConeBaseIso_inv_diagram (K : SSet.{u}) :
    (rightConeBaseIso K).inv ≫ baseι(K) = (fullSubcategory _ (rightConeBaseObjects K)).ι := by
  rw [← rightConeBaseIso_hom_ι K, Iso.inv_hom_id_assoc]

private theorem rightCone_map_unique {T K : SSet.{u}} {b : T ⟶ K}
    {f : Cone(T) ⟶ Cone(K)}
    (hl : baseι(T) ≫ f = b ≫ baseι(K)) (hr : apexι(T) ≫ f = apexι(K)) :
    f = simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  let g := simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have gl : baseι(T) ≫ g = b ≫ baseι(K) := simplicialJoinInl_naturality b (𝟙 _)
  have gr : apexι(T) ≫ g = apexι(K) :=
    (simplicialJoinInr_naturality b (𝟙 (Δ[0] : SSet.{u}))).trans (Category.id_comp _)
  refine color_ext f g ?_ ?_
  · apply stdSimplex_hom_ext_on_vertices
    intro z
    rcases simplicialJoin_vertex_mem_range T (Δ[0] : SSet.{u}) z with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact congrArg (fun a : T ⟶ Cone(K) ↦ (a ≫ color K (Δ[0] : SSet.{u})).app (op ⦋0⦌) v)
        (hl.trans gl.symm)
    · exact congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Cone(K) ↦ (a ≫ color K (Δ[0] : SSet.{u})).app (op ⦋0⦌) v)
        (hr.trans gr.symm)
  · intro n a i ha
    have ha' : a ≫ color T (Δ[0] : SSet.{u}) = endpoint Δ[n] i := by
      change a ≫ LeanFormalizations.Quasicategories.simplicialJoinColor T (Δ[0] : SSet.{u}) = _
      change a ≫ simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        LeanFormalizations.Quasicategories.simplicialJoinColor K (Δ[0] : SSet.{u}) = _ at ha
      have hn : simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          LeanFormalizations.Quasicategories.simplicialJoinColor K (Δ[0] : SSet.{u}) =
          LeanFormalizations.Quasicategories.simplicialJoinColor T (Δ[0] : SSet.{u}) :=
        LeanFormalizations.Quasicategories.simplicialJoinColor_naturality b (𝟙 _)
      rwa [hn] at ha
    fin_cases i
    · obtain ⟨x, rfl⟩ := pure_left a ha'
      change (x ≫ baseι(T)) ≫ f = (x ≫ baseι(T)) ≫ g
      rw [Category.assoc, Category.assoc, hl, gl]
    · obtain ⟨x, rfl⟩ := pure_right a ha'
      change (x ≫ apexι(T)) ≫ f = (x ≫ apexι(T)) ≫ g
      rw [Category.assoc, Category.assoc, hr, gr]

private theorem rightCone_point_eq (K : SSet.{u}) :
    SSet.yonedaEquiv.symm (apex(K)) = apexι(K) :=
  Equiv.symm_apply_apply _ _

/-- The actual comma object of the base under the apex of its right cone. -/
abbrev rightConeApexComma (K : SSet.{u}) :=
  commaLink (rightConeBaseObjects K) (apex(K))

/-- The literal diagram projection from the apex comma object of a right cone. -/
abbrev rightConeApexCommaProjection (K : SSet.{u}) :=
  linkProjection (fullSubcategory _ (rightConeBaseObjects K)).ι
    (SSet.yonedaEquiv.symm (apex(K)))

private def rightConeApexCommaLift (K : SSet.{u}) : K ⟶ rightConeApexComma K := by
  let σ := SSet.yonedaEquiv.symm (apex(K))
  let a : K ⟶ simplicialOvercategory σ :=
    (simplicialOvercategoryHomEquiv σ K).symm
      ⟨𝟙 _, (Category.comp_id _).trans (rightCone_point_eq K).symm⟩
  refine pullback.lift a (rightConeBaseIso K).hom ?_
  change a ≫ simplicialOvercategoryProjection σ = _
  rw [simplicialOvercategoryProjection_homEquiv, rightConeBaseIso_hom_ι]
  rw [show (simplicialOvercategoryHomEquiv σ K a).val = 𝟙 _ from
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
  exact Category.comp_id _

private theorem rightConeApexCommaLift_projection (K : SSet.{u}) :
    rightConeApexCommaLift K ≫ rightConeApexCommaProjection K = (rightConeBaseIso K).hom := by
  unfold rightConeApexCommaLift
  apply pullback.lift_snd

private theorem rightConeApexCommaLift_evaluation (K : SSet.{u}) :
    simplicialJoinBifunctor.map (rightConeApexCommaLift K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (rightConeBaseObjects K) (𝟙 _) (apex(K)) = 𝟙 _ := by
  simp only [inducedCommaCone, Category.comp_id, linkEvaluation_on_probe]
  unfold rightConeApexCommaLift
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

/-- The comma object of the original diagram over the apex of its right cone is the diagram itself. -/
def rightConeApexCommaIso (K : SSet.{u}) : K ≅ rightConeApexComma K := by
  let σ := SSet.yonedaEquiv.symm (apex(K))
  let i := (fullSubcategory _ (rightConeBaseObjects K)).ι
  let a : rightConeApexComma K ⟶ simplicialOvercategory σ := pullback.fst _ _
  let b := rightConeApexCommaProjection K ≫ (rightConeBaseIso K).inv
  refine ⟨rightConeApexCommaLift K, b, ?_, ?_⟩
  · dsimp only [b]
    rw [← Category.assoc, rightConeApexCommaLift_projection, Iso.hom_inv_id]
  · apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv σ (rightConeApexComma K)).injective
      apply Subtype.ext
      change (simplicialOvercategoryHomEquiv σ _ ((b ≫ rightConeApexCommaLift K) ≫ a)).val =
        (simplicialOvercategoryHomEquiv σ _ ((𝟙 _) ≫ a)).val
      rw [Category.id_comp, Category.assoc, simplicialOvercategoryHomEquiv_naturality]
      have h : (simplicialOvercategoryHomEquiv σ K (rightConeApexCommaLift K ≫ a)).val =
          𝟙 _ := by
        unfold rightConeApexCommaLift a
        rw [pullback.lift_fst, Equiv.apply_symm_apply]
      rw [h, Category.comp_id]
      have hEvaluation := linkEvaluation_on_probe i σ (𝟙 (rightConeApexComma K))
      rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at hEvaluation
      rw [← hEvaluation]
      apply (rightCone_map_unique (b := b) (f := linkEvaluation i σ) ?_ ?_).symm
      · change simplicialJoinInl _ _ ≫ linkEvaluation i σ = b ≫ baseι(K)
        dsimp only [b]
        rw [linkEvaluation_inl, Category.assoc, rightConeBaseIso_inv_diagram]
      · exact (linkEvaluation_inr i σ).trans (rightCone_point_eq K)
    · change (b ≫ rightConeApexCommaLift K) ≫ rightConeApexCommaProjection K =
        (𝟙 _) ≫ rightConeApexCommaProjection K
      dsimp only [b]
      rw [Category.assoc, rightConeApexCommaLift_projection, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]

@[reassoc, simp]
theorem rightConeApexCommaIso_hom_projection (K : SSet.{u}) :
    (rightConeApexCommaIso K).hom ≫ rightConeApexCommaProjection K = (rightConeBaseIso K).hom :=
  rightConeApexCommaLift_projection K

@[reassoc]
theorem rightConeApexCommaIso_hom_evaluation {K D : SSet.{u}} (q : Cone(K) ⟶ D) :
    simplicialJoinBifunctor.map ((rightConeApexCommaIso K).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (rightConeBaseObjects K) q (apex(K)) = q := by
  have h := rightConeApexCommaLift_evaluation K
  simp only [inducedCommaCone, Category.comp_id] at h
  simp only [inducedCommaCone, ← Category.assoc]
  rw [show (rightConeApexCommaIso K).hom = rightConeApexCommaLift K from rfl, h, Category.id_comp]

/-- **HTT Example 4.3.2.4.** The original cone exhibits a relative colimit exactly when
it is a pointwise relative left Kan extension from its original diagram. -/
theorem isPointwiseRelativeLeftKanExtension_rightCone_iff
    {K D E : SSet.{u}} [K.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (p : D ⟶ E) [InnerFibration p] (q : K ⟶ D)
    (G : Cone(K) ⟶ E) (qBar : Cone(K) ⟶ D)
    (hq : baseι(K) ≫ qBar = q) (hG : qBar ≫ p = G) :
    IsPointwiseRelativeLeftKanExtension (rightConeBaseObjects K) ((rightConeBaseIso K).inv ≫ q)
      p G qBar ↔ HigherToposTheory.IsRelativeColimitDiagram p qBar := by
  rw [HigherToposTheory.isRelativeColimitDiagram_iff_shared, ← isRelativeColimitDiagram_iff_rlp]
  let e := rightConeApexCommaIso K
  let c := inducedCommaCone (rightConeBaseObjects K) qBar (apex(K))
  have h : simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c = qBar :=
    rightConeApexCommaIso_hom_evaluation qBar
  have h' : simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar = c := by
    rw [← h, ← Category.assoc, ← Functor.map_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let : (Cone(K)).Quasicategory := quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  constructor
  · intro hF
    apply isRelativeColimitDiagram_of_rightAnodyne_restrict e.inv (llp_of_isIso _ _) p qBar
    change IsRelativeColimitDiagram p (simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar)
    rw [h']
    exact hF.pointwise _
  · intro hc
    refine ⟨?_, hG, ?_⟩
    · rw [← rightConeBaseIso_inv_diagram K, Category.assoc, hq]
    · intro x
      rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) x with ⟨a, ha⟩ | ⟨a, ha⟩
      · apply isRelativeColimitDiagram_inducedCommaCone_of_included qBar x
        have hx : vertexAt x 0 = SSet.HomotopyCategory.mk x := by
          unfold vertexAt
          rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
          rfl
        rw [hx]
        exact ⟨a, ha⟩
      · have hx : x = apex(K) := by
          have he : SSet.yonedaEquiv.symm a = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
          have ha' : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
            rw [← he, Equiv.apply_symm_apply]
          rw [← ha, ha', ← SSet.yonedaEquiv_comp, Category.id_comp]
        rw [hx]
        change IsRelativeColimitDiagram p c
        apply isRelativeColimitDiagram_of_rightAnodyne_restrict e.hom (llp_of_isIso _ _) p c
        change IsRelativeColimitDiagram p (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c)
        rwa [h]

end

end HigherToposTheory.PointwiseKanExtension
