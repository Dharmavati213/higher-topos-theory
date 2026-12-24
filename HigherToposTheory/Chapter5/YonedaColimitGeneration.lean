module

public import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Generation by small colimits

[HTT Definition 5.1.5.7 and Corollary 5.1.5.8]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=345)
(April 9, 2017, printed pp. 327–328). A stable full subcategory contains
the entire colimit cone on each small diagram it contains. For presheaves,
the original Yoneda comma cone has a small base in the given full
subcategory and the given presheaf as its apex.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- **HTT Definition 5.1.5.7.** Every ambient colimit cone on a diagram in the
full subcategory factors through its inclusion, with the same restriction to
the base. Smallness is measured degreewise at the fixed universe `u`. -/
@[expose] def IsStableUnderSmallColimits {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (fullSubcategory C P : SSet.{v})) (c : simplicialRightCone K ⟶ C),
    simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι →
    IsColimitDiagram c →
    ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}),
      simplicialRightConeDiagram.app K ≫ c' = p ∧ c' ≫ (fullSubcategory C P).ι = c

/-- A collection of vertices generates if every stable full subcategory
containing those vertices is the whole ambient simplicial set. -/
@[expose] def GeneratesUnderSmallColimits {C : SSet.{v}} (A : Set (C _⦋0⦌)) : Prop :=
  ∀ (P : ObjectProperty C.HomotopyCategory),
    (∀ x ∈ A, P (SSet.HomotopyCategory.mk x)) →
    IsStableUnderSmallColimits.{u} P → fullSubcategory C P = ⊤

/-- A map generates under small colimits when its image vertices generate. -/
abbrev MapGeneratesUnderSmallColimits {S C : SSet.{v}} (f : S ⟶ C) : Prop :=
  GeneratesUnderSmallColimits.{u} (Set.range (f.app (op ⦋0⦌)))

/-- Membership of the original apex follows from a factorization of the original cone. -/
private theorem mem_apex_of_cone_factorization {K C : SSet.{v}}
    {P : ObjectProperty C.HomotopyCategory} {c : simplicialRightCone K ⟶ C}
    {c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v})}
    (h : c' ≫ (fullSubcategory C P).ι = c) :
    P (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  rw [← h]
  exact (mem_fullSubcategory_obj_zero P _).1
    (c'.app (op ⦋0⦌) (simplicialRightConeVertex K)).property

/-- A stable full subcategory contains the apex of the specified ambient colimit. -/
theorem IsStableUnderSmallColimits.mem_apex {C : SSet.{v}}
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderSmallColimits.{u} P)
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (fullSubcategory C P : SSet.{v})) (c : simplicialRightCone K ⟶ C)
    (hp : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι)
    (hc : IsColimitDiagram c) :
    P (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  obtain ⟨c', _, h⟩ := hP p c hp hc
  exact mem_apex_of_cone_factorization h

open LeanFormalizations.Quasicategories in
/-- A stable full subcategory is closed under equivalence. The edge representing
the isomorphism is the colimit cone on the singleton at its source. -/
theorem IsStableUnderSmallColimits.mem_of_iso {C : SSet.{v}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderSmallColimits.{u} P)
    {x y : C _⦋0⦌} (i : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : P (SSet.HomotopyCategory.mk x)) : P (SSet.HomotopyCategory.mk y) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hi : IsIso i.hom := ⟨⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩
  have heCore : e.edge ∈ (SSet.equivalenceCore C).obj (op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk e).2 (he.symm ▸ hi)
  let K : SSet.{v} := Δ[0]
  let j : simplicialJoin K K ≅ (Δ[1] : SSet.{v}) := HigherToposTheory.simplicialJoinStdIso 0 0
  let a : (Δ[1] : SSet.{v}) ⟶ C := SSet.yonedaEquiv.symm e.edge
  let c := j.hom ≫ a
  let aCore : (Δ[1] : SSet.{v}) ⟶ (SSet.equivalenceCore C : SSet.{v}) :=
    SSet.yonedaEquiv.symm ⟨e.edge, heCore⟩
  have hf : aCore ≫ (SSet.equivalenceCore C).ι = a :=
    SSet.yonedaEquiv_symm_comp _ _
  have hEdges (z : (simplicialRightCone K) _⦋1⦌) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (c.app (op ⦋1⦌) z))) := by
    apply (edge_mem_equivalenceCore_iff_isIso_homMk _).1
    rw [SSet.Edge.mk'_edge, ← show (j.hom ≫ aCore) ≫ (SSet.equivalenceCore C).ι = c
      from (Category.assoc _ _ _).trans (congrArg (j.hom ≫ ·) hf)]
    exact ((j.hom ≫ aCore).app (op ⦋1⦌) z).property
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
      (isWeaklyContractible_stdSimplex ⦋0⦌) c
      (fun z ↦ hEdges ((simplicialRightConeDiagram.app K).app (op ⦋1⦌) z))).2 hEdges
  have hsource : simplicialRightConeDiagram.app K ≫ c = SSet.const x := by
    change simplicialJoinInl K K ≫ (j.hom ≫ SSet.yonedaEquiv.symm e.edge) = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
      simplicialJoinStdIso_zero_zero_inl, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rfl
  have htarget : simplicialRightConePoint.app K ≫ c = SSet.const y := by
    change simplicialJoinInr K K ≫ (j.hom ≫ SSet.yonedaEquiv.symm e.edge) = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr,
      ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
      simplicialJoinStdIso_zero_zero_inr, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rfl
  let : FunctorToTypes.Small.{u} K := fun d ↦ by
    let : Finite (K.obj d) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let x' : (fullSubcategory C P : SSet.{v}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero P x).2 hx⟩
  let p : K ⟶ (fullSubcategory C P : SSet.{v}) := SSet.const x'
  have hp : p ≫ (fullSubcategory C P).ι = SSet.const x := SSet.const_comp _ _
  have hapex : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = y :=
    (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) c).symm.trans
      ((congrArg SSet.yonedaEquiv htarget).trans (SSet.yonedaEquiv_const y))
  exact congrArg SSet.HomotopyCategory.mk hapex ▸
    hP.mem_apex p c (hsource.trans hp.symm) hc

open PointwiseKanExtension in
private theorem factor_linkEvaluation {S C : SSet.{v}} (f : S ⟶ C) (X : C _⦋0⦌)
    {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStableUnderSmallColimits.{u} P)
    (hf : ∀ x : S _⦋0⦌, P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x)))
    [FunctorToTypes.Small.{u} (relativeLink f (SSet.const X : Δ[0] ⟶ C))]
    (hc : IsColimitDiagram (linkEvaluation f (SSet.const X : Δ[0] ⟶ C))) :
    let X₀ : (Δ[0] : SSet.{v}) ⟶ C := SSet.const X
    let K := relativeLink f X₀
    ∃ (p : K ⟶ (fullSubcategory C P : SSet.{v}))
      (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v})),
      p ≫ (fullSubcategory C P).ι = linkProjection f X₀ ≫ f ∧
      simplicialRightConeDiagram.app K ≫ q = p ∧
      q ≫ (fullSubcategory C P).ι = linkEvaluation f X₀ := by
  let X₀ : (Δ[0] : SSet.{v}) ⟶ C := SSet.const X
  let i := (fullSubcategory C P).ι
  let h := range_le_fullSubcategory_of_vertices P f hf
  let p := linkProjection f X₀ ≫ Subcomplex.lift f h
  have hp : p ≫ i = linkProjection f X₀ ≫ f := by
    dsimp only [p, i]
    rw [Category.assoc, Subcomplex.lift_ι]
  obtain ⟨q, hq, hqi⟩ := hP p (linkEvaluation f X₀)
    ((linkEvaluation_inl f X₀).trans hp.symm) hc
  exact ⟨p, q, hp, hq, hqi⟩

open PointwiseKanExtension in
private theorem generates_of_colimit_linkEvaluation {S C : SSet.{v}} (f : S ⟶ C)
    (hsmall : ∀ X : C _⦋0⦌, FunctorToTypes.Small.{u} (relativeLink f (SSet.const X : Δ[0] ⟶ C)))
    (hcol : ∀ X : C _⦋0⦌, IsColimitDiagram (linkEvaluation f (SSet.const X : Δ[0] ⟶ C))) :
    MapGeneratesUnderSmallColimits.{u} f := by
  intro P hf hP
  have hX (X : C _⦋0⦌) : P (SSet.HomotopyCategory.mk X) := by
    let := hsmall X
    obtain ⟨_, _, _, _, hq⟩ := factor_linkEvaluation f X hP (fun x ↦ hf _ ⟨x, rfl⟩) (hcol X)
    let X₀ : (Δ[0] : SSet.{v}) ⟶ C := SSet.const X
    have he : simplicialRightConePoint.app (relativeLink f X₀) ≫ linkEvaluation f X₀ = X₀ :=
      linkEvaluation_inr f X₀
    have hapex :
        (linkEvaluation f X₀).app (op ⦋0⦌) (simplicialRightConeVertex (relativeLink f X₀)) = X :=
      (SSet.yonedaEquiv_comp (simplicialRightConePoint.app (relativeLink f X₀))
        (linkEvaluation f X₀)).symm.trans
          ((congrArg SSet.yonedaEquiv he).trans (SSet.yonedaEquiv_const X))
    exact congrArg SSet.HomotopyCategory.mk hapex ▸ mem_apex_of_cone_factorization hq
  apply top_le_iff.mp
  intro d x _
  exact (mem_fullSubcategory_obj P x).2 fun a ↦ hX (C.map a.op x)

/-- The original base diagram and its whole comma cone factor through any
stable full subcategory containing the literal Yoneda vertices. -/
theorem exists_printedYonedaDensityCone_factorization (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) {P : ObjectProperty (printedPresheaves A).HomotopyCategory}
    (hP : IsStableUnderSmallColimits.{u} P)
    (hj : ∀ x : A _⦋0⦌, P (SSet.HomotopyCategory.mk (printedYonedaVertex x))) :
    ∃ (p : printedYonedaDensityIndex A X ⟶ (fullSubcategory (printedPresheaves A) P : SSet.{u+1}))
      (q : simplicialRightCone (printedYonedaDensityIndex A X) ⟶
        (fullSubcategory (printedPresheaves A) P : SSet.{u+1})),
      p ≫ (fullSubcategory (printedPresheaves A) P).ι = printedYonedaDensityDiagram A X ∧
      simplicialRightConeDiagram.app (printedYonedaDensityIndex A X) ≫ q = p ∧
      q ≫ (fullSubcategory (printedPresheaves A) P).ι = printedYonedaDensityCone A X := by
  let := printedYonedaDensityIndex_degreewiseSmall A X
  exact factor_linkEvaluation (printedYonedaEmbedding A) X hP (fun x ↦ hj x.down)
    (isColimitDiagram_printedYonedaDensityCone A X)

/-- **HTT Corollary 5.1.5.8.** The literal Yoneda image of any small simplicial
set generates its presheaf quasicategory under small colimits. -/
theorem printedYonedaEmbedding_generatesUnderSmallColimits (A : SSet.{u}) :
    MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding A) :=
  generates_of_colimit_linkEvaluation (printedYonedaEmbedding A)
    (printedYonedaDensityIndex_degreewiseSmall A) (isColimitDiagram_printedYonedaDensityCone A)

/-- The lifted printed Yoneda map generates in any common ambient universe,
with the same smallness bound and its actual ambient comma cones. -/
theorem PresheafAmbient.yoneda_generatesUnderSmallColimits (A : SSet.{u}) :
    MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u, w} A) :=
  generates_of_colimit_linkEvaluation (PresheafAmbient.yoneda.{u, w} A)
    (PresheafAmbient.densityIndex_small A) (PresheafAmbient.isColimitDiagram_densityCone A)

end HigherToposTheory
