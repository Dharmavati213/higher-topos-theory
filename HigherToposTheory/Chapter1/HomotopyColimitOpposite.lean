module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Projective homotopy colimit cocones and opposite homotopy limits

The cocone comparison used in
[HTT Remark A.2.8.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852)
works on the supplied diagram, cocone and replacement maps.
-/

public section

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite

namespace HigherToposTheory

noncomputable section

universe u v w z

variable {J : Type u} [Category.{v} J] {A : Type w} [Category.{z} A] [ModelCategory A]

omit [ModelCategory A] in
private theorem hasLiftingProperty_natTransOp_iff {F G X Y : J ⥤ A}
    (i : F ⟶ G) (p : X ⟶ Y) :
    HasLiftingProperty (NatTrans.op p) (NatTrans.op i) ↔ HasLiftingProperty i p :=
  ((Functor.opUnopEquiv J A).functor.hasLiftingProperty_iff_of_isEquivalence
    (Quiver.Hom.op p) (Quiver.Hom.op i)).trans (HasLiftingProperty.iff_op (i := i) (p := p)).symm

/-- Pointwise weak equivalences pass to the opposite of the original transformation. -/
theorem diagramWeakEquivalences_natTransOp_iff {F G : J ⥤ A} (f : F ⟶ G) :
    diagramWeakEquivalences Jᵒᵖ Aᵒᵖ (NatTrans.op f) ↔ diagramWeakEquivalences J A f := by
  rw [diagramWeakEquivalences_iff, diagramWeakEquivalences_iff]
  exact ⟨fun h j ↦ (weakEquivalences_op_iff (f.app j)).1 (h (op j)),
    fun h j ↦ (weakEquivalences_op_iff (f.app j.unop)).2 (h j.unop)⟩

/-- The actual projective cofibration lifting test is the opposite injective fibration test. -/
theorem injectiveFibrations_natTransOp_iff {F G : J ⥤ A} (f : F ⟶ G) :
    injectiveFibrations Jᵒᵖ Aᵒᵖ (NatTrans.op f) ↔ projectiveCofibrations J A f := by
  rw [injectiveFibrations_iff, projectiveCofibrations_iff]
  constructor
  · intro h X Y p hp hw
    apply (hasLiftingProperty_natTransOp_iff f p).1
    exact h (NatTrans.op p)
      ((injectiveCofibrations_iff _).2 (fun j ↦
        (cofibration_op_iff _).2 ((projectiveFibrations_iff p).1 hp j.unop)))
      ((diagramWeakEquivalences_natTransOp_iff p).2 hw)
  · intro h X Y i hi hw
    let p := NatTrans.unop i
    apply (hasLiftingProperty_natTransOp_iff f p).2
    apply h p
    · exact (projectiveFibrations_iff p).2 (fun j ↦
        (cofibration_op_iff (p.app j)).1 ((injectiveCofibrations_iff i).1 hi (op j)))
    · exact (diagramWeakEquivalences_natTransOp_iff p).1 hw

/-- Projective cofibrancy uses the actual map from the constant initial diagram. -/
@[expose] def IsProjectivelyCofibrant (F : J ⥤ A) : Prop :=
  projectiveCofibrations J A ((Functor.isInitialConst J initialIsInitial).to F)

/-- In a supplied projective model, the class test is cofibrancy of the diagram. -/
theorem isProjectivelyCofibrant_iff_isCofibrant [ModelCategory (J ⥤ A)]
    (hC : cofibrations (J ⥤ A) = projectiveCofibrations J A) (F : J ⥤ A) :
    IsProjectivelyCofibrant F ↔ IsCofibrant F := by
  rw [isCofibrant_iff_of_isInitial _ (Functor.isInitialConst J initialIsInitial),
    cofibration_iff, hC]
  rfl

/-- The projective cofibrancy test becomes injective fibrancy on the opposite diagram. -/
theorem isInjectivelyFibrant_op_iff (F : J ⥤ A) :
    IsInjectivelyFibrant F.op ↔ IsProjectivelyCofibrant F := by
  let i := (Functor.isInitialConst J (initialIsInitial (C := A))).to F
  let t := Functor.isTerminalConst Jᵒᵖ (initialIsInitial (C := A)).op
  let t' := Functor.isTerminalConst Jᵒᵖ (terminalIsTerminal (C := Aᵒᵖ))
  let e := t.uniqueUpToIso t'
  have h : NatTrans.op i ≫ e.hom = t'.from F.op := t'.hom_ext _ _
  change injectiveFibrations Jᵒᵖ Aᵒᵖ (t'.from F.op) ↔ projectiveCofibrations J A i
  let : (injectiveFibrations Jᵒᵖ Aᵒᵖ).RespectsIso := by
    unfold injectiveFibrations
    infer_instance
  rw [← h, cancel_right_of_respectsIso (injectiveFibrations Jᵒᵖ Aᵒᵖ) (NatTrans.op i) e.hom]
  exact injectiveFibrations_natTransOp_iff i

/-- A projectively cofibrant replacement of the original diagram. -/
structure ProjectiveCofibrantReplacement (F : J ⥤ A) where
  diagram : J ⥤ A
  hom : diagram ⟶ F
  weakEquivalence : diagramWeakEquivalences J A hom
  cofibrant : IsProjectivelyCofibrant diagram

variable {F : J ⥤ A}

/-- Take the opposite of the actual replacement map. -/
@[expose] def ProjectiveCofibrantReplacement.op (R : ProjectiveCofibrantReplacement F) :
    InjectiveFibrantReplacement F.op where
  diagram := R.diagram.op
  hom := NatTrans.op R.hom
  weakEquivalence := (diagramWeakEquivalences_natTransOp_iff R.hom).2 R.weakEquivalence
  fibrant := (isInjectivelyFibrant_op_iff R.diagram).2 R.cofibrant

/-- Recover the projective witness from an injective witness of the opposite diagram. -/
@[expose] def InjectiveFibrantReplacement.unopProjective (R : InjectiveFibrantReplacement F.op) :
    ProjectiveCofibrantReplacement F where
  diagram := R.diagram.unop
  hom := NatTrans.unop R.hom
  weakEquivalence := by
    let g : R.diagram.unop ⟶ F := NatTrans.unop R.hom
    exact (diagramWeakEquivalences_natTransOp_iff g).1 R.weakEquivalence
  cofibrant := (isInjectivelyFibrant_op_iff R.diagram.unop).1 R.fibrant

/-- The opposite witnesses carry the same original diagram and replacement map. -/
@[expose] def projectiveCofibrantReplacementEquivOpposite (F : J ⥤ A) :
    ProjectiveCofibrantReplacement F ≃ InjectiveFibrantReplacement F.op where
  toFun := ProjectiveCofibrantReplacement.op
  invFun := InjectiveFibrantReplacement.unopProjective
  left_inv R := by cases R; rfl
  right_inv R := by cases R; rfl

/-- The actual comparison is the colimit map of the supplied cocone pulled back along the replacement. -/
@[expose] def ProjectiveCofibrantReplacement.comparison (R : ProjectiveCofibrantReplacement F)
    (c : Cocone F) [HasColimit R.diagram] : colimit R.diagram ⟶ c.pt :=
  colimit.desc _ ((Cocone.precompose R.hom).obj c)

/-- The comparison has the supplied cocone legs precomposed by the replacement map. -/
@[reassoc]
theorem ProjectiveCofibrantReplacement.ι_comparison (R : ProjectiveCofibrantReplacement F)
    (c : Cocone F) [HasColimit R.diagram] (j : J) :
    colimit.ι R.diagram j ≫ R.comparison c = R.hom.app j ≫ c.ι.app j :=
  colimit.ι_desc _ _

/-- The same comparison written using the colimit map of the replacement and the
original colimit-descending map. -/
theorem ProjectiveCofibrantReplacement.comparison_eq_colimMap_desc
    (R : ProjectiveCofibrantReplacement F) (c : Cocone F) [HasColimit R.diagram] [HasColimit F] :
    R.comparison c = colimMap R.hom ≫ colimit.desc F c := by
  apply colimit.hom_ext
  intro j
  rw [R.ι_comparison c j, ι_colimMap_assoc, colimit.ι_desc]

/-- The original comparison after taking opposites and identifying the limit of
the opposite replacement with the opposite of its colimit. -/
theorem ProjectiveCofibrantReplacement.comparison_op (R : ProjectiveCofibrantReplacement F)
    (c : Cocone F) [HasColimit R.diagram] :
    letI : HasLimit R.op.diagram := hasLimit_op_of_hasColimit R.diagram
    R.op.comparison c.op ≫ (limitOpIsoOpColimit R.diagram).hom = (R.comparison c).op := by
  let : HasLimit R.op.diagram := hasLimit_op_of_hasColimit R.diagram
  apply ((colimit.isColimit R.diagram).op).hom_ext
  intro j
  let lift := limit.lift R.diagram.op ((Cone.postcompose (NatTrans.op R.hom)).obj c.op)
  change (lift ≫ (limitOpIsoOpColimit R.diagram).hom) ≫ (colimit.ι R.diagram j.unop).op =
    (R.comparison c).op ≫ (colimit.ι R.diagram j.unop).op
  rw [Category.assoc, limitOpIsoOpColimit_hom_comp_ι]
  change limit.lift R.diagram.op ((Cone.postcompose (NatTrans.op R.hom)).obj c.op) ≫
      limit.π R.diagram.op j = (colimit.ι R.diagram j.unop ≫ R.comparison c).op
  rw [limit.lift_π, ProjectiveCofibrantReplacement.comparison, colimit.ι_desc]
  rfl

/-- The actual projective test on the supplied cocone. -/
@[expose] def IsHomotopyColimit [HasColimitsOfShape J A] (c : Cocone F) : Prop :=
  ∃ R : ProjectiveCofibrantReplacement F, WeakEquivalence (R.comparison c)

section Colimits

variable [HasColimitsOfShape J A]

local instance : HasLimitsOfShape Jᵒᵖ Aᵒᵖ :=
  ⟨fun K ↦ hasLimit_of_hasColimit_unop K⟩

/-- The projective cocone comparison is weak exactly when its opposite injective
comparison is weak. This uses the actual comparison isomorphism of limits and colimits. -/
theorem ProjectiveCofibrantReplacement.weakEquivalence_comparison_op_iff
    (R : ProjectiveCofibrantReplacement F) (c : Cocone F) :
    WeakEquivalence (R.op.comparison c.op) ↔ WeakEquivalence (R.comparison c) := by
  let lift := limit.lift R.diagram.op ((Cone.postcompose (NatTrans.op R.hom)).obj c.op)
  change WeakEquivalence lift ↔ WeakEquivalence (R.comparison c)
  have h : lift ≫ (limitOpIsoOpColimit R.diagram).hom = (R.comparison c).op :=
    R.comparison_op c
  rw [← weakEquivalences_op_iff (R.comparison c), ← h]
  exact (weakEquivalence_postcomp_iff lift (limitOpIsoOpColimit R.diagram).hom).symm

/-- HTT A.2.8.11 for cocones. The original cocone is a projective homotopy colimit
exactly when its opposite is an injective homotopy limit. -/
theorem isHomotopyColimit_iff_isHomotopyLimit_op (c : Cocone F) :
    IsHomotopyColimit c ↔ IsHomotopyLimit c.op := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R.op, (R.weakEquivalence_comparison_op_iff c).2 hR⟩
  · rintro ⟨R, hR⟩
    let S := R.unopProjective
    have h : S.op = R := (projectiveCofibrantReplacementEquivOpposite F).apply_symm_apply R
    exact ⟨S, (S.weakEquivalence_comparison_op_iff c).1 (h.symm ▸ hR)⟩

end Colimits

/-- A projective replacement is obtained by factoring the literal initial-diagram
map in the mounted projective model. -/
theorem exists_projectiveCofibrantReplacement {K : Type u} [SmallCategory K]
    [IsLocallyPresentable.{u} A] {I P : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} P]
    (hI : I.rlp = trivialFibrations A) (hP : P.rlp = fibrations A) (F : K ⥤ A) :
    Nonempty (ProjectiveCofibrantReplacement F) := by
  let := projectiveDiagramModelCategory K A I P hI hP
  let i := (Functor.isInitialConst K (initialIsInitial (C := A))).to F
  let d := factorizationData (cofibrations (K ⥤ A)) (trivialFibrations (K ⥤ A)) i
  obtain ⟨_, hW, hC⟩ := projectiveDiagramModelCategory_classes (J := K) I P hI hP
  refine ⟨⟨d.Z, d.p, hW ▸ d.hp.2, ?_⟩⟩
  have hi : projectiveCofibrations K A d.i := hC ▸ d.hi
  have he : ((Functor.isInitialConst K (initialIsInitial (C := A))).to d.Z) = d.i :=
    (Functor.isInitialConst K initialIsInitial).hom_ext _ _
  change projectiveCofibrations K A ((Functor.isInitialConst K initialIsInitial).to d.Z)
  exact he.symm ▸ hi

end

end HigherToposTheory
