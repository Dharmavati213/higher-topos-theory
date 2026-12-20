module

public import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter3.SharpCoherentUnstraightening
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-!
# The coherent pointed classifier on arbitrary simplicial bases

In the lifted opposite Kan enrichment, the presheaf represented by the
one-point space has the lifted Kan space as its value up to the unit
internal-Hom isomorphism. Its actual coherent unstraightening is the
right point slice. Simplicial reversal identifies the corresponding
left fibration with the actual pointed pullback over the original
spaces-valued diagram, with no ordinary indexing-category hypothesis.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve (rightSpacesPoint pointedSpacesRightProjection
  pointedSpacesSliceOppositeIso pointedSpacesSliceOppositeIso_projection)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The opposite Kan enrichment, lifted to the universe of its objects. -/
abbrev coherentOppositeSpaces := simplicialEnrichmentULift.{u, u + 1} (KanCat.{u}ᵒᵖ)

/-- The one-point object in the lifted opposite Kan enrichment. -/
abbrev coherentOppositeSpacesPoint : coherentOppositeSpaces.{u} :=
  op onePointSpace.{u}

private abbrev liftedNerveIso := simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)

private abbrev oppositeSpacesIso := simplicialNerveOppositeIso KanCat.{u}

/-- The actual coherent label of an arbitrary diagram in the opposite
of the quasicategory of spaces. -/
def coherentOppositeSpacesLabel {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op) :
    coherentRealization.obj S ⟶ coherentOppositeSpaces.{u} :=
  (coherentRealizationAdjunction.homEquiv S _).symm
    (b ≫ oppositeSpacesIso.{u}.hom ≫ liftedNerveIso.{u}.inv)

/-- The original value of the representable presheaf is canonically the
lift of the Kan complex at the given opposite space. -/
def coherentPointedRepresentableValueIso (x : coherentOppositeSpaces.{u}) :
    (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}).presheaf.value x ≅
      (SSet.uliftFunctor.{u + 1, u}).obj ((show KanCat.{u}ᵒᵖ from x).unop).obj := by
  let X := ((show KanCat.{u}ᵒᵖ from x).unop).obj
  change (SSet.uliftFunctor.{u + 1, u}).obj ((ihom (𝟙_ SSet.{u})).obj X) ≅
    (SSet.uliftFunctor.{u + 1, u}).obj X
  exact (SSet.uliftFunctor.{u + 1, u}).mapIso (MonoidalClosed.unitNatIso.app X).symm

/-- The actual coherent right unstraightening of the pointed representable
on the original diagram base. -/
abbrev coherentPointedRightUnstraightening {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op) : Over S :=
  coherentRepresentableUnstraightening (coherentOppositeSpacesLabel b) coherentOppositeSpacesPoint

private abbrev liftedPoint := coherentUnstraighteningNervePoint coherentOppositeSpacesPoint.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPoint_to_rightSpacesPoint :
    liftedPoint.{u} ≫ liftedNerveIso.{u}.hom = rightSpacesPoint.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, EnrichedOver.yonedaEquiv_nervePoint]
  exact simplicialNerveEnrichmentULiftIso_ofObjects (KanCat.{u}ᵒᵖ) (op onePointSpace)

private def liftedPointSliceIso :
    simplicialOvercategory liftedPoint.{u} ≅ simplicialOvercategory rightSpacesPoint.{u} :=
  simplicialOvercategoryIsoShared _ ≪≫
    ambientOvercategoryIso liftedNerveIso _ _ liftedPoint_to_rightSpacesPoint ≪≫
      (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointSliceIso_projection :
    liftedPointSliceIso.{u}.hom ≫ pointedSpacesRightProjection =
      simplicialOvercategoryProjection liftedPoint.{u} ≫ liftedNerveIso.hom := by
  have h₁ := (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection rightSpacesPoint.{u}).symm
  have h₂ : (ambientOvercategoryIso liftedNerveIso liftedPoint rightSpacesPoint liftedPoint_to_rightSpacesPoint).hom ≫
      leftJoinExtensionsProjection rightSpacesPoint = leftJoinExtensionsProjection liftedPoint ≫ liftedNerveIso.hom := by
    rw [ambientOvercategoryIso_hom _ _ _ liftedPoint_to_rightSpacesPoint, Category.assoc,
      leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection]
    exact liftedPoint_to_rightSpacesPoint
  simp only [liftedPointSliceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h₁, h₂, ← Category.assoc, simplicialOvercategoryIsoShared_projection]

private abbrev liftedToOppositeSpaces := liftedNerveIso.{u} ≪≫ oppositeSpacesIso.{u}.symm

private def liftedSliceToOpposite :
    simplicialOvercategory liftedPoint.{u} ≅ (simplicialUndercategory onePointSpaceVertex.{u}).op :=
  liftedPointSliceIso ≪≫ pointedSpacesSliceOppositeIso.symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedSliceToOpposite_projection :
    liftedSliceToOpposite.{u}.hom ≫ SSet.opFunctor.map pointedSpacesProjection =
      simplicialOvercategoryProjection liftedPoint.{u} ≫ liftedToOppositeSpaces.hom := by
  apply (cancel_mono oppositeSpacesIso.hom).1
  rw [liftedSliceToOpposite, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    ← pointedSpacesSliceOppositeIso_projection, Iso.inv_hom_id_assoc, liftedPointSliceIso_projection]
  simp [liftedToOppositeSpaces]

set_option backward.isDefEq.respectTransparency false in
/-- On an arbitrary opposite spaces diagram, the actual coherent
unstraightening is the pullback of pointed spaces under reversal. -/
def coherentPointedRightUnstraighteningIso {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op) :
    coherentPointedRightUnstraightening b ≅ Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b) := by
  let φ := coherentOppositeSpacesLabel b
  let g := (coherentRealizationAdjunction.homEquiv S _) φ
  let p := simplicialOvercategoryProjection liftedPoint.{u}
  let e := liftedSliceToOpposite.{u}
  have hg : g = b ≫ oppositeSpacesIso.hom ≫ liftedNerveIso.inv := Equiv.apply_symm_apply _ _
  have hf : g ≫ liftedToOppositeSpaces.hom = b := by
    rw [hg, liftedToOppositeSpaces, Iso.trans_hom, Iso.symm_hom]
    simp [Category.assoc]
  let h : IsPullback (pullback.fst p g ≫ e.hom) (pullback.snd p g)
      (SSet.opFunctor.map pointedSpacesProjection) b :=
    (IsPullback.of_hasPullback p g).of_iso (Iso.refl _) e (Iso.refl S) liftedToOppositeSpaces
      (by simp) (by simp) liftedSliceToOpposite_projection.symm (hf.trans (Category.id_comp b).symm)
  refine coherentRepresentableUnstraighteningIso φ coherentOppositeSpacesPoint ≪≫ ?_
  exact Over.isoMk h.isoPullback h.isoPullback_hom_snd

/-- Give the actual pointed pullback its Cartesian marking, which is maximal
since the opposite pointed projection is a right fibration. -/
def coherentPointedMarkedUnstraighteningIso {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}.op) :
    (sharpCoherentUnstraightening (coherentOppositeSpacesLabel b)).obj
      (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}) ≅
      (MarkedSSet.sharpOver S).obj
        (Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b)) :=
  (MarkedSSet.sharpOver S).mapIso (coherentPointedRightUnstraighteningIso b)

/-- The actual point slice represents marked maps into the fully marked
pointed representable on an arbitrary opposite spaces diagram. -/
def coherentPointedMarkedUnstraighteningHomEquiv {S : SSet.{u + 1}}
    (b : S ⟶ spaces.{u}.op) (X : MarkedSSetOver S) :
    ((coherentMarkedStraighteningFunctor (coherentOppositeSpacesLabel b)).obj X ⟶
      MarkedSimplicialPresheafDiagram.sharp.obj
        (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u})) ≃
      (X ⟶ (MarkedSSet.sharpOver S).obj
        (Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b))) :=
  (sharpCoherentUnstraighteningHomEquiv (coherentOppositeSpacesLabel b) X
    (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u})).trans
      (coherentPointedMarkedUnstraighteningIso b).homToEquiv

/-- The fully marked actual pointed pullback is Cartesian fibrant. -/
theorem coherentPointedMarkedUnstraightening_isCartesianFibrant {S : SSet.{u + 1}}
    (b : S ⟶ spaces.{u}.op) :
    MarkedSSet.IsCartesianFibrant ((MarkedSSet.sharpOver S).obj
      (Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b))) := by
  let F := coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}
  let hKan (x : coherentOppositeSpaces.{u}) : (F.presheaf.value x).KanComplex := by
    let K := (show KanCat.{u}ᵒᵖ from x).unop
    let e := coherentPointedRepresentableValueIso x
    let : ((SSet.uliftFunctor.{u + 1, u}).obj K.obj).KanComplex :=
      (kanComplex_ulift_iff K.obj).2 K.property
    have : HomotopicalAlgebra.Fibration e.hom :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        ((HomotopicalAlgebra.fibrations SSet.{u + 1}).of_isIso _)
    exact HomotopicalAlgebra.isFibrant_of_fibration e.hom
  exact (sharpCoherentUnstraightening_isCartesianFibrant (coherentOppositeSpacesLabel b) F).of_iso
    (coherentPointedMarkedUnstraighteningIso b).symm

/-- Reverse the actual coherent right unstraightening of the opposite
label and identify its double-opposite base with the original base. -/
abbrev coherentPointedLeftUnstraightening {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) : Over S :=
  Over.mk (SSet.opFunctor.map (coherentPointedRightUnstraightening (SSet.opFunctor.map b)).hom ≫
    (SSet.opFunctorCompOpFunctorIso.app S).hom)

set_option backward.isDefEq.respectTransparency false in
/-- For any original simplicial shape, coherent pointed left
unstraightening agrees with the actual canonical pointed pullback. -/
def coherentPointedLeftUnstraighteningIso {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) :
    coherentPointedLeftUnstraightening b ≅ Over.mk (pullback.snd pointedSpacesProjection b) := by
  let O := SSet.opFunctor.{u + 1}
  let f := pointedSpacesProjection.{u}
  let R := coherentPointedRightUnstraighteningIso (O.map b)
  let L := (SSet.opFunctorCompOpFunctorIso.app S).hom
  let e := SSet.opFunctorCompOpFunctorIso
  let a := (e.app (simplicialUndercategory onePointSpaceVertex.{u})).hom
  let F := O.map (pullback.fst (O.map f) (O.map b)) ≫ a
  let G := O.map (pullback.snd (O.map f) (O.map b)) ≫ L
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let r : IsPullback F G f b :=
    (O.map_isPullback (IsPullback.of_hasPullback (O.map f) (O.map b))).of_iso (Iso.refl _)
      (e.app _) (e.app _) (e.app _) (Category.id_comp _).symm (Category.id_comp _).symm
      (e.hom.naturality f) (e.hom.naturality b)
  let u := O.mapIso ((Over.forget S.op).mapIso R)
  refine Over.isoMk (u ≪≫ r.isoPullback) ?_
  change (u.hom ≫ r.isoPullback.hom) ≫ pullback.snd f b = _
  rw [Category.assoc, r.isoPullback_hom_snd]
  change O.map R.hom.left ≫ O.map (pullback.snd (O.map f) (O.map b)) ≫ L =
    O.map (coherentPointedRightUnstraightening (O.map b)).hom ≫ L
  have hw : R.hom.left ≫ pullback.snd (O.map f) (O.map b) =
      (coherentPointedRightUnstraightening (O.map b)).hom := R.hom.w
  rw [← Category.assoc, ← O.map_comp, hw]

/-- The coherent classifier supplies a comparison in the covariant
zigzag relation used for the limits and colimits of spaces. -/
theorem coherentPointedLeftUnstraightening_classified {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) :
    LeftFibrationCovariantZigzag (coherentPointedLeftUnstraightening b)
      (Over.mk (pullback.snd pointedSpacesProjection b)) := by
  let r := coherentPointedLeftUnstraighteningIso b
  have hr : leftFibrations (pullback.snd pointedSpacesProjection b) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hl : leftFibrations (coherentPointedLeftUnstraightening b).hom :=
    (leftFibrations.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget S).mapIso r) (Iso.refl _)
      (by simpa using r.hom.w))).2 hr
  have : IsIso r.hom.left := ((Over.forget S).mapIso r).isIso_hom
  exact Relation.EqvGen.rel _ _ ⟨hl, hr, r.hom,
    covariantHEquivalences_of_rlp_monomorphisms r.hom (MorphismProperty.rlp_of_isIso _ _)⟩

/-- If the supplied fibration is compared to the coherent unstraightening
of a cone of spaces, the actual section restriction detects the limit. -/
theorem isLimitDiagram_iff_coherentClassifiedSectionRestriction {K E : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) (p : E ⟶ simplicialLeftCone K)
    (classified : LeftFibrationCovariantZigzag (Over.mk p) (coherentPointedLeftUnstraightening q)) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) :=
  isLimitDiagram_iff_classifiedSectionRestriction q p
    (Relation.EqvGen.trans _ _ _ classified (coherentPointedLeftUnstraightening_classified q))

/-- The lifted limit space identifies with sections of the supplied base
fibration, given its comparison to the actual coherent unstraightening. -/
theorem nonempty_limitSpaceIso_coherentClassifiedSections {K E : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) (h : IsLimitDiagram q) (p : E ⟶ K)
    (classified : LeftFibrationCovariantZigzag (Over.mk p)
      (coherentPointedLeftUnstraightening (simplicialLeftConeDiagram.app K ≫ q))) :
    Nonempty (toKanHomotopyCategory.obj (liftedLimitApex q) ≅
      toKanHomotopyCategory.obj (sectionSpace p (𝟙 K))) :=
  nonempty_limitSpaceIso_sections q h p (Relation.EqvGen.trans _ _ _ classified
    (coherentPointedLeftUnstraightening_classified (simplicialLeftConeDiagram.app K ≫ q)))

end

end HigherToposTheory
