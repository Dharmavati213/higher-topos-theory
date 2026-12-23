module

public import HigherToposTheory.Chapter5.ColimitClosure
public import HigherToposTheory.Chapter5.ConeMorphisms
public import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
import HigherToposTheory.Chapter5.CylinderUniverseLift
import HigherToposTheory.Chapter5.FreeCocompletionCriterion
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter5.StronglySaturatedUniverseLift
import HigherToposTheory.Chapter5.HomotopyReflection
import all HigherToposTheory.Chapter5.LocalizationMorphismColimits
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.GeneratedCocompletion
import all HigherToposTheory.Chapter5.FullSubcategoryCocompletion
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Existence of free cocompletions with relations
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension IndAmbient LeftKanExtensionComparison

set_option backward.isDefEq.respectTransparency false

/-- A class `S` of morphisms of presheaves on `A` presents the relations `R`: its members are the
comparison maps `colim (y ∘ p) ⟶ y (p ∞)` for the diagrams `p` in `R`, where `y` is the Yoneda
embedding and `∞` the cone point, and every diagram in `R` has such a comparison map in `S`. -/
structure PresentsRelations {A : SSet.{u}}
    (R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj A))
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) : Prop where
  /-- The members of `S` are comparison maps for `R`. -/
  sound : ∀ f ∈ S, ∃ x ∈ R, ∃ c, IsColimitDiagram c ∧
    IsConeMorphism c (x.2 ≫ printedYonedaEmbedding A) f
  /-- Every diagram in `R` has a comparison map in `S`. -/
  complete : ∀ x ∈ R, ∃ f ∈ S, ∃ c, IsColimitDiagram c ∧
    IsConeMorphism c (x.2 ≫ printedYonedaEmbedding A) f

/-- A small collection of diagrams of small shapes is presented by a small set of morphisms. -/
theorem exists_presentsRelations {A : SSet.{u}}
    (R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj A)) [Small.{u} R]
    (hR : ∀ x ∈ R, FunctorToTypes.Small.{u} x.1) :
    ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A), Small.{u} S ∧
      PresentsRelations R S := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  have h (x) (hx : x ∈ R) : ∃ f, ∃ c, IsColimitDiagram c ∧
      IsConeMorphism c (x.2 ≫ printedYonedaEmbedding A) f := by
    obtain ⟨c, hc, hcol⟩ := admits_presheaves (𝒦 := fun K ↦ FunctorToTypes.Small.{u} K)
      (fun _ h ↦ h) (hR x hx) (simplicialRightConeDiagram.app _ ≫ x.2 ≫ printedYonedaEmbedding A)
    obtain ⟨f, hf⟩ := hcol.exists_isConeMorphism hc
    exact ⟨f, c, hcol, hf⟩
  choose f hf using h
  refine ⟨Set.range fun x : R ↦ f x.1 x.2, small_range _, ⟨?_, fun x hx ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1, x.2, hf x.1 x.2⟩
  · exact ⟨f x hx, ⟨⟨x, hx⟩, rfl⟩, hf x hx⟩

namespace RelationLocalization

private abbrev Up := lift.{u + 1, u + 2}

private theorem mapEdge_equivalence {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {f : (Δ[1] : SSet.{v}) ⟶ X} (hf : IsEquivalenceEdge f) (F : X ⟶ Y) :
    IsEquivalenceEdge (f ≫ F) := by
  have : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) := hf
  have h : IsIso ((mapHomotopyCategory F).map
    (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))) := inferInstance
  exact isIso_homMk_of_edge_eq
    ((Edge.mk' (SSet.yonedaEquiv f)).map F) _ (SSet.yonedaEquiv_comp f F).symm h

private theorem isEquivalenceEdge_lift {X : SSet.{u + 1}} [X.Quasicategory]
    {f : (Δ[1] : SSet.{u + 1}) ⟶ X} (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (uliftStdMapEquiv.{u + 1, u + 2} ⦋1⦌ X f) := by
  let : (Up.obj X).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff X).2 inferInstance
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ((invStruct_ulift_iff.{u + 1, u + 2} _).2
    ((isIso_homMk_iff_nonempty_invStruct _).1 hf))

private theorem liftEdge_comp {X Y : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ X) (g : X ⟶ Y) :
    uliftStdMapEquiv.{u + 1, u + 2} ⦋1⦌ X f ≫ Up.map g =
      uliftStdMapEquiv.{u + 1, u + 2} ⦋1⦌ Y (f ≫ g) := by
  rw [uliftStdMapEquiv_apply, uliftStdMapEquiv_apply, Category.assoc, Functor.map_comp]

variable {A : SSet.{u}} {R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj A)}
  {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)} {E : SSet.{u + 2}} [E.Quasicategory]
  {F : PresheafAmbient.presheaves.{u, u + 2} A ⟶ E}

/-- The functor `F` inverts the lifts of the local equivalences of `S`. -/
private def Inverts (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A))
    (F : PresheafAmbient.presheaves.{u, u + 2} A ⟶ E) : Prop :=
  ∀ f, LocalEquivalences.IsLocalEquivalence S f →
    IsEquivalenceEdge (uliftStdMapEquiv.{u + 1, u + 2} ⦋1⦌ _ f ≫ F)

private theorem inverts_of_carriesToColimits (hR : ∀ x ∈ R, FunctorToTypes.Small.{u} x.1)
    (hS : PresentsRelations R S)
    (hsat : ∀ f, LocalEquivalences.IsLocalEquivalence S f → f ∈ stronglySaturatedClosure.{u + 1, u} S)
    (hE : AdmitsColimitsIndexedBy smallShapes.{u, u + 2} E)
    (hF : PreservesColimitsIndexedBy smallShapes.{u, u + 2} F)
    (hFR : ∀ x ∈ R, IsColimitDiagram (liftCone.{u + 1, u + 2} x.2 ≫
      PresheafAmbient.yoneda.{u, u + 2} A ≫ F)) : Inverts S F := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  intro f hf
  refine LocalEquivalences.isEquivalenceEdge_uliftStdMapEquiv_comp_of_mem_closure.{u + 1, u + 2, u}
    (fun {K} hK d ↦ admitsColimitsIndexedBy_presheaves.{u, u + 2} A hK d)
    (fun {K} hK d ↦ hE hK d) (fun {K} hK q hq ↦ hF hK q hq) (fun f hf ↦ ?_) (hsat f hf)
  obtain ⟨x, hx, c, hc, hm⟩ := hS.sound f hf
  have := hR x hx
  have hm' := (hm.liftCone.{u + 1, u + 2}).comp F
  refine (hm'.isColimitDiagram_iff (hF (small_lift.{u + 1, u + 2, u} x.1) _
    ((isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 hc))).1 ?_
  rw [liftCone_comp, Category.assoc]
  exact hFR x hx

variable {L : printedPresheaves A ⟶ (fullSubcategory (printedPresheaves A)
  (fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x)) : SSet.{u + 1})}

/-- A functor inverting the local equivalences does not change under the localization. -/
private theorem areHomotopic_reflector_comp
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory (printedPresheaves A) _).ι)
    (hF : Inverts S F) :
    AreHomotopic F (Up.map (L ≫ (fullSubcategory (printedPresheaves A) _).ι) ≫ F) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  obtain ⟨H, h₀, h₁, hH⟩ := hL.exists_unitCylinder
  obtain ⟨H', h₀', h₁', hH'⟩ := exists_liftCylinder.{u + 1, u + 2} H
  have := areHomotopic_of_forall_isIsoAt (H := H' ≫ F) fun ⟨x⟩ ↦ by
    have := hF _ (hH x).1
    rw [← hH', Category.assoc] at this
    exact this
  rw [← Category.assoc, h₀', h₀, ← Category.assoc, h₁', h₁, CategoryTheory.Functor.map_id,
    Category.id_comp] at this
  exact this

/-- On the local presheaves, a functor inverting the local equivalences preserves small colimits. -/
private theorem isColimitDiagram_liftCone_local
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory (printedPresheaves A) _).ι)
    (hF : PreservesColimitsIndexedBy smallShapes.{u, u + 2} F) (hFS : Inverts S F)
    {K : SSet.{u + 1}} (hK : FunctorToTypes.Small.{u} K)
    {q : simplicialRightCone K ⟶ (fullSubcategory (printedPresheaves A)
      (fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x)) : SSet.{u + 1})}
    (hq : IsColimitDiagram q) :
    IsColimitDiagram (liftCone.{u + 1, u + 2} (q ≫ (fullSubcategory (printedPresheaves A) _).ι) ≫
      F) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let W := fullSubcategory (printedPresheaves A)
    (fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x))
  let : (W : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨t, ht, htc⟩ := admits_presheaves (𝒦 := fun K ↦ FunctorToTypes.Small.{u} K)
    (fun _ h ↦ h) hK (simplicialRightConeDiagram.app K ≫ q ≫ W.ι)
  obtain ⟨f, hf⟩ := htc.exists_isConeMorphism ht
  have hLf : IsEquivalenceEdge (f ≫ L) := by
    refine ((hf.comp L).isColimitDiagram_iff (hL.isColimitDiagram_comp _ htc)).1 ?_
    rw [Category.assoc]
    exact (isColimitDiagram_comp_iff_of_areHomotopic (areHomotopic_ι_comp_reflector hL) q).2
      (by rwa [Category.comp_id])
  refine ((hf.liftCone.{u + 1, u + 2}).comp F |>.isColimitDiagram_iff
    (hF (small_lift.{u + 1, u + 2, u} K) _
      ((isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 htc))).2 ?_
  refine (isEquivalenceEdge_iff_of_areHomotopic
    ((areHomotopic_reflector_comp hL hFS).comp_left _)).2 ?_
  let : (Up.obj (printedPresheaves A)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  rw [← Category.assoc, liftEdge_comp, ← Category.assoc]
  exact mapEdge_equivalence (isEquivalenceEdge_lift (mapEdge_equivalence hLf W.ι)) F

/-! ### Density of the representable presheaves in a full subcategory -/

/-- The Yoneda embedding with values in a full subcategory `Q` of the presheaves which contains the
representable ones. It is fully faithful, and the objects of `Q` are small colimits in the
presheaves of the representable ones over them. -/
private theorem fullSubcategory_density {Q : ObjectProperty (printedPresheaves A).HomotopyCategory}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1})}
    (hj : j ≫ (fullSubcategory (printedPresheaves A) Q).ι = printedYonedaEmbedding A) :
    categoricalEquivalences (toFullVertexImage j) ∧
      ∀ x : (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1}) _⦋0⦌,
        IsColimitDiagram (linkEvaluation j (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
          (fullSubcategory (printedPresheaves A) Q).ι) ∧
        FunctorToTypes.Small.{u} (relativeLink j (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ _)) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let P := fullSubcategory (printedPresheaves A) Q
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let m (x : (P : SSet.{u + 1}) _⦋0⦌) := linkPostcomp (i := j) (i' := printedYonedaEmbedding A)
    (g₀ := 𝟙 _) (σ := (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ P))
    (hj.trans (Category.id_comp _).symm) (SSet.const_comp x P.ι)
  have hm x : IsIso (m x) := isIso_linkPostcomp_ι Q _ _
  refine ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
  · apply categoricalEquivalences_toFullVertexImage_of_comp_ι
    rw [hj]
    exact (fullVertexImage_equivalence _
      (printedYonedaEmbedding_isFullyFaithful A)).categoricalEquivalences
  · have he : simplicialRightConeFunctor.map (m x) ≫ linkEvaluation (printedYonedaEmbedding A)
        (SSet.const (P.ι.app (op ⦋0⦌) x)) = linkEvaluation j (SSet.const x) ≫ P.ι :=
      linkPostcomp_evaluation _ _
    rw [← he]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (m x)) _).1
      (isColimitDiagram_printedYonedaDensityCone A _)
  · have := printedYonedaDensityIndex_degreewiseSmall A (P.ι.app (op ⦋0⦌) x)
    intro d
    exact small_of_injective (((asIso (m x)).app d).toEquiv.injective)

/-- The restriction of a functor which preserves small colimits to a full subcategory containing
the representable presheaves is a left Kan extension along the Yoneda embedding. -/
private theorem isColimitDiagram_linkEvaluation_lift
    {Q : ObjectProperty (printedPresheaves A).HomotopyCategory}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
      (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1})}
    (hj : j ≫ (fullSubcategory (printedPresheaves A) Q).ι = printedYonedaEmbedding A)
    (hF : PreservesColimitsIndexedBy smallShapes.{u, u + 2} F)
    (x : (Up.obj (fullSubcategory (printedPresheaves A) Q : SSet.{u + 1})) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (Up.map j) (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
      Up.map (fullSubcategory (printedPresheaves A) Q).ι ≫ F) := by
  obtain ⟨x⟩ := x
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  obtain ⟨-, h⟩ := fullSubcategory_density hj
  have := isIso_liftComma.{u + 1, u + 2} j x
  refine (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (liftComma.{u + 1, u + 2} j x)) _).2 ?_
  change IsColimitDiagram (simplicialJoinBifunctor.map (liftComma.{u + 1, u + 2} j x ×ₘ 𝟙 Δ[0]) ≫
    linkEvaluation (Up.map j) (SSet.const (ULift.up x)) ≫ Up.map _ ≫ F)
  rw [liftComma_evaluation_assoc]
  exact IsGeneratedCocompletion.isColimitDiagram_liftCone_comp (h x).2 (h x).1 hF

/-! ### The subcategory generated by the localized representable presheaves -/

private theorem isEquivalenceEdge_of_comp_ι {X : SSet.{v}} [X.Quasicategory]
    {Q : ObjectProperty X.HomotopyCategory}
    {f : (Δ[1] : SSet.{v}) ⟶ (fullSubcategory X Q : SSet.{v})}
    (h : IsEquivalenceEdge (f ≫ (fullSubcategory X Q).ι)) : IsEquivalenceEdge f := by
  let : (fullSubcategory X Q : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  let := ff.full
  let := ff.faithful
  have hm : IsIso ((mapHomotopyCategory (fullSubcategory X Q).ι).map
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))) :=
    isIso_homMk_of_edge_eq _ ((Edge.mk' (SSet.yonedaEquiv f)).map (fullSubcategory X Q).ι)
      (SSet.yonedaEquiv_comp f _) h
  exact isIso_of_reflects_iso _ (mapHomotopyCategory (fullSubcategory X Q).ι)

/-- The full subcategory of the local presheaves. -/
private abbrev locals (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) :
    (printedPresheaves A).Subcomplex :=
  fullSubcategory (printedPresheaves A)
    (fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x))

variable {𝒦 : ObjectProperty SSet.{u + 1}}

private theorem admits_locals (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K)
    (hL : IsQuasicategoryLeftAdjoint L (locals S).ι) :
    AdmitsColimitsIndexedBy 𝒦 (locals S : SSet.{u + 1}) := by
  intro K hK d
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let : (locals S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨t, ht, htc⟩ := admits_presheaves h𝒦 hK (d ≫ (locals S).ι)
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have h : AreHomotopic (simplicialRightConeDiagram.app K ≫ t ≫ L) d := by
    have := (areHomotopic_ι_comp_reflector hL).comp_left d
    rw [← Category.assoc, ht, Category.assoc]
    rwa [Category.comp_id] at this
  obtain ⟨q, hq, htq⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) _ h
  exact ⟨q, hq, (isColimitDiagram_iff_of_areHomotopic htq).1 (hL.isColimitDiagram_comp _ htc)⟩

/-- The localization carries the diagrams in `R` to colimit diagrams. -/
private theorem carriesToColimits_reflector (hS : PresentsRelations R S)
    (hL : IsQuasicategoryLeftAdjoint L (locals S).ι) :
    CarriesToColimits R (printedYonedaEmbedding A ≫ L) := by
  let : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  let : (locals S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  intro K p hp
  obtain ⟨f, hf, c, hc, hm⟩ := hS.complete _ hp
  rw [← Category.assoc]
  refine (LocalizationMorphismColimits.isColimitDiagram_iff_test _).2 fun z ↦ ?_
  refine (LocalizationMorphismColimits.sectionSpaceRestriction_map_iff_of_leftAdjoint hL hc
    hm.diagram_eq z).1 ?_
  exact (hm.sectionSpaceRestriction_iff hc _).2
    ((mem_fullSubcategory_obj_zero _ _).1 z.property f hf)

end RelationLocalization

end

end HigherToposTheory
