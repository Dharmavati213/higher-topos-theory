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

end RelationLocalization

end

end HigherToposTheory
