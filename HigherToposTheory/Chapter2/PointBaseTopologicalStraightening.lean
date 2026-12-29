module

public import HigherToposTheory.Chapter2.PointBaseStraightening
public import HigherToposTheory.Chapter2.TopologicalNerveCounit

/-!
# Topological functors from the collapsed cone

The realized right mapping weight classifies topological functors from the actual
collapsed cone once the images of the collapsed vertex and the apex are specified.
This gives the map representation step in the forward sphere clause of
[HTT Proposition 5.3.1.15, printed p. 384](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402).
-/

public section

open CategoryTheory EnrichedCategory
open LeanFormalizations.Quasicategories (rightMappingCone)
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial MonoidalCategory

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "R" => cgGeometricRealization
local notation "S" => cgSingular
local notation "adj" => cgGeometricRealizationAdjunction
local notation "vertexOf" => vertex coherentRealization coherentRealizationObjectsIso

/-- The object coming from the collapsed base in the actual topological coherent cone. -/
abbrev pointBaseTopologicalSource (X : SSet.{u}) :
    topologicalCoherentRealization.obj (rightMappingCone X) := vertexOf (pointBaseSource X)

/-- The apex object in the actual topological coherent cone. -/
abbrev pointBaseTopologicalTarget (X : SSet.{u}) :
    topologicalCoherentRealization.obj (rightMappingCone X) := vertexOf (pointBaseTarget X)

/-- CG-enriched functors from the actual collapsed cone with prescribed object images. -/
abbrev PointBaseMarkedTopologicalFunctor (X : SSet.{u}) {C : TopologicalCategory.{u, v}} (a b : C) :=
  { F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (topologicalCoherentRealization.obj (rightMappingCone X)) C //
    F.obj (pointBaseTopologicalSource X) = a ∧ F.obj (pointBaseTopologicalTarget X) = b }

/-- The continuous Hom map of a CG-enriched functor with prescribed images of the endpoints. -/
@[expose] def TopologicalCategory.markedHomMap {C : TopologicalCategory.{u, v}}
    {D : TopologicalCategory.{u, w}} (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    {x y : C} {a b : D} (hx : F.obj x = a) (hy : F.obj y = b) :
    (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ⟶ (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b) :=
  F.map x y ≫ eqToHom (by rw [hx, hy])

private def smallMarkedEquiv (X : SSet.{u}) {C : TopologicalCategory.{u, u}} (a b : C) :
    PointBaseMarkedTopologicalFunctor X a b ≃
      ((R).obj (rightMappingRealization.obj X) ⟶ (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)) :=
  ((cgEnrichmentAdjunction.homEquiv (coherentRealization.obj (rightMappingCone X)) C).subtypeEquiv
    (fun _ => Iff.rfl)).trans
      ((pointBaseMarkedFunctorEquiv X (show cgSingularEnrichmentFunctor.obj C from a)
        (show cgSingularEnrichmentFunctor.obj C from b)).trans ((adj).homEquiv _ _).symm)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem smallMarkedEquiv_apply (X : SSet.{u}) {C : TopologicalCategory.{u, u}} (a b : C)
    (F : PointBaseMarkedTopologicalFunctor X a b) :
    smallMarkedEquiv X a b F =
      (R).map (pointBaseStraighteningComparison X) ≫
        TopologicalCategory.markedHomMap F.val F.property.1 F.property.2 := by
  obtain ⟨F, hx, hy⟩ := F
  subst a b
  let x := pointBaseTopologicalSource X
  let y := pointBaseTopologicalTarget X
  let a := F.obj x
  let b := F.obj y
  let Y := a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b
  let e := (adj).homEquiv (rightMappingRealization.obj X) Y
  let G : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
      (C := cgSingularEnrichmentFunctor.obj C)
      (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X)) a b :=
    ⟨(cgEnrichmentAdjunction.homEquiv (coherentRealization.obj (rightMappingCone X)) C) F, rfl, rfl⟩
  let k := pointBaseStraighteningComparison X
  apply e.injective
  change e (e.symm (pointBaseMarkedFunctorEquiv X (C := cgSingularEnrichmentFunctor.obj C) a b G)) =
    e ((R).map k ≫ (F.map x y ≫ 𝟙 Y))
  rw [e.apply_symm_apply, pointBaseMarkedFunctorEquiv_apply]
  calc
    k ≫ homMap G.val G.property.1 G.property.2 =
        k ≫ ((adj).unit.app _ ≫ (S).map (F.map x y)) := by
      change k ≫ (((adj).unit.app _ ≫ (S).map (F.map x y)) ≫ 𝟙 _) = _
      rw [Category.comp_id]
    _ = e ((R).map k ≫ (F.map x y ≫ 𝟙 Y)) := by
      change k ≫ ((adj).homEquiv _ _ (F.map x y)) = _
      rw [Category.comp_id]
      exact ((adj).homEquiv_naturality_left k (F.map x y)).symm

private abbrev coherentCone (X : SSet.{u}) := coherentRealization.obj (rightMappingCone X)

-- The existing simplicial classification supplies the two labels of the actual cone.
private def coneLabels (X : SSet.{u}) :
    LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
      (C := SimplicialWalkingArrow.asSCat (rightMappingRealization.obj X))
      (vertexOf (pointBaseSource X)) (vertexOf (pointBaseTarget X))
      (SimplicialWalkingArrow.source (rightMappingRealization.obj X))
      (SimplicialWalkingArrow.target (rightMappingRealization.obj X)) :=
  (pointBaseMarkedFunctorEquiv X (C := SimplicialWalkingArrow.asSCat (rightMappingRealization.obj X))
    (SimplicialWalkingArrow.source (rightMappingRealization.obj X))
    (SimplicialWalkingArrow.target (rightMappingRealization.obj X))).symm (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private theorem coneCover (X : SSet.{u}) (x : coherentCone X) :
    x = vertexOf (pointBaseSource X) ∨ x = vertexOf (pointBaseTarget X) := by
  let a := vertexOf (pointBaseSource X)
  let b := vertexOf (pointBaseTarget X)
  let k := pointBaseStraighteningComparison X
  let i := (SimplicialWalkingArrow.markedFunctorEquiv (rightMappingRealization.obj X) a b).symm k
  let j := coneLabels X
  let F : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor (A := coherentCone X) a b a b :=
    ⟨j.val.comp SSet.{u} i.val, (congrArg i.val.obj j.property.1).trans i.property.1,
      (congrArg i.val.obj j.property.2).trans i.property.2⟩
  let I : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor (A := coherentCone X) a b a b :=
    ⟨EnrichedFunctor.id SSet.{u} _, rfl, rfl⟩
  have hF : F = I := by
    apply (pointBaseMarkedFunctorEquiv X a b).injective
    change k ≫ homMap F.val F.property.1 F.property.2 = k ≫ (𝟙 _ ≫ 𝟙 _)
    rw [← homMap_comp (F := j.val) (G := i.val) rfl j.property.1 j.property.2 i.property.1 i.property.2,
      ← Category.assoc]
    have hj : k ≫ homMap j.val j.property.1 j.property.2 = 𝟙 _ :=
      (pointBaseMarkedFunctorEquiv X _ _).apply_symm_apply _
    rw [hj, Category.id_comp, Category.id_comp]
    exact (SimplicialWalkingArrow.markedFunctorEquiv_apply _ a b i).symm.trans
      ((SimplicialWalkingArrow.markedFunctorEquiv _ a b).apply_symm_apply _)
  have hx : i.val.obj (j.val.obj x) = x := congrArg (fun G => G.val.obj x) hF
  rcases (SimplicialWalkingArrow.markedShape (rightMappingRealization.obj X)).cover (j.val.obj x)
    with h | h
  · exact Or.inl (hx.symm.trans ((congrArg i.val.obj h).trans i.property.1))
  · exact Or.inr (hx.symm.trans ((congrArg i.val.obj h).trans i.property.2))

-- Restriction along the function of labels retains the original Hom objects and composition.
private def labeledTarget {A : Type u} {C : TopologicalCategory.{u, v}} (f : A → C) :
    TopologicalCategory.{u, u} where
  Obj := A
  enrichment :=
    { Hom := fun x y => f x ⟶[CompactlyGeneratedWeakHausdorff.{u}] f y
      id := fun x => eId CompactlyGeneratedWeakHausdorff.{u} (f x)
      comp := fun x y z => eComp CompactlyGeneratedWeakHausdorff.{u} (f x) (f y) (f z)
      id_comp := fun x y => e_id_comp CompactlyGeneratedWeakHausdorff.{u} (f x) (f y)
      comp_id := fun x y => e_comp_id CompactlyGeneratedWeakHausdorff.{u} (f x) (f y)
      assoc := fun x y z t => e_assoc CompactlyGeneratedWeakHausdorff.{u} (f x) (f y) (f z) (f t) }

private def labeledTargetFunctor {A : Type u} {C : TopologicalCategory.{u, v}} (f : A → C) :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (labeledTarget f) C where
  obj := f
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp CompactlyGeneratedWeakHausdorff.{u} (f x) (f y) (f z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} (f x) (f y) (f z)
    simp only [Category.comp_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]

private def liftToLabeledTarget {A : Type u} {D : TopologicalCategory.{u, u}}
    {C : TopologicalCategory.{u, v}} {f : A → C} (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} D C)
    (label : D → labeledTarget f) (h : F.obj = fun x => f (label x)) :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} D (labeledTarget f) := by
  rcases F with ⟨obj, map, hi, hc⟩
  change obj = _ at h
  subst obj
  exact ⟨label, map, hi, hc⟩

private theorem liftToLabeledTarget_obj {A : Type u} {D : TopologicalCategory.{u, u}}
    {C : TopologicalCategory.{u, v}} {f : A → C} (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} D C)
    (label : D → labeledTarget f) (h : F.obj = fun x => f (label x)) (x : D) :
    (liftToLabeledTarget F label h).obj x = label x := by
  rcases F with ⟨obj, map, hi, hc⟩
  change obj = _ at h
  subst obj
  rfl

private theorem liftToLabeledTarget_comp {A : Type u} {D : TopologicalCategory.{u, u}}
    {C : TopologicalCategory.{u, v}} {f : A → C} (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} D C)
    (label : D → labeledTarget f) (h : F.obj = fun x => f (label x)) :
    (liftToLabeledTarget F label h).comp CompactlyGeneratedWeakHausdorff.{u}
      (labeledTargetFunctor f) = F := by
  rcases F with ⟨obj, map, hi, hc⟩
  change obj = _ at h
  subst obj
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ => rfl) fun x y => ?_
  change (map x y ≫ 𝟙 _) ≫ 𝟙 _ = map x y
  simp only [Category.comp_id]

private def pickMarked {C : TopologicalCategory.{u, v}} (X : SSet.{u}) (a b : C) :
    SimplicialWalkingArrow (rightMappingRealization.obj X) → C :=
  fun label => if (show ULift Bool from label).down then b else a

private def toActualTarget {X : SSet.{u}} {C : TopologicalCategory.{u, v}} (a b : C)
    (F : PointBaseMarkedTopologicalFunctor X
      (C := labeledTarget (pickMarked X a b)) ⟨false⟩ ⟨true⟩) :
    PointBaseMarkedTopologicalFunctor X a b :=
  ⟨F.val.comp CompactlyGeneratedWeakHausdorff.{u} (labeledTargetFunctor (pickMarked X a b)),
    congrArg (pickMarked X a b) F.property.1, congrArg (pickMarked X a b) F.property.2⟩

private theorem toActualTarget_homMap {X : SSet.{u}} {C : TopologicalCategory.{u, v}} (a b : C)
    (F : PointBaseMarkedTopologicalFunctor X
      (C := labeledTarget (pickMarked X a b)) ⟨false⟩ ⟨true⟩) :
    TopologicalCategory.markedHomMap (toActualTarget a b F).val
        (toActualTarget a b F).property.1 (toActualTarget a b F).property.2 =
      TopologicalCategory.markedHomMap F.val F.property.1 F.property.2 := by
  change (F.val.map _ _ ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  rfl

private theorem toActualTarget_surjective {X : SSet.{u}} {C : TopologicalCategory.{u, v}} (a b : C) :
    Function.Surjective (toActualTarget (X := X) a b) := by
  intro F
  let label : topologicalCoherentRealization.obj (rightMappingCone X) →
      labeledTarget (pickMarked X a b) := (coneLabels X).val.obj
  have h : F.val.obj = fun x => pickMarked X a b (label x) := by
    funext x
    rcases coneCover X x with hx | hx
    · change x = pointBaseTopologicalSource X at hx
      subst x
      rw [F.property.1, show label (pointBaseTopologicalSource X) = ⟨false⟩ from (coneLabels X).property.1]
      rfl
    · change x = pointBaseTopologicalTarget X at hx
      subst x
      rw [F.property.2, show label (pointBaseTopologicalTarget X) = ⟨true⟩ from (coneLabels X).property.2]
      rfl
  let G := liftToLabeledTarget F.val label h
  refine ⟨⟨G, (liftToLabeledTarget_obj F.val label h _).trans (coneLabels X).property.1,
    (liftToLabeledTarget_obj F.val label h _).trans (coneLabels X).property.2⟩, ?_⟩
  exact Subtype.ext (liftToLabeledTarget_comp F.val label h)

/-- Actual marked topological functors from the collapsed cone correspond to continuous maps
from the realized right mapping weight into the specified target Hom. The object universe of the
target is independent of the universe of its Hom spaces. -/
@[expose] def pointBaseMarkedTopologicalFunctorEquiv (X : SSet.{u})
    {C : TopologicalCategory.{u, v}} (a b : C) :
    PointBaseMarkedTopologicalFunctor X a b ≃
      ((R).obj (rightMappingRealization.obj X) ⟶ (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)) :=
  Equiv.ofBijective
    (fun F => (R).map (pointBaseStraighteningComparison X) ≫
      TopologicalCategory.markedHomMap F.val F.property.1 F.property.2) (by
    let E := smallMarkedEquiv X (C := labeledTarget (pickMarked X a b)) ⟨false⟩ ⟨true⟩
    have h (G : PointBaseMarkedTopologicalFunctor X
        (C := labeledTarget (pickMarked X a b)) ⟨false⟩ ⟨true⟩) :
        (R).map (pointBaseStraighteningComparison X) ≫
          TopologicalCategory.markedHomMap (toActualTarget a b G).val
            (toActualTarget a b G).property.1 (toActualTarget a b G).property.2 = E G := by
      rw [toActualTarget_homMap]
      exact (smallMarkedEquiv_apply X _ _ _).symm
    constructor
    · intro F₁ F₂ e
      obtain ⟨G₁, rfl⟩ := toActualTarget_surjective a b F₁
      obtain ⟨G₂, rfl⟩ := toActualTarget_surjective a b F₂
      exact congrArg (toActualTarget a b) (E.injective ((h G₁).symm.trans (e.trans (h G₂))))
    · intro k
      exact ⟨toActualTarget a b (E.symm k), (h _).trans (E.apply_symm_apply k)⟩)

/-- The classification takes the realized comparison followed by the actual marked Hom map. -/
theorem pointBaseMarkedTopologicalFunctorEquiv_apply (X : SSet.{u})
    {C : TopologicalCategory.{u, v}} (a b : C) (F : PointBaseMarkedTopologicalFunctor X a b) :
    pointBaseMarkedTopologicalFunctorEquiv X a b F =
      (R).map (pointBaseStraighteningComparison X) ≫
        TopologicalCategory.markedHomMap F.val F.property.1 F.property.2 :=
  rfl

/-- A continuous map is recovered exactly from the functor it classifies. -/
theorem pointBaseMarkedTopologicalFunctorEquiv_symm_apply (X : SSet.{u})
    {C : TopologicalCategory.{u, v}} (a b : C)
    (k : (R).obj (rightMappingRealization.obj X) ⟶ (a ⟶[CompactlyGeneratedWeakHausdorff.{u}] b)) :
    let F := (pointBaseMarkedTopologicalFunctorEquiv X a b).symm k
    (R).map (pointBaseStraighteningComparison X) ≫
        TopologicalCategory.markedHomMap F.val F.property.1 F.property.2 = k :=
  (pointBaseMarkedTopologicalFunctorEquiv X a b).apply_symm_apply k

/-- Postcompose with an actual topological enriched functor, retaining both marked images. -/
@[expose] def PointBaseMarkedTopologicalFunctor.postcompose {X : SSet.{u}}
    {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}} {a b : C}
    (F : PointBaseMarkedTopologicalFunctor X a b)
    (G : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    PointBaseMarkedTopologicalFunctor X (G.obj a) (G.obj b) :=
  ⟨F.val.comp CompactlyGeneratedWeakHausdorff.{u} G, congrArg G.obj F.property.1, congrArg G.obj F.property.2⟩

/-- Classification commutes with actual enriched postcomposition on the marked Hom. -/
theorem pointBaseMarkedTopologicalFunctorEquiv_postcompose {X : SSet.{u}}
    {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}} {a b : C}
    (F : PointBaseMarkedTopologicalFunctor X a b)
    (G : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    pointBaseMarkedTopologicalFunctorEquiv X (G.obj a) (G.obj b) (F.postcompose G) =
      pointBaseMarkedTopologicalFunctorEquiv X a b F ≫ G.map a b := by
  obtain ⟨F, hx, hy⟩ := F
  subst a b
  rw [pointBaseMarkedTopologicalFunctorEquiv_apply, pointBaseMarkedTopologicalFunctorEquiv_apply]
  let f : (R).obj (pointBaseStraightening X) ⟶ _ :=
    F.map (pointBaseTopologicalSource X) (pointBaseTopologicalTarget X)
  let g : (F.obj (pointBaseTopologicalSource X) ⟶[CompactlyGeneratedWeakHausdorff.{u}]
      F.obj (pointBaseTopologicalTarget X)) ⟶ _ :=
    G.map (F.obj (pointBaseTopologicalSource X)) (F.obj (pointBaseTopologicalTarget X))
  let k := (R).map (pointBaseStraighteningComparison X)
  change k ≫ (f ≫ g) ≫ 𝟙 _ = (k ≫ f ≫ 𝟙 _) ≫ g
  rw [Category.comp_id (f ≫ g), Category.comp_id f]
  exact (Category.assoc k f g).symm

end

end HigherToposTheory
