module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import HigherToposTheory.Chapter2.CoherentNerveRightMapping

/-!
# The counit of the topological nerve

The actual CG realization and singular adjunction extends to enriched
categories. Composing with coherent realization gives the left adjoint of
the existing topological nerve in a common object and Hom universe. This
identifies the topological counit in [HTT §2.2, p. 72](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=90)
and gives the pairwise criterion for
[Theorem 1.1.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43).

It also passes full faithfulness and essential surjectivity (Definition 1.2.10.1) from a map of
simplicial sets f to the functor |C[f]| of topological categories, one of the passages of
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61). These two
statements belong next to `SimplicialMap.isCategoricalEquivalence_iff_topological`, but they are
stated with `topologicalCoherentRealization`, which is defined here, and this module imports
`HigherToposTheory.Chapter1.GeometricEnrichedComparison`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "R" => cgGeometricRealization
local notation "S" => cgSingular
local notation "η" => cgGeometricRealizationAdjunction.unit
local notation "ε₀" => cgGeometricRealizationAdjunction.counit

/-- CG realization on small simplicial categories, retaining the objects. -/
@[expose]
def cgRealizationEnrichmentFunctor : SmallSimplicialCategory.{u} ⥤ TopologicalCategory.{u, u} where
  obj C := cgRealizationEnrichment C
  map F := cgRealizationEnrichedFunctor F
  map_id _ := enrichedFunctorTransport_id R
  map_comp _ _ := enrichedFunctorTransport_comp R _ _

/-- Singular enrichment on small topological categories, retaining the objects. -/
@[expose]
def cgSingularEnrichmentFunctor : TopologicalCategory.{u, u} ⥤ SmallSimplicialCategory.{u} where
  obj C := EnrichedCat.of SSet.{u} (singularEnrichment C)
  map {C D} F := enrichedFunctorTransport (C := C) (D := D) S F
  map_id C := enrichedFunctorTransport_id (C := C) S
  map_comp {C D E} F G := enrichedFunctorTransport_comp (C := C) (D := D) (B := E) S F G

/-- The actual CG counit on the original enriched Hom spaces. -/
@[expose]
def cgEnrichmentCounit (C : TopologicalCategory.{u, v}) :
    cgRealizationEnrichment (singularEnrichment C) ⟶ C where
  obj x := x
  map x y := (ε₀).app ((show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y))
  map_id x := by
    change C at x
    let i := eId CompactlyGeneratedWeakHausdorff.{u} x
    change (ε R ≫ (R).map (ε S ≫ (S).map i)) ≫ (ε₀).app _ = i
    rw [Functor.map_comp, ← Category.assoc (ε R), ← comp_ε]
    change (ε (S ⋙ R) ≫ (S ⋙ R).map i) ≫ (ε₀).app _ = i
    rw [Category.assoc, (ε₀).naturality, ← Category.assoc, NatTrans.IsMonoidal.unit]
    exact Category.id_comp _
  map_comp x y z := by
    change C at x y z
    let a := x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y
    let b := y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z
    let m := eComp CompactlyGeneratedWeakHausdorff.{u} x y z
    change (μ R _ _ ≫ (R).map (μ S a b ≫ (S).map m)) ≫ (ε₀).app _ =
      ((ε₀).app a ⊗ₘ (ε₀).app b) ≫ m
    rw [Functor.map_comp, ← Category.assoc (μ R _ _), ← comp_μ]
    change (μ (S ⋙ R) a b ≫ (S ⋙ R).map m) ≫ (ε₀).app _ = _
    rw [Category.assoc, (ε₀).naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor]
    exact congrArg (fun f => f ≫ m) (Category.comp_id _)

/-- The adjunction of the actual enriched functors, with the original base
unit and counit on each Hom. -/
@[expose]
def cgEnrichmentAdjunction : cgRealizationEnrichmentFunctor.{u} ⊣ cgSingularEnrichmentFunctor.{u} where
  unit :=
    { app C := cgEnrichmentUnit C
      naturality _ _ F := (cgEnrichmentUnit_naturality F).symm }
  counit :=
    { app C := cgEnrichmentCounit C
      naturality C D F := by
        refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ => rfl) ?_
        intro x y
        let f := F.map (show C from x) (show C from y)
        change (((S ⋙ R).map f) ≫ (ε₀).app _) ≫ 𝟙 _ = (ε₀).app _ ≫ f
        exact (Category.comp_id _).trans ((ε₀).naturality f) }
  left_triangle_components C := by
    refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ => rfl) ?_
    intro x y
    let a := (show C from x) ⟶[SSet.{u}] (show C from y)
    change ((R).map ((η).app a) ≫ (ε₀).app ((R).obj a)) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    exact cgGeometricRealizationAdjunction.left_triangle_components a
  right_triangle_components C := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) ?_
    intro x y
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y)
    change ((η).app ((S).obj a) ≫ (S).map ((ε₀).app a)) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    exact cgGeometricRealizationAdjunction.right_triangle_components a

/-- Realize the coherent simplicial Hom objects in CG. -/
abbrev topologicalCoherentRealization : SSet.{u} ⥤ TopologicalCategory.{u, u} :=
  coherentRealization ⋙ cgRealizationEnrichmentFunctor

namespace SimplicialMap

/-- A map of simplicial sets is fully faithful exactly when its realized coherent realization
|C[f]| is fully faithful as a functor of topological categories (HTT Remark 1.2.10.2). -/
theorem isFullyFaithful_iff_topological {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsFullyFaithful f ↔
      TopologicalCategory.IsFullyFaithful (topologicalCoherentRealization.map f) :=
  (SimplicialFunctor.cgRealizationEnrichedFunctor_iff (coherentRealization.map f)).1

/-- A map of simplicial sets is essentially surjective exactly when its realized coherent
realization |C[f]| is essentially surjective as a functor of topological categories
(HTT Remark 1.2.10.2). -/
theorem isEssentiallySurjective_iff_topological {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsEssentiallySurjective f ↔
      TopologicalCategory.IsEssentiallySurjective (topologicalCoherentRealization.map f) :=
  (isEssentiallySurjective_iff f).trans
    (SimplicialFunctor.cgRealizationEnrichedFunctor_iff (coherentRealization.map f)).2

end SimplicialMap

/-- The Book's topological nerve is right adjoint to realized coherent realization.
Its object and morphism actions are those of the simplicial nerve after singular enrichment. -/
@[expose]
def topologicalCoherentRealizationAdjunction :
    topologicalCoherentRealization.{u} ⊣ topologicalNerveFunctor.{u, u} := by
  change topologicalCoherentRealization.{u} ⊣ cgSingularEnrichmentFunctor.{u} ⋙ simplicialNerveFunctor.{u}
  exact coherentRealizationAdjunction.comp cgEnrichmentAdjunction

/-- The counit is the realization of the simplicial counit followed by the
original enriched CG counit. -/
theorem topologicalCoherentRealizationCounit_app (C : TopologicalCategory.{u, u}) :
    topologicalCoherentRealizationAdjunction.counit.app C =
      cgRealizationEnrichmentFunctor.map
        (coherentRealizationAdjunction.counit.app (cgSingularEnrichmentFunctor.obj C)) ≫
      cgEnrichmentCounit C :=
  Adjunction.comp_counit_app coherentRealizationAdjunction cgEnrichmentAdjunction C

open RightMappingComparison

local notation "v" =>
  (coherentRealizationObjectsIso :
    coherentRealization ⋙ RightMappingComparison.objects ≅ RightMappingComparison.vertices)
local notation "vertexOf" => vertex coherentRealization v

/-- Vertices of the actual topological nerve are the original objects. -/
def topologicalNerveVertexEquiv (C : TopologicalCategory.{u, u}) : (topologicalNerve C) _⦋0⦌ ≃ C :=
  coherentNerveVertexEquiv (cgSingularEnrichmentFunctor.obj C)

/-- The realized vertex maps to the original object under the actual counit. -/
theorem topologicalCoherentRealizationCounit_obj (C : TopologicalCategory.{u, u})
    (x : (topologicalNerve C) _⦋0⦌) :
    (topologicalCoherentRealizationAdjunction.counit.app C).obj (vertexOf x) =
      topologicalNerveVertexEquiv C x :=
  (coherentNerveVertexEquiv_apply (C := cgSingularEnrichmentFunctor.obj C) x).symm

/-- On the chosen pair the actual topological counit applies realization to
the simplicial counit Hom map and then evaluates the singular complex. -/
theorem topologicalCoherentRealizationCounit_map (C : TopologicalCategory.{u, u})
    (x y : (topologicalNerve C) _⦋0⦌) :
    (topologicalCoherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y) =
      (R).map ((coherentRealizationAdjunction.counit.app (cgSingularEnrichmentFunctor.obj C)).map
          (vertexOf x) (vertexOf y)) ≫
        (ε₀).app (((topologicalCoherentRealizationAdjunction.counit.app C).obj (vertexOf x))
          ⟶[CompactlyGeneratedWeakHausdorff.{u}]
          ((topologicalCoherentRealizationAdjunction.counit.app C).obj (vertexOf y))) := by
  unfold topologicalCoherentRealizationAdjunction
  simp only [Adjunction.comp, Adjunction.mk']
  rfl

/-- For each original pair, the map of HTT Theorem 1.1.5.13 is a weak homotopy
equivalence precisely when its strict right mapping comparison is a geometric
weak equivalence. The marks are the actual nerve vertices of the given objects. -/
theorem topologicalCoherentRealizationCounit_weakEquivalence_iff_rightMappingComparison
    (C : TopologicalCategory.{u, u}) (X Y : C) :
    let x := (topologicalNerveVertexEquiv C).symm X
    let y := (topologicalNerveVertexEquiv C).symm Y
    cgWeakEquivalences
        ((topologicalCoherentRealizationAdjunction.counit.app C).map (vertexOf x) (vertexOf y)) ↔
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingComparison x y) := by
  intro x y
  let D := cgSingularEnrichmentFunctor.obj C
  let F := coherentRealizationAdjunction.counit.app D
  let f := F.map (vertexOf x) (vertexOf y)
  let e := (ε₀).app ((show C from F.obj (vertexOf x)) ⟶[CompactlyGeneratedWeakHausdorff.{u}]
    (show C from F.obj (vertexOf y)))
  have he := (cgWeakEquivalences_iff e).mp (cgGeometricRealization_counit_weakEquivalence _)
  have : (coherentNerveVertexEquiv D x ⟶[SSet.{u}] coherentNerveVertexEquiv D y).KanComplex :=
    singularEnrichmentHom_kanComplex C (coherentNerveVertexEquiv D x) (coherentNerveVertexEquiv D y)
  have h := coherentNerveCounit_geometricWeakEquivalence_iff_rightMappingComparison (C := D) x y
  rw [topologicalCoherentRealizationCounit_map]
  change cgWeakEquivalences ((R).map f ≫ e) ↔ _
  calc
    cgWeakEquivalences ((R).map f ≫ e) ↔ cgWeakEquivalences ((R).map f) := by
      rw [cgWeakEquivalences_iff, cgWeakEquivalences_iff]
      exact he.comp_left_iff (cgContinuousMap ((R).map f))
    _ ↔ simplicialGeometricWeakEquivalences f := cgGeometricRealization_weakEquivalence_iff f
    _ ↔ _ := h

end

end HigherToposTheory
