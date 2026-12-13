module

public import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
public import HigherToposTheory.Chapter1.TopologicalEquivalenceCriterion
public import HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory

/-!
# Ordinary homotopy categories under singular enrichment

For [HTT Remark 1.2.10.2, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the actual singular enrichment gives the same ordinary homotopy category as the
original topological enrichment. The comparison evaluates singular vertices at
their corresponding points. The monoidal comparisons of the actual singular
functor send its unit and tensor to the unit point and the pair of points.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory CartesianMonoidalCategory SSet Simplicial Opposite
open Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u v w

namespace HigherToposTheory.TopologicalCategory
noncomputable section

local notation "S" => cgSingular

/-- A vertex of the actual singular simplicial set is a point of the original space. -/
def singularVertexEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) : ((S).obj X) _⦋0⦌ ≃ X.obj :=
  ((cgSingularIso.app X).app (op ⦋0⦌)).toEquiv.trans TopCat.toSSetObj₀Equiv

private def singularComponentEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) : ((S).obj X).π₀ ≃ ZerothHomotopy X.obj :=
  (π₀Functor.mapIso (cgSingularIso.app X)).toEquiv.trans TopCat.zerothHomotopyEquiv.symm

private theorem singularComponentEquiv_mk {X : CompactlyGeneratedWeakHausdorff.{u}} (p : ((S).obj X) _⦋0⦌) :
    singularComponentEquiv X (π₀.mk p) = ZerothHomotopy.mk (singularVertexEquiv X p) := by
  change TopCat.zerothHomotopyEquiv.symm (mapπ₀ (cgSingularIso.hom.app X) (π₀.mk p)) = _
  rw [mapπ₀_mk]
  exact TopCat.zerothHomotopyEquiv_symm_mk _

private theorem singularVertex_naturality {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) (p : ((S).obj X) _⦋0⦌) :
    singularVertexEquiv Y (((S).map f).app _ p) = cgContinuousMap f (singularVertexEquiv X p) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cgSingularIso.hom.naturality f) (op ⦋0⦌)) p
  exact congrArg TopCat.toSSetObj₀Equiv h

private theorem singularVertex_pair {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (p : ((S).obj X) _⦋0⦌) (q : ((S).obj Y) _⦋0⦌) :
    singularVertexEquiv (X ⊗ Y) ((μ S X Y).app _ (p, q)) =
      (singularVertexEquiv X p, singularVertexEquiv Y q) := by
  let vertices : ((S).obj X ⊗ (S).obj Y) _⦋0⦌ := (p, q)
  have fst_vertices : ((S).map (fst X Y)).app _ ((μ S X Y).app _ vertices) = p :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Functor.Monoidal.μ_fst S X Y) (op ⦋0⦌)) vertices
  have snd_vertices : ((S).map (snd X Y)).app _ ((μ S X Y).app _ vertices) = q :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Functor.Monoidal.μ_snd S X Y) (op ⦋0⦌)) vertices
  apply Prod.ext
  · exact (singularVertex_naturality (fst X Y) _).symm.trans
      (congrArg (singularVertexEquiv X) fst_vertices)
  · exact (singularVertex_naturality (snd X Y) _).symm.trans
      (congrArg (singularVertexEquiv Y) snd_vertices)

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}

local notation "V" => CompactlyGeneratedWeakHausdorff

private theorem singularVertex_id (x : C) :
    singularVertexEquiv (x ⟶[V] x)
      ((eId SSet.{u} (show singularEnrichment C from x)).app _ PUnit.unit) = identityPoint x := by
  change singularVertexEquiv (x ⟶[V] x)
    (((S).map (eId V x)).app _ ((ε S).app _ PUnit.unit)) = _
  rw [singularVertex_naturality]
  exact congrArg (cgContinuousMap (eId V x)) (Subsingleton.elim _ PUnit.unit)

private theorem singularVertex_comp {x y z : C}
    (p : ((S).obj (x ⟶[V] y)) _⦋0⦌) (q : ((S).obj (y ⟶[V] z)) _⦋0⦌) :
    singularVertexEquiv (x ⟶[V] z)
      ((eComp SSet.{u} (show singularEnrichment C from x) y z).app _ (p, q)) =
        composePoints (singularVertexEquiv (x ⟶[V] y) p) (singularVertexEquiv (y ⟶[V] z) q) := by
  change singularVertexEquiv (x ⟶[V] z)
    (((S).map (eComp V x y z)).app _ ((μ S (x ⟶[V] y) (y ⟶[V] z)).app _ (p, q))) = _
  rw [singularVertex_naturality, singularVertex_pair]
  rfl

/-- A hom of the singular component category is a path component of the original hom space. -/
def singularHomEquiv (x y : C) :
    (of.{u} (show singularEnrichment C from x) ⟶ of.{u} (show singularEnrichment C from y)) ≃
      (toHo x ⟶ toHo y) :=
  (homEquiv (C := singularEnrichment C) x y).trans (singularComponentEquiv (x ⟶[V] y))

private theorem singularHomEquiv_homMk {x y : C} (p : ((S).obj (x ⟶[V] y)) _⦋0⦌) :
    singularHomEquiv x y (homMk p) = classOf (singularVertexEquiv (x ⟶[V] y) p) :=
  singularComponentEquiv_mk p

/-- From the components of the singular enrichment to the path components of the original
enrichment, with the same objects. -/
@[expose] def singularComponentComparison (C : TopologicalCategory.{u, v}) :
    ComponentCategory.{u} (singularEnrichment C) ⥤ HomotopyCategory C where
  obj x := toHo (show C from x)
  map {x y} f := singularHomEquiv (show C from x) (show C from y) f
  map_id x := by
    change singularHomEquiv (show C from x) (show C from x) (𝟙 (of.{u} _)) = 𝟙 (toHo x)
    rw [← homMk_id (C := singularEnrichment C) x, singularHomEquiv_homMk, singularVertex_id,
      classOf_identityPoint]
  map_comp {x y z} f g := by
    obtain ⟨p, rfl⟩ := homMk_surjective (C := singularEnrichment C) x y f
    obtain ⟨q, rfl⟩ := homMk_surjective (C := singularEnrichment C) y z g
    let a : C := x
    let b : C := y
    let c : C := z
    refine (congrArg (singularHomEquiv a c) (homMk_comp (C := singularEnrichment C) p q)).trans ?_
    refine (singularHomEquiv_homMk (x := a) (y := c) _).trans ?_
    refine (congrArg (classOf (x := a) (y := c))
      (singularVertex_comp (x := a) (y := b) (z := c) p q)).trans ?_
    refine (classOf_composePoints _ _).trans ?_
    exact congrArg₂ (· ≫ ·) (singularHomEquiv_homMk (x := a) (y := b) p).symm
      (singularHomEquiv_homMk (x := b) (y := c) q).symm

/-- The comparison sends an original singular hom vertex to the component of its point. -/
theorem singularComponentComparison_homMk {x y : C} (p : ((S).obj (x ⟶[V] y)) _⦋0⦌) :
    (singularComponentComparison C).map (homMk p) = classOf (singularVertexEquiv (x ⟶[V] y) p) :=
  singularHomEquiv_homMk p

/-- The ordinary comparison gives a bijection on every hom. -/
def singularComponentComparisonFullyFaithful (C : TopologicalCategory.{u, v}) :
    (singularComponentComparison C).FullyFaithful where
  preimage {x y} f := (singularHomEquiv (show C from x) (show C from y)).symm f
  map_preimage {x y} f := (singularHomEquiv (show C from x) (show C from y)).apply_symm_apply f
  preimage_map {x y} f := (singularHomEquiv (show C from x) (show C from y)).symm_apply_apply f

/-- The ordinary singular and path-component categories are equivalent. -/
theorem singularComponentComparison_isEquivalence (C : TopologicalCategory.{u, v}) :
    (singularComponentComparison C).IsEquivalence := by
  let fullyFaithful := singularComponentComparisonFullyFaithful C
  refine ⟨fullyFaithful.faithful, fullyFaithful.full, ⟨fun x ↦ ?_⟩⟩
  exact ⟨of.{u} (show singularEnrichment C from x), ⟨Iso.refl _⟩⟩

/-- The comparison intertwines the two ordinary functors on every arrow. -/
theorem singularComponentComparison_map (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    {x y : C} (f : of.{u} (show singularEnrichment C from x) ⟶ of.{u} (show singularEnrichment C from y)) :
    (singularComponentComparison D).map ((componentFunctor (enrichedFunctorTransport S F)).map f) =
      (pathComponentFunctor F).map ((singularComponentComparison C).map f) := by
  obtain ⟨p, rfl⟩ := homMk_surjective _ _ f
  rw [componentFunctor_map_homMk]
  change singularHomEquiv (F.obj x) (F.obj y) (homMk (((S).map (F.map x y)).app _ p)) =
    (pathComponentFunctor F).map (singularHomEquiv x y (homMk p))
  rw [singularHomEquiv_homMk, singularHomEquiv_homMk, pathComponentFunctor_map,
    singularVertex_naturality]

/-- Singular enrichment preserves and reflects the ordinary essential-surjectivity test. -/
theorem isEssentiallySurjective_iff_singular (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    IsEssentiallySurjective F ↔ SimplicialFunctor.IsEssentiallySurjective (enrichedFunctorTransport S F) := by
  constructor
  · intro h
    constructor
    intro y
    obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage (toHo (show D from y))
    exact ⟨of.{u} (show singularEnrichment C from x),
      ⟨(singularComponentComparisonFullyFaithful D).preimageIso i⟩⟩
  · intro h
    constructor
    intro y
    obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage (of.{u} (show singularEnrichment D from y))
    exact ⟨toHo (show C from x), ⟨(singularComponentComparison D).mapIso i⟩⟩

end
end HigherToposTheory.TopologicalCategory
