module

public import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
public import HigherToposTheory.Chapter1.TopologicalNerve
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
import LeanFormalizations.Quasicategories.EnrichedJoinExtension
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Nerves of ordinary categories with discrete enrichment

[HTT Example 1.1.5.8, printed p. 22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=40)
(April 9, 2017).

For the constant simplicial enrichment of a small category, the Book identifies simplicial
functors out of the thickened simplices with composable chains, and hence the simplicial nerve
with the ordinary nerve (`discreteSimplicialNerveIso`).

For the topological statement, give each hom set the discrete topology. Every singular
simplex of a discrete space is constant, because the topological simplex is connected. So the
simplicial functor that sends an arrow to its constant singular simplices is the identity on
objects and an isomorphism on hom objects. Postcomposition with it is therefore a bijection on
simplices of the simplicial nerves, and the topological nerve of the discrete enrichment is the
ordinary nerve as well.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open TopologicalCategory (discreteTopologicalCategory discreteSpace)

noncomputable section

local notation "S" => cgSingular
local notation "V" => CompactlyGeneratedWeakHausdorff

/-- The lax monoidal laws of the singular functor on composites of points. -/
private theorem singular_comp {A B T : CompactlyGeneratedWeakHausdorff.{u}}
    (p : 𝟙_ V ⟶ A) (q : 𝟙_ V ⟶ B) (m : A ⊗ B ⟶ T) :
    ε S ≫ (S).map ((λ_ (𝟙_ V)).inv ≫ (p ⊗ₘ q) ≫ m) =
      (λ_ (𝟙_ SSet.{u})).inv ≫ ((ε S ≫ (S).map p) ⊗ₘ (ε S ≫ (S).map q)) ≫
        μ S A B ≫ (S).map m := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ε_tensorHom_comp_μ_assoc,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp]

variable (C : Type u) [SmallCategory C]

/-- The singular enrichment of the discrete topological category. -/
private abbrev SingularDiscrete := singularEnrichment (discreteTopologicalCategory C)

/-- The point of a discrete hom space given by an arrow. -/
private abbrev arrowPoint {x y : C} (f : x ⟶ y) :
    𝟙_ V ⟶ ((show discreteTopologicalCategory C from x) ⟶[V]
      (show discreteTopologicalCategory C from y)) :=
  cgHom (ContinuousMap.const _ f)

/-- Each arrow regarded as a vertex of the singular complex of its discrete hom space. -/
private def arrowFunctor : C ⥤ ForgetEnrichment SSet.{u} (SingularDiscrete C) where
  obj x := ForgetEnrichment.of SSet.{u} (show SingularDiscrete C from x)
  map f := ForgetEnrichment.homOf SSet.{u} (ε S ≫ (S).map (arrowPoint C f))
  map_id x := ForgetEnrichment.homOf_eId SSet.{u} (C := SingularDiscrete C) x
  map_comp {x y z} f g := by
    rw [← ForgetEnrichment.homOf_comp]
    congr 1
    change _ = (λ_ _).inv ≫ (_ ⊗ₘ _) ≫ μ S _ _ ≫ (S).map
      (eComp V (show discreteTopologicalCategory C from x) y z)
    rw [← singular_comp]
    congr 2

/-- The simplicial functor from the constant enrichment to the singular enrichment of the
discrete topological category. It keeps the objects and sends each arrow to its constant
singular simplices. -/
def discreteSingularComparison :
    discreteSimplicialCategory (Cat.of C) ⟶
      EnrichedCat.of SSet.{u} (singularEnrichment (discreteTopologicalCategory C)) :=
  ordinaryFunctorEnriched (arrowFunctor C)

/-- A point of the topological simplex. -/
private def simplexPoint (n : SimplexCategory) : (cgSimplex.{u}.obj n).obj :=
  ULift.up (Convexity.StdSimplex.single 0)

/-- Every singular simplex of a discrete space is constant. -/
private theorem singular_discrete_const {n : SimplexCategory} {X : Type u}
    (σ : cgSimplex.{u}.obj n ⟶ discreteSpace X) (t : (cgSimplex.{u}.obj n).obj) :
    cgContinuousMap σ t = cgContinuousMap σ (simplexPoint n) := by
  obtain ⟨t⟩ := t
  let g : Convexity.StdSimplex ℝ (Fin (n.len + 1)) → TopCat.discrete.obj X :=
    fun s ↦ cgContinuousMap σ (ULift.up s)
  have hg : Continuous g := (cgContinuousMap σ).continuous.comp continuous_uliftUp
  exact (isPreconnected_range hg).subsingleton (Set.mem_range_self t)
    (Set.mem_range_self (Convexity.StdSimplex.single 0))

/-- On hom objects the comparison is an isomorphism of simplicial sets. -/
theorem isIso_discreteSingularComparison_map (x y : discreteSimplicialCategory (Cat.of C)) :
    IsIso ((discreteSingularComparison C).map x y) := by
  change C at x y
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro f g h
    have e := congrArg (fun σ : (cgSingular.obj (discreteSpace (x ⟶ y))).obj d ↦
      cgContinuousMap σ.down (simplexPoint d.unop)) h
    exact e
  · intro σ
    refine ⟨cgContinuousMap σ.down (simplexPoint d.unop), ?_⟩
    apply ULift.ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro t
    exact (singular_discrete_const σ.down t).symm

/-- Postcomposition with the comparison is a bijection on simplices of the simplicial nerves. -/
instance isIso_simplicialNerveFunctor_map_discreteSingularComparison :
    IsIso (simplicialNerveFunctor.map (discreteSingularComparison C)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro g h e
    exact (existsUnique_enrichedFactor (discreteSingularComparison C) (fun _ _ h ↦ h)
      (isIso_discreteSingularComparison_map C) (g.comp SSet.{u} (discreteSingularComparison C))
      (fun z ↦ ⟨g.obj z, rfl⟩)).unique rfl e.symm
  · intro F
    obtain ⟨g, hg, -⟩ := existsUnique_enrichedFactor (discreteSingularComparison C)
      (fun _ _ h ↦ h) (isIso_discreteSingularComparison_map C) F (fun z ↦ ⟨F.obj z, rfl⟩)
    exact ⟨g, hg⟩

/-- **HTT Example 1.1.5.8**, topological case: the topological nerve of a small category with
discrete hom spaces is its ordinary nerve. The isomorphism sends a composable chain to the
simplicial functor whose hom maps are constant at the singular simplices of the composites. -/
def discreteTopologicalNerveIso : nerve C ≅ topologicalNerve (discreteTopologicalCategory C) :=
  discreteSimplicialNerveIso C ≪≫
    @asIso _ _ _ _ (simplicialNerveFunctor.map (discreteSingularComparison C))
      (isIso_simplicialNerveFunctor_map_discreteSingularComparison C)

theorem discreteTopologicalNerveIso_hom :
    (discreteTopologicalNerveIso C).hom =
      nerveToDiscreteSimplicialNerve C ≫ simplicialNerveFunctor.map (discreteSingularComparison C) := by
  rw [discreteTopologicalNerveIso, Iso.trans_hom, discreteSimplicialNerveIso_hom]
  rfl

end

end HigherToposTheory
