module

public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import HigherToposTheory.Chapter1.CoherentPosetHom

/-!
# The coherent nerve counit with independent object and hom universes

[HTT Theorem 2.2.0.1, printed p. 72](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=90)
(April 9, 2017). The coherent realization of the original nerve maps by the
counit to the original enriched category in the common ambient universe.
Its map on each Hom between original objects is a weak homotopy equivalence.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable (C : Type v) [Category.{u} C] [SimplicialCategory C]

/-- Raise the object type while keeping each original enriched Hom, identity
and composition unchanged. -/
@[expose, instance_reducible] def mixedCoherentObjectLiftEnrichment :
    EnrichedCategory SSet.{u} (ULift.{u} C) where
  Hom x y := x.down ⟶[SSet.{u}] y.down
  id x := eId SSet.{u} x.down
  comp x y z := eComp SSet.{u} x.down y.down z.down
  id_comp x y := e_id_comp SSet.{u} x.down y.down
  comp_id x y := e_comp_id SSet.{u} x.down y.down
  assoc w x y z := e_assoc SSet.{u} w.down x.down y.down z.down

attribute [local instance] mixedCoherentObjectLiftEnrichment

/-- The original enrichment with the object labels raised. -/
abbrev mixedCoherentObjectLift :=
  ForgetEnrichment SSet.{u} (ULift.{u} C)

/-- Relabel each object by its lift, acting by the identity on its Homs. -/
@[expose] def mixedCoherentObjectUp : EnrichedFunctor SSet.{u} C (mixedCoherentObjectLift C) where
  obj := ULift.up
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ 𝟙 _ =
      (𝟙 (x ⟶[SSet.{u}] y) ⊗ₘ 𝟙 (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} x y z
    simp

/-- Forget the object relabeling, acting by the identity on its Homs. -/
@[expose] def mixedCoherentObjectDown : EnrichedFunctor SSet.{u} (mixedCoherentObjectLift C) C where
  obj x := x.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.down y.down z.down ≫ 𝟙 _ =
      (𝟙 (x.down ⟶[SSet.{u}] y.down) ⊗ₘ 𝟙 (y.down ⟶[SSet.{u}] z.down)) ≫
        eComp SSet.{u} x.down y.down z.down
    simp

/-- Relabeling objects alone preserves the literal nerve. In each degree,
the two maps postcompose an ordinal-thickening functor with the inverse
object relabelings. -/
@[expose] def mixedCoherentObjectNerveIso :
    SimplicialNerve (mixedCoherentObjectLift C) ≅ SimplicialNerve C :=
  NatIso.ofComponents (fun d =>
    (show EnrichedFunctor SSet.{u} _ _ ≃ EnrichedFunctor SSet.{u} _ _ from
      { toFun := fun F => F.comp SSet.{u} (mixedCoherentObjectDown C)
        invFun := fun F => F.comp SSet.{u} (mixedCoherentObjectUp C)
        left_inv F := EnrichedFunctor.ext _ (fun _ => rfl) fun x y => by
          change ((F.map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = F.map x y
          simp only [Category.comp_id]
        right_inv F := EnrichedFunctor.ext _ (fun _ => rfl) fun x y => by
          change ((F.map x y ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = F.map x y
          simp only [Category.comp_id] }).toIso)
    (by intros; rfl)

/-- In every degree, object relabeling acts on the simplex's object values
by the canonical lift. -/
theorem mixedCoherentObjectNerveIso_inv_obj (d : SimplexCategoryᵒᵖ)
    (F : (SimplicialNerve C).obj d) (x : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) :
    ((mixedCoherentObjectNerveIso C).inv.app d F).obj x = ULift.up (F.obj x) := rfl

/-- In every degree, object relabeling preserves the simplex's original
enriched Hom maps. In particular its edge labels are unchanged. -/
theorem mixedCoherentObjectNerveIso_inv_map (d : SimplexCategoryᵒᵖ)
    (F : (SimplicialNerve C).obj d)
    (x y : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) :
    ((mixedCoherentObjectNerveIso C).inv.app d F).map x y = F.map x y :=
  Category.comp_id _

/-- The category with both objects and Homs in the nerve's universe.
Its Hom at two lifted objects is the degreewise lift of the original Hom. -/
abbrev mixedCoherentNerveAmbient : SmallSimplicialCategory.{max u v} :=
  simplicialEnrichmentULift.{u, v} (mixedCoherentObjectLift C)

/-- The literal original nerve agrees with the normalized nerve by first
transporting the Hom universe, then forgetting the new object labels. -/
@[expose] def mixedCoherentNerveIso :
    simplicialNerveFunctor.obj (mixedCoherentNerveAmbient C) ≅ SimplicialNerve C :=
  simplicialNerveEnrichmentULiftIso.{u, v} (mixedCoherentObjectLift C) ≪≫
    mixedCoherentObjectNerveIso C

local notation "realizedVertex" => vertex coherentRealization coherentRealizationObjectsIso

/-- The actual counit on the realization of the original nerve, with the
target Hom objects lifted to the universe of the nerve. -/
@[expose] def mixedCoherentNerveCounit :
    coherentRealization.obj (SimplicialNerve C) ⟶ mixedCoherentNerveAmbient.{u, v} C :=
  coherentRealization.map (mixedCoherentNerveIso.{u, v} C).inv ≫
    coherentRealizationAdjunction.counit.app (mixedCoherentNerveAmbient.{u, v} C)

/-- The counit uses the actual enriched Hom action of the nerve comparison
followed by the usual coherent counit. -/
theorem mixedCoherentNerveCounit_map (a b : coherentRealization.obj (SimplicialNerve C)) :
    (mixedCoherentNerveCounit.{u, v} C).map a b =
      (coherentRealization.map (mixedCoherentNerveIso.{u, v} C).inv).map a b ≫
        (coherentRealizationAdjunction.counit.app (mixedCoherentNerveAmbient.{u, v} C)).map
          ((coherentRealization.map (mixedCoherentNerveIso.{u, v} C).inv).obj a)
          ((coherentRealization.map (mixedCoherentNerveIso.{u, v} C).inv).obj b) := rfl

private theorem mixedCoherentNerveIso_vertex
    (p : (simplicialNerveFunctor.obj (mixedCoherentNerveAmbient C)) _⦋0⦌) :
    simplicialNerveVertexEquiv C ((mixedCoherentNerveIso C).hom.app (op ⦋0⦌) p) =
      ((coherentNerveVertexEquiv (mixedCoherentNerveAmbient C)) p).down := by
  let q := (simplicialNerveEnrichmentULiftIso.{u, v} (mixedCoherentObjectLift C)).hom.app
    (op ⦋0⦌) p
  change (simplicialNerveVertexEquiv (mixedCoherentObjectLift C) q).down = _
  rw [show q = (simplicialNerveEnrichmentULiftIso.{u, v} (mixedCoherentObjectLift C)).hom.app
    (op ⦋0⦌) p from rfl, simplicialNerveEnrichmentULiftIso_vertex]

/-- A vertex of the original nerve is sent to the lift of the object it
originally represents. -/
theorem mixedCoherentNerveCounit_obj (x : (SimplicialNerve C) _⦋0⦌) :
    (mixedCoherentNerveCounit.{u, v} C).obj (realizedVertex x) =
      (ULift.up ((simplicialNerveVertexEquiv C) x) : mixedCoherentNerveAmbient C) := by
  change (coherentRealizationAdjunction.counit.app (mixedCoherentNerveAmbient C)).obj
    ((coherentRealization.map (mixedCoherentNerveIso C).inv).obj (realizedVertex x)) = _
  rw [vertex_map coherentRealization coherentRealizationObjectsIso, ← coherentNerveVertexEquiv_apply]
  apply ULift.ext
  rw [← mixedCoherentNerveIso_vertex C]
  exact congrArg (simplicialNerveVertexEquiv C)
    (ConcreteCategory.congr_hom ((mixedCoherentNerveIso C).inv_hom_id_app (op ⦋0⦌)) x)

/-- The actual counit Hom with its endpoints fixed at the two original labels.
The codomain is the degreewise lift of the original Hom. -/
@[expose] def mixedCoherentNerveCounitHom (a b : C) :
    realizedHom coherentRealization coherentRealizationObjectsIso
      ((simplicialNerveVertexEquiv C).symm a) ((simplicialNerveVertexEquiv C).symm b) ⟶
      SSet.uliftFunctor.{v, u}.obj (a ⟶[SSet.{u}] b) :=
  homMap (mixedCoherentNerveCounit.{u, v} C)
    ((mixedCoherentNerveCounit_obj C _).trans (congrArg ULift.up (Equiv.apply_symm_apply _ a)))
    ((mixedCoherentNerveCounit_obj C _).trans (congrArg ULift.up (Equiv.apply_symm_apply _ b)))

set_option backward.isDefEq.respectTransparency false in
/-- The inverse nerve comparison sends each original vertex to the lift of
the same object's vertex in the normalized nerve. -/
theorem mixedCoherentNerveCounit_normalizedVertex (a : C) :
    (mixedCoherentNerveIso.{u, v} C).inv.app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv C).symm a) =
        (coherentNerveVertexEquiv (mixedCoherentNerveAmbient C)).symm (ULift.up a) := by
  apply (coherentNerveVertexEquiv (mixedCoherentNerveAmbient C)).injective
  rw [Equiv.apply_symm_apply]
  apply ULift.ext
  rw [← mixedCoherentNerveIso_vertex C]
  exact (congrArg (simplicialNerveVertexEquiv C)
    (ConcreteCategory.congr_hom ((mixedCoherentNerveIso C).inv_hom_id_app (op ⦋0⦌)) _)).trans
      (Equiv.apply_symm_apply _ a)

/-- On the original endpoint-fixed Homs, the comparison square with the
normalized counit commutes. The first factor is the actual realized action
of the inverse nerve comparison on the two specified vertices. -/
theorem mixedCoherentNerveCounitHom_normalization (a b : C) :
    mixedCoherentNerveCounitHom.{u, v} C a b =
      realizedHomMap coherentRealization coherentRealizationObjectsIso
        (mixedCoherentNerveIso.{u, v} C).inv
        (mixedCoherentNerveCounit_normalizedVertex C a)
        (mixedCoherentNerveCounit_normalizedVertex C b) ≫
      homMap (coherentRealizationAdjunction.counit.app (mixedCoherentNerveAmbient.{u, v} C))
        ((coherentNerveVertexEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ (ULift.up a)))
        ((coherentNerveVertexEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ (ULift.up b))) := by
  symm
  exact homMap_comp rfl
    ((vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
      (congrArg realizedVertex (mixedCoherentNerveCounit_normalizedVertex C a)))
    ((vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
      (congrArg realizedVertex (mixedCoherentNerveCounit_normalizedVertex C b)))
    _ _ _ _

variable [hC : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex]

/-- The counit is a geometric weak equivalence on every Hom in the
coherent realization, including those between the original nerve vertices. -/
theorem mixedCoherentNerveCounit_map_weakEquivalence
    (a b : coherentRealization.obj (SimplicialNerve C)) :
    simplicialGeometricWeakEquivalences ((mixedCoherentNerveCounit.{u, v} C).map a b) := by
  let : ∀ x y : mixedCoherentNerveAmbient.{u, v} C, (x ⟶[SSet.{max u v}] y).KanComplex :=
    fun x y ↦ (kanComplex_ulift_iff (x.down ⟶[SSet.{u}] y.down)).2 (hC x.down y.down)
  rw [mixedCoherentNerveCounit_map]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_ ?_
  · let : IsIso ((coherentRealization.map (mixedCoherentNerveIso.{u, v} C).inv).map a b) :=
      EndpointChain.homMap_isIso
        (coherentRealization.mapIso (mixedCoherentNerveIso.{u, v} C).symm) a b
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · let D := mixedCoherentNerveAmbient.{u, v} C
    let W (p q : coherentRealization.obj (simplicialNerveFunctor.obj D)) :=
      simplicialGeometricWeakEquivalences ((coherentRealizationAdjunction.counit.app D).map p q)
    suffices h : ∀ p q : coherentRealization.obj (simplicialNerveFunctor.obj D), W p q from h _ _
    intro p q
    obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective _ p
    obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective _ q
    obtain ⟨X, rfl⟩ := (coherentNerveVertexEquiv D).symm.surjective x
    obtain ⟨Y, rfl⟩ := (coherentNerveVertexEquiv D).symm.surjective y
    exact coherentNerveCounit_geometricWeakEquivalence D X Y

private theorem homMap_weakEquivalence {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    {a b : A} {x y : B} (hx : F.obj a = x) (hy : F.obj b = y)
    (h : simplicialGeometricWeakEquivalences (F.map a b)) :
    simplicialGeometricWeakEquivalences (homMap F hx hy) := by
  subst x
  subst y
  simpa only [homMap, eqToHom_refl, Category.comp_id] using h

/-- **HTT Theorem 2.2.0.1** with independent object and hom universes.
The original coherent counit is a weak homotopy equivalence on each original
Hom, represented by its degreewise lift into the universe of the nerve. -/
theorem mixedCoherentNerveCounitHom_weakEquivalence (a b : C) :
    simplicialGeometricWeakEquivalences (mixedCoherentNerveCounitHom.{u, v} C a b) := by
  unfold mixedCoherentNerveCounitHom
  exact homMap_weakEquivalence _ _ _ (mixedCoherentNerveCounit_map_weakEquivalence C _ _)

/-- The transported counit is a geometric equivalence of simplicial
categories. -/
theorem mixedCoherentNerveCounit_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence (mixedCoherentNerveCounit.{u, v} C) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  refine ⟨fun a b ↦ Localization.inverts toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences _ (mixedCoherentNerveCounit_map_weakEquivalence C a b),
    ⟨fun c ↦ ?_⟩⟩
  let x := (simplicialNerveVertexEquiv C).symm (show mixedCoherentNerveAmbient C from c).down
  refine ⟨SimplicialComponents.of.{max u v} (realizedVertex x), ⟨eqToIso ?_⟩⟩
  change SimplicialComponents.of.{max u v} ((mixedCoherentNerveCounit C).obj (realizedVertex x)) = _
  rw [mixedCoherentNerveCounit_obj, Equiv.apply_symm_apply]
  rfl

end

end HigherToposTheory
