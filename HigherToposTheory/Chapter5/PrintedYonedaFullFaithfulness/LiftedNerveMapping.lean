module

import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter2.CoherentNerveRightMapping
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] coherentYonedaLiftObjectEnrichment

private abbrev L := SSet.uliftFunctor.{u + 1,u}
private abbrev N := simplicialNerveFunctor.{u + 1}

variable {A : SmallSimplicialCategory.{u}} {D : Type (u+1)} [Category.{u} D]
  [SimplicialCategory D] (F : EnrichedFunctor SSet.{u} A D)

private abbrev liftLabel : coherentYonedaLift A ⟶ simplicialEnrichmentULift.{u,u+1} D :=
  enrichedFunctorTransport (C := ULift.{u+1} A) (D := D) L
    ((coherentYonedaLiftForgetObject A).comp SSet.{u} F)

set_option backward.isDefEq.respectTransparency false in
/-- The mixed-universe nerve of an enriched label is the same map as
its common-universe nerve under the two actual nerve isomorphisms. -/
theorem liftedSimplicialNerveMap_transport :
    (coherentYonedaLiftNerveIso A).hom ≫ N.map (liftLabel F) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u+1} D).hom = liftedSimplicialNerveMap F := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift).injective
  let V := ((coherentYonedaLiftNerveIso A).hom.app d s).comp SSet.{u + 1} (liftLabel F)
  change enrichedFunctorTransport L
    ((simplicialNerveEnrichmentULiftIso.{u, u + 1} D).hom.app d V) =
      enrichedFunctorTransport L (s.down.comp _ F)
  change enrichedFunctorTransport L (HigherToposTheory.nerveSimplexEquiv D d V) = _
  rw [nerveSimplexEquiv_transport]
  dsimp only [V]
  rw [← EnrichedFunctor.comp_assoc]
  have hs := nerveSimplexEquiv_precomp A d s
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at hs
  change (uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len).comp SSet.{u+1}
    ((coherentYonedaLiftNerveIso A).hom.app d s) = _ at hs
  rw [hs, liftLabel, ← enrichedFunctorTransport_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingMap_comp {X Y Z : SSet.{u+1}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x y : X _⦋0⦌) :
    rightMappingSpaceMap (f ≫ g) x y =
      rightMappingSpaceMap f x y ≫ rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [← Category.id_comp (rightMappingSpaceMap (f ≫ g) x y), rightMappingSpaceMap_homEquiv]
  change _ = (rightMappingSpaceHomEquiv _ (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
    (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))
    (rightMappingSpaceMap f x y ≫ rightMappingSpaceMap g
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val
  rw [rightMappingSpaceMap_homEquiv, ← Category.id_comp (rightMappingSpaceMap f x y),
    rightMappingSpaceMap_homEquiv, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem isIso_rightMappingSpaceMap_liftedSimplicialNerveMap
    (a b : (L.obj (simplicialNerveFunctor.{u}.obj A)) _⦋0⦌)
    (h : IsIso (F.map (coherentNerveVertexEquiv A a.down) (coherentNerveVertexEquiv A b.down))) :
    IsIso (rightMappingSpaceMap (liftedSimplicialNerveMap F) a b) := by
  let E := coherentYonedaLiftNerveIso A
  let J := simplicialNerveEnrichmentULiftIso.{u, u+1} D
  let a' := E.hom.app (op ⦋0⦌) a
  let b' := E.hom.app (op ⦋0⦌) b
  let G := liftLabel F
  have ha : (coherentNerveVertexEquiv (coherentYonedaLift A) a').down =
      coherentNerveVertexEquiv A a.down :=
      congrArg ULift.down (coherentYonedaLiftNerveIso_vertex A a.down)
  have hb : (coherentNerveVertexEquiv (coherentYonedaLift A) b').down =
      coherentNerveVertexEquiv A b.down :=
      congrArg ULift.down (coherentYonedaLiftNerveIso_vertex A b.down)
  let : IsIso (G.map (coherentNerveVertexEquiv (coherentYonedaLift A) a')
      (coherentNerveVertexEquiv (coherentYonedaLift A) b')) := by
    change IsIso (L.map (𝟙 _ ≫ F.map _ _))
    rw [ha, hb, Category.id_comp]
    infer_instance
  let a'' := (N.map G).app (op ⦋0⦌) a'
  let b'' := (N.map G).app (op ⦋0⦌) b'
  let : IsIso (homMap G (coherentNerveVertexEquiv_naturality G a').symm
      (coherentNerveVertexEquiv_naturality G b').symm) := by
    unfold homMap
    infer_instance
  let : IsIso (rightMappingSpaceMap (N.map G) a' b') := by
    rw [← isIso_comp_right_iff _ (coherentNerveRightMappingIso a'' b'').hom,
      coherentNerveRightMappingIso_naturality]
    infer_instance
  rw [← liftedSimplicialNerveMap_transport F]
  change IsIso (rightMappingSpaceMap (E.hom ≫ N.map G ≫ J.hom) a b)
  rw [rightMappingMap_comp, rightMappingMap_comp]
  let : IsIso (rightMappingSpaceMap E.hom a b) := isIso_rightMappingSpaceMap_of_iso E a b
  let : IsIso (rightMappingSpaceMap J.hom a'' b'') := isIso_rightMappingSpaceMap_of_iso J a'' b''
  infer_instance

end
end HigherToposTheory
