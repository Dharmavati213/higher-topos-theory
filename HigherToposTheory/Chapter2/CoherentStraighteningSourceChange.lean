module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# Changing the simplicial base of straightening

The source change-of-base isomorphism of HTT Proposition 2.2.1.1.
The colimit expression for straightening depends on the composite of the
realized structure map with the chosen functor into the enriched base.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y S T : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private abbrev oldLeg (X : SSet.{u}) :=
  coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))

private abbrev coneLegMap (f : X ⟶ Y) :=
  coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})))

private abbrev vertexImage (a : coherentRealization.obj X ⟶ B) :=
  (pushout.inl (oldLeg X) a).obj (coherentConeVertex X)

private def diagramFromLeg (a : coherentRealization.obj X ⟶ B) : SimplicialPresheafDiagram B :=
  ⟨enrichedHomPresheaf (pushout.inr (oldLeg X) a) (vertexImage a)⟩

set_option backward.isDefEq.respectTransparency false in
private def mapFromLeg {a : coherentRealization.obj X ⟶ B} {b : coherentRealization.obj Y ⟶ B}
    (f : X ⟶ Y) (h : coherentRealization.map f ≫ b = a) :
    pushout (oldLeg X) a ⟶ pushout (oldLeg Y) b :=
  pushout.desc (coneLegMap f ≫ pushout.inl _ _) (pushout.inr _ _) (by
    have joinEq := simplicialJoinInl_naturality f (𝟙 (Δ[0] : SSet.{u}))
    change coherentRealization.map _ ≫ (coherentRealization.map _ ≫ _) = _
    rw [← Category.assoc, ← coherentRealization.map_comp, joinEq,
      coherentRealization.map_comp, Category.assoc, pushout.condition, ← Category.assoc, h])

private theorem mapFromLeg_old {a : coherentRealization.obj X ⟶ B} {b : coherentRealization.obj Y ⟶ B}
    (f : X ⟶ Y) (h : coherentRealization.map f ≫ b = a) (x : B) :
    (mapFromLeg f h).obj ((pushout.inr (oldLeg X) a).obj x) = (pushout.inr (oldLeg Y) b).obj x :=
  congrArg (fun t : B ⟶ pushout (oldLeg Y) b ↦ t.obj x) (pushout.inr_desc _ _ _)

private theorem mapFromLeg_vertex {a : coherentRealization.obj X ⟶ B} {b : coherentRealization.obj Y ⟶ B}
    (f : X ⟶ Y) (h : coherentRealization.map f ≫ b = a) :
    (mapFromLeg f h).obj (vertexImage a) = vertexImage b := by
  have hVertex : (coneLegMap f).obj (coherentConeVertex X) = coherentConeVertex Y := by
    refine (vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans (congrArg
      (vertex coherentRealization coherentRealizationObjectsIso) ?_)
    rw [← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv
      ((simplicialJoinInr_naturality f (𝟙 (Δ[0] : SSet.{u}))).trans (Category.id_comp _))
  exact (congrArg (fun g : _ ⟶ pushout (oldLeg Y) b ↦ g.obj (coherentConeVertex X))
    (pushout.inl_desc _ _ _)).trans
      (congrArg (pushout.inl (oldLeg Y) b).obj hVertex)

private def mapFromLegComponent {a : coherentRealization.obj X ⟶ B}
    {b : coherentRealization.obj Y ⟶ B}
    (f : X ⟶ Y) (h : coherentRealization.map f ≫ b = a) (x : B) :
    (diagramFromLeg a).presheaf.value x ⟶ (diagramFromLeg b).presheaf.value x :=
  homMap (mapFromLeg f h) (mapFromLeg_old f h x) (mapFromLeg_vertex f h)

set_option backward.isDefEq.respectTransparency false in
private theorem component_fromLeg {P Q : Over S} (f : P ⟶ Q)
    (φ : coherentRealization.obj S ⟶ B) :
    SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ).map f) =
      mapFromLegComponent f.left
        (a := coherentRealization.map P.hom ≫ φ) (b := coherentRealization.map Q.hom ≫ φ)
        (by rw [← Category.assoc, ← coherentRealization.map_comp, Over.w]) := by
  funext x
  rw [coherentStraighteningFunctor_map_component]
  unfold mapFromLegComponent
  congr 1
  apply pushout.hom_ext
  · exact (coherentRelativeConeMap_coneLeg f.left (Over.w f) φ).trans (pushout.inl_desc _ _ _).symm
  · exact (coherentRelativeConeMap_base f.left (Over.w f) φ).trans (pushout.inr_desc _ _ _).symm

private theorem mapFromLeg_congr {a a' : coherentRealization.obj X ⟶ B}
    {b b' : coherentRealization.obj Y ⟶ B} (ha : a = a') (hb : b = b')
    (f : X ⟶ Y) (h : coherentRealization.map f ≫ b = a) (h' : coherentRealization.map f ≫ b' = a')
    (x : B) :
    mapFromLegComponent f h x ≫
        SimplicialPresheafDiagram.component (eqToHom (congrArg diagramFromLeg hb)) x =
      SimplicialPresheafDiagram.component (eqToHom (congrArg diagramFromLeg ha)) x ≫
        mapFromLegComponent f h' x := by
  subst a'
  subst b'
  rw [eqToHom_refl, eqToHom_refl, SimplicialPresheafDiagram.component_id,
    SimplicialPresheafDiagram.component_id, Category.comp_id, Category.id_comp]

private theorem composeLeg (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) (P : Over T) :
    coherentRealization.map ((Over.map p).obj P).hom ≫ φ =
      coherentRealization.map P.hom ≫ (coherentRealization.map p ≫ φ) := by
  rw [Over.map_obj_hom, coherentRealization.map_comp, Category.assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Straightening after actual postcomposition of slices is naturally isomorphic to
straightening along the realized composite. -/
def coherentStraighteningSourceChange (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    Over.map p ⋙ coherentStraighteningFunctor φ ≅
      coherentStraighteningFunctor (coherentRealization.map p ≫ φ) :=
  NatIso.ofComponents (fun P ↦ eqToIso (congrArg diagramFromLeg (composeLeg p φ P))) fun f ↦ by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    simp only [CategoryTheory.Functor.comp_map, SimplicialPresheafDiagram.component_comp,
      eqToIso.hom]
    rw [congrFun (component_fromLeg ((Over.map p).map f) φ) x,
      congrFun (component_fromLeg f (coherentRealization.map p ≫ φ)) x]
    exact mapFromLeg_congr (composeLeg p φ _) (composeLeg p φ _) f.left _ _ x

private abbrev coneFromLeg {X : SSet.{u}} (a : coherentRealization.obj X ⟶ B) :=
  pushout (oldLeg X) a

private abbrev isoFromLeg {a b : coherentRealization.obj X ⟶ B} (e : a = b) :=
  eqToIso (congrArg coneFromLeg e)

private theorem isoFromLeg_inl {a b : coherentRealization.obj X ⟶ B} (e : a = b) :
    pushout.inl (oldLeg X) a ≫ (isoFromLeg e).hom = pushout.inl (oldLeg X) b := by
  subst b
  simp [isoFromLeg]

private theorem isoFromLeg_inr {a b : coherentRealization.obj X ⟶ B} (e : a = b) :
    pushout.inr (oldLeg X) a ≫ (isoFromLeg e).hom = pushout.inr (oldLeg X) b := by
  subst b
  simp [isoFromLeg]

/-- The isomorphism of the actual relative cones obtained by reassociating the realized base map. -/
def coherentRelativeConeSourceChange (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) : coherentRelativeCone (r ≫ p) φ ≅
      coherentRelativeCone r (coherentRealization.map p ≫ φ) :=
  isoFromLeg (composeLeg p φ (Over.mk r))

@[reassoc]
theorem coherentRelativeConeSourceChange_inl (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) : pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
      (coherentRealization.map (r ≫ p) ≫ φ) ≫
      (coherentRelativeConeSourceChange p φ r).hom =
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
      (coherentRealization.map r ≫ (coherentRealization.map p ≫ φ)) :=
  isoFromLeg_inl (composeLeg p φ (Over.mk r))

@[reassoc]
theorem coherentRelativeConeSourceChange_base (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) : coherentRelativeConeBase (r ≫ p) φ ≫
      (coherentRelativeConeSourceChange p φ r).hom =
    coherentRelativeConeBase r (coherentRealization.map p ≫ φ) :=
  isoFromLeg_inr (composeLeg p φ (Over.mk r))

theorem coherentRelativeConeSourceChange_apex (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) : ((coherentRelativeConeSourceChange p φ r).hom).obj
      (coherentRelativeConeApex (r ≫ p) φ) =
    coherentRelativeConeApex r (coherentRealization.map p ≫ φ) :=
  congrArg (fun k : coherentRealization.obj (simplicialJoin X Δ[0]) ⟶
    coherentRelativeCone r (coherentRealization.map p ≫ φ) ↦ k.obj (coherentConeVertex X))
    (coherentRelativeConeSourceChange_inl p φ r)

private theorem diagramFromLeg_component_eqToHom {a b : coherentRealization.obj X ⟶ B}
    (e : a = b) (x : B) :
    SimplicialPresheafDiagram.component (eqToHom (congrArg diagramFromLeg e)) x =
      homMap (isoFromLeg e).hom
        (congrArg (fun k : B ⟶ coneFromLeg b ↦ k.obj x) (isoFromLeg_inr e))
        (congrArg (fun k ↦ k.obj (coherentConeVertex X)) (isoFromLeg_inl e)) := by
  subst b
  rw [eqToHom_refl, SimplicialPresheafDiagram.component_id]
  change 𝟙 _ = homMap (EnrichedFunctor.id SSet.{u} (coneFromLeg a)) rfl rfl
  rfl

/-- The source-change transformation is induced by the isomorphism of the original relative cones. -/
theorem coherentStraighteningSourceChange_hom_component (p : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (P : Over T) (x : B) :
    SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p φ).hom.app P) x =
      homMap (coherentRelativeConeSourceChange p φ P.hom).hom
        (congrArg (fun k : B ⟶ coherentRelativeCone P.hom (coherentRealization.map p ≫ φ) ↦ k.obj x)
          (coherentRelativeConeSourceChange_base p φ P.hom))
        (coherentRelativeConeSourceChange_apex p φ P.hom) :=
  diagramFromLeg_component_eqToHom (composeLeg p φ P) x

end
end HigherToposTheory
