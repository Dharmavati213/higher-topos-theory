module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# Coherent unstraightening of a representable diagram

The actual unstraightening of the enriched Hom presheaf at an object is
isomorphic to the pullback of the corresponding nerve point slice. The
comparison is induced by evaluating the one-apex correspondence in the
original simplicial category. On all slice probes, its forward Hom maps
are the original maps of the relative cone.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence (asSCat inclusion old apex)
open SimplicialPresheaf.Transformation (mapValue)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

noncomputable section

variable {B : SmallSimplicialCategory.{u}} {S X : SSet.{u}}

/-- The enriched presheaf represented by an object, as an input to the
actual coherent unstraightening functor. -/
@[expose] def coherentRepresentableDiagram (a : B) : SimplicialPresheafDiagram B :=
  ⟨enrichedHomPresheaf (𝟙 B) a⟩

private abbrev rep (a : B) := (coherentRepresentableDiagram a).presheaf
private abbrev eval (a : B) := enrichedHomPresheafEvaluation (𝟙 B) a

private abbrev markedIntoBase (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (a : B) :=
  {g : coherentRelativeCone p φ ⟶ B // coherentRelativeConeBase p φ ≫ g = 𝟙 B ∧
    g.obj (coherentRelativeConeApex p φ) = a}

set_option backward.isDefEq.respectTransparency false in
private def evalMarked (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (a : B)
    (g : coherentStraighteningMarkedMaps p φ (rep a)) : markedIntoBase p φ a :=
  ⟨g.val ≫ eval a, by
    rw [← Category.assoc, g.property.1]
    exact enrichedHomPresheafEvaluation_inclusion (𝟙 B) a, by
    change (eval a).obj (g.val.obj (coherentRelativeConeApex p φ)) = a
    rw [g.property.2, enrichedHomPresheafEvaluation_apex]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem evalMarked_forward (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (a : B)
    (g : coherentStraighteningMarkedMaps p φ (rep a)) (x : B) :
    homMap (evalMarked p φ a g).val
      (congrArg (fun k : B ⟶ B ↦ k.obj x) (evalMarked p φ a g).property.1)
      (evalMarked p φ a g).property.2 = markedMap_forward p φ (rep a) g x := by
  have h := homMap_comp (F := g.val) (G := eval a) (H := (evalMarked p φ a g).val) rfl
    (markedMap_old_obj p φ (rep a) g x) g.property.2 rfl rfl
    (congrArg (fun k : B ⟶ B ↦ k.obj x) (evalMarked p φ a g).property.1) (evalMarked p φ a g).property.2
  change markedMap_forward p φ (rep a) g x ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem evalMarked_bijective (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (a : B) :
    Function.Bijective (evalMarked p φ a) := by
  constructor
  · intro f g h
    apply (coherentStraighteningMarkedEquiv p φ (rep a)).injective
    apply SimplicialPresheaf.Transformation.ext_mapValue
    intro x
    change mapValue (coherentStraighteningMarkedToTransformation p φ (rep a) f) x =
      mapValue (coherentStraighteningMarkedToTransformation p φ (rep a) g) x
    rw [markedToTransformation_value, markedToTransformation_value, ← evalMarked_forward, ← evalMarked_forward, h]
  · intro g
    let base := coherentRelativeConeBase p φ
    let v := coherentRelativeConeApex p φ
    let hg := g.property.1.trans (Category.id_comp (𝟙 B)).symm
    let j := homPresheafCorrespondenceMap (𝟙 B) base (𝟙 B) g.val hg v a g.property.2
    have hj : inclusion (coherentStraighteningPresheaf p φ) ≫ j = inclusion (rep a) := by
      change inclusion (coherentStraighteningPresheaf p φ) ≫ correspondenceMapAlong (𝟙 B) _ _ = _
      rw [correspondenceMapAlong_inclusion, Category.id_comp]
      rfl
    let f : coherentStraighteningMarkedMaps p φ (rep a) :=
      ⟨coherentStraighteningSection p φ ≫ j, by rw [← Category.assoc, coherentStraighteningSection_base, hj], by
        change j.obj ((coherentStraighteningSection p φ).obj v) = _
        rw [coherentStraighteningSection_apex]
        rfl⟩
    refine ⟨f, Subtype.ext ?_⟩
    change (coherentStraighteningSection p φ ≫ j) ≫ eval a = g.val
    rw [Category.assoc, ← homPresheafCorrespondenceMap_evaluation, ← Category.assoc,
      coherentStraighteningSection_evaluation, Category.id_comp]

/-- Unstraightening of the representable enriched diagram over the given
coherent label. -/
abbrev coherentRepresentableUnstraightening (φ : coherentRealization.obj S ⟶ B) (a : B) : Over S :=
  (coherentUnstraighteningFunctor φ).obj (coherentRepresentableDiagram a)

/-- The actual slice probes of the representable unstraightening and of
the pulled-back point slice correspond, via evaluation on marked cones. -/
def coherentRepresentableUnstraighteningHomEquiv (φ : coherentRealization.obj S ⟶ B) (a : B) (p : X ⟶ S) :
    (Over.mk p ⟶ coherentRepresentableUnstraightening φ a) ≃
      (Over.mk p ⟶ coherentUnstraightening (φ ≫ 𝟙 B) a) :=
  (coherentUnstraighteningHomEquiv p φ (inclusion (rep a)) (apex (rep a))).trans <|
    (Equiv.ofBijective (evalMarked p φ a) (evalMarked_bijective p φ a)).trans
      (coherentUnstraighteningHomEquiv p φ (𝟙 B) a).symm

set_option backward.isDefEq.respectTransparency false in
private theorem representableHomEquiv_naturality {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (φ : coherentRealization.obj S ⟶ B) (a : B) (k : X ⟶ Y) (hk : k ≫ q = p)
    (f : Over.mk q ⟶ coherentRepresentableUnstraightening φ a) :
    coherentRepresentableUnstraighteningHomEquiv φ a p ((Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫ f) =
      (Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫ coherentRepresentableUnstraighteningHomEquiv φ a q f := by
  let eP := coherentUnstraighteningHomEquiv p φ (𝟙 B) a
  let eQ := coherentUnstraighteningHomEquiv q φ (𝟙 B) a
  let rP := coherentUnstraighteningHomEquiv p φ (inclusion (rep a)) (apex (rep a))
  let rQ := coherentUnstraighteningHomEquiv q φ (inclusion (rep a)) (apex (rep a))
  apply eP.injective
  apply Subtype.ext
  have hL (g : Over.mk p ⟶ coherentRepresentableUnstraightening φ a) :
      eP (coherentRepresentableUnstraighteningHomEquiv φ a p g) = evalMarked p φ a (rP g) :=
    eP.apply_symm_apply _
  have hR (g : Over.mk q ⟶ coherentRepresentableUnstraightening φ a) :
      eQ (coherentRepresentableUnstraighteningHomEquiv φ a q g) = evalMarked q φ a (rQ g) :=
    eQ.apply_symm_apply _
  rw [hL]
  have h := coherentUnstraighteningHomEquiv_naturality k hk φ (𝟙 B) a
    (coherentRepresentableUnstraighteningHomEquiv φ a q f)
  change _ = (eP ((Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫
    coherentRepresentableUnstraighteningHomEquiv φ a q f)).val
  rw [h, hR]
  change (rP ((Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫ f)).val ≫ eval a =
    coherentRelativeConeMap k hk φ ≫ (rQ f).val ≫ eval a
  rw [coherentUnstraighteningHomEquiv_naturality k hk φ (inclusion (rep a)) (apex (rep a)) f,
    Category.assoc]

private abbrev representableIdentity (φ : coherentRealization.obj S ⟶ B) (a : B) :
    Over.mk (coherentRepresentableUnstraightening φ a).hom ⟶ coherentRepresentableUnstraightening φ a :=
  Over.homMk (𝟙 _) (Category.id_comp _)

/-- Evaluation of the one-apex correspondence induces the comparison over
the actual original simplicial base. -/
def coherentRepresentableUnstraighteningComparison (φ : coherentRealization.obj S ⟶ B) (a : B) :
    coherentRepresentableUnstraightening φ a ⟶ coherentUnstraightening (φ ≫ 𝟙 B) a :=
  Over.homMk (coherentRepresentableUnstraighteningHomEquiv φ a _ (representableIdentity φ a)).left
    (Over.w _)

/-- On each slice probe, the comparison is the actual evaluation of its
marked relative cone, with the base fixed. -/
theorem coherentRepresentableUnstraighteningComparison_probe (φ : coherentRealization.obj S ⟶ B)
    (a : B) (p : X ⟶ S) (m : Over.mk p ⟶ coherentRepresentableUnstraightening φ a) :
    m ≫ coherentRepresentableUnstraighteningComparison φ a = coherentRepresentableUnstraighteningHomEquiv φ a p m := by
  let k : Over.mk p ⟶ Over.mk (coherentRepresentableUnstraightening φ a).hom := Over.homMk m.left m.w
  have hk : k ≫ representableIdentity φ a = m := Over.OverMorphism.ext (Category.comp_id _)
  have h := representableHomEquiv_naturality φ a m.left m.w (representableIdentity φ a)
  change coherentRepresentableUnstraighteningHomEquiv φ a p (k ≫ representableIdentity φ a) = _ at h
  rw [hk] at h
  exact h.symm

instance (φ : coherentRealization.obj S ⟶ B) (a : B) :
    IsIso (coherentRepresentableUnstraighteningComparison φ a) := by
  apply isIso_of_yoneda_map_bijective
  intro P
  let U := coherentRepresentableUnstraightening φ a
  let V := coherentUnstraightening (φ ≫ 𝟙 B) a
  let e : (P ⟶ U) ≃ (P ⟶ V) := (overMkHomEquiv P U).trans <|
    (coherentRepresentableUnstraighteningHomEquiv φ a P.hom).trans (overMkHomEquiv P V).symm
  have h : ∀ m : P ⟶ U, e m = m ≫ coherentRepresentableUnstraighteningComparison φ a := by
    intro m
    have h := coherentRepresentableUnstraighteningComparison_probe φ a P.hom (overMkHomEquiv P U m)
    exact Over.OverMorphism.ext (congrArg Over.Hom.left h.symm)
  exact (funext h) ▸ e.bijective

/-- The unstraightening of a representable presheaf is the actual
pullback of the coherent nerve point slice over the original base. -/
def coherentRepresentableUnstraighteningIso (φ : coherentRealization.obj S ⟶ B) (a : B) :
    coherentRepresentableUnstraightening φ a ≅ coherentUnstraightening φ a :=
  asIso (coherentRepresentableUnstraighteningComparison φ a) ≪≫
    eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))

end

end HigherToposTheory
