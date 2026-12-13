module

public import HigherToposTheory.Chapter1.LabeledResolutionMappingCylinder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Latching monomorphisms for the labeled mapping cylinder

The degreewise pushout retains the original simplex on the top and
prism simplices outside the upper endpoint. This makes the bottom square
over a monomorphism a pullback and gives the relative latching
monomorphism used in the comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

/-- A time simplex outside the upper endpoint. -/
abbrev CylinderTime (m : SimplexCategoryᵒᵖ) :=
  {t : (Δ[1] : SSet.{u}).obj m // t ≠ RealizedPrism.endpointSimplex true m}

/-- The degreewise description of the mapping cylinder. -/
abbrev CylinderSimplex (K : SSet.{u}) (m : SimplexCategoryᵒᵖ) :=
  K.obj m ⊕ (CylinderTime.{u} m × (functor.obj K).obj m)

section Degree

variable (K : SSet.{u}) (m : SimplexCategoryᵒᵖ)

local notation "E" => functor.obj K
local notation "Upper" => NatTrans.app (RealizedPrism.face (functor.obj K) true) m
local notation "Forget" => NatTrans.app (counit.app K) m
local notation "Prism" => NatTrans.app (mappingCylinderPrism.app K) m
local notation "Top" => NatTrans.app (mappingCylinderTop.app K) m

private theorem degreePushout : IsPushout Upper Forget Prism Top :=
  Functor.map_isPushout ((evaluation SimplexCategoryᵒᵖ (Type u)).obj m) (mappingCylinder_isPushout K)

/-- The prism contributes a new simplex except at time one, where the counit attaches it. -/
@[expose]
def cylinderPrismSimplex (z : ((Δ[1] : SSet.{u}) ⊗ E).obj m) : CylinderSimplex K m := by
  classical
  exact if h : z.1 = RealizedPrism.endpointSimplex true m then
    Sum.inl (Forget z.2)
  else
    Sum.inr (⟨z.1, h⟩, z.2)

private theorem cylinderPrismSimplex_upper (e : (E).obj m) :
    cylinderPrismSimplex K m (Upper e) = Sum.inl (Forget e) := by
  exact (congrArg (cylinderPrismSimplex K m) (RealizedPrism.face_app true m e)).trans
    (by simp [cylinderPrismSimplex])

private def simplexCocone : PushoutCocone Upper Forget :=
  PushoutCocone.mk (↾cylinderPrismSimplex K m) (↾Sum.inl) (by
    apply ConcreteCategory.hom_ext
    exact cylinderPrismSimplex_upper K m)

private def simplexCoconeIsColimit : IsColimit (simplexCocone K m) :=
  PushoutCocone.IsColimit.mk _ (fun s => ↾Sum.elim s.inr (fun z => s.inl (z.1.val, z.2))) (by
    intro s
    apply ConcreteCategory.hom_ext
    rintro ⟨t, e⟩
    by_cases ht : t = RealizedPrism.endpointSimplex true m
    · subst t
      change Sum.elim s.inr (fun z : CylinderTime.{u} m × (E).obj m => s.inl (z.1.val, z.2))
        (cylinderPrismSimplex K m (RealizedPrism.endpointSimplex true m, e)) = _
      simp only [cylinderPrismSimplex, dite_eq_left, Sum.elim_inl]
      have h := ConcreteCategory.congr_hom s.condition e
      change s.inl (Upper e) = s.inr (Forget e) at h
      exact h.symm.trans (congrArg s.inl (RealizedPrism.face_app true m e))
    · change Sum.elim s.inr (fun z : CylinderTime.{u} m × (E).obj m => s.inl (z.1.val, z.2))
        (cylinderPrismSimplex K m (t, e)) = _
      simp [cylinderPrismSimplex, ht]) (by
    intro s
    rfl) (by
    intro s h hLeft hRight
    apply ConcreteCategory.hom_ext
    rintro (x | ⟨⟨t, ht⟩, e⟩)
    · exact ConcreteCategory.congr_hom hRight x
    · have hz := ConcreteCategory.congr_hom hLeft (show ((Δ[1] : SSet.{u}) ⊗ E).obj m from (t, e))
      change h (cylinderPrismSimplex K m (t, e)) = s.inl (t, e) at hz
      simpa [cylinderPrismSimplex, ht] using hz)

/-- The exact degreewise comparison with the disjoint sum description. -/
def cylinderSimplexEquiv : (mappingCylinder.obj K).obj m ≃ CylinderSimplex K m :=
  ((degreePushout K m).isColimit.coconePointUniqueUpToIso (simplexCoconeIsColimit K m)).toEquiv

@[simp]
theorem cylinderSimplexEquiv_prism (z : ((Δ[1] : SSet.{u}) ⊗ E).obj m) :
    cylinderSimplexEquiv K m (Prism z) = cylinderPrismSimplex K m z :=
  ConcreteCategory.congr_hom ((degreePushout K m).isColimit.comp_coconePointUniqueUpToIso_hom
    (simplexCoconeIsColimit K m) WalkingCospan.left) z

@[simp]
theorem cylinderSimplexEquiv_top (x : K.obj m) :
    cylinderSimplexEquiv K m (Top x) = Sum.inl x :=
  ConcreteCategory.congr_hom ((degreePushout K m).isColimit.comp_coconePointUniqueUpToIso_hom
    (simplexCoconeIsColimit K m) WalkingCospan.right) x

end Degree

/-- The lower endpoint is retained as a prism simplex in every degree. -/
def lowerTime (m : SimplexCategoryᵒᵖ) : CylinderTime.{u} m :=
  ⟨RealizedPrism.endpointSimplex false m, RealizedPrism.endpointSimplex_ne m⟩

@[simp]
theorem cylinderSimplexEquiv_bottom (K : SSet.{u}) (m : SimplexCategoryᵒᵖ)
    (x : (functor.obj K).obj m) :
    cylinderSimplexEquiv K m ((mappingCylinderBottom.app K).app m x) =
      Sum.inr (lowerTime m, x) := by
  rw [mappingCylinderBottom_app]
  change cylinderSimplexEquiv K m
    ((mappingCylinderPrism.app K).app m ((RealizedPrism.face (functor.obj K) false).app m x)) = _
  rw [cylinderSimplexEquiv_prism]
  exact (congrArg (cylinderPrismSimplex K m) (RealizedPrism.face_app false m x)).trans
    (by simp [cylinderPrismSimplex, lowerTime, RealizedPrism.endpointSimplex_ne])

/-- A map acts on the simplex entries of the two cylinder summands. -/
@[expose]
def cylinderSimplexMap {K L : SSet.{u}} (f : K ⟶ L) (m : SimplexCategoryᵒᵖ) :
    CylinderSimplex K m → CylinderSimplex L m :=
  Sum.map (f.app m) (Prod.map id ((functor.map f).app m))

private theorem counit_naturality_apply {K L : SSet.{u}} (f : K ⟶ L)
    (m : SimplexCategoryᵒᵖ) (y : (functor.obj K).obj m) :
    (counit.app L).app m ((functor.map f).app m y) = f.app m ((counit.app K).app m y) := by
  obtain ⟨l, x⟩ := y
  exact (NatTrans.naturality_apply f l.projection.op x).symm

/-- The cylinder decomposition is natural in the original simplicial set. -/
theorem cylinderSimplexEquiv_map {K L : SSet.{u}} (f : K ⟶ L) (m : SimplexCategoryᵒᵖ)
    (x : (mappingCylinder.obj K).obj m) :
    cylinderSimplexEquiv L m ((mappingCylinder.map f).app m x) =
      cylinderSimplexMap f m (cylinderSimplexEquiv K m x) := by
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout (degreePushout K m) x
  · have h := (ConcreteCategory.congr_hom
      (NatTrans.congr_app (mappingCylinderPrism.naturality f) m) z).symm
    change (mappingCylinder.map f).app m ((mappingCylinderPrism.app K).app m z) =
      (mappingCylinderPrism.app L).app m ((resolutionPrism.map f).app m z) at h
    rw [h, cylinderSimplexEquiv_prism, cylinderSimplexEquiv_prism]
    obtain ⟨t, y⟩ := z
    change cylinderPrismSimplex L m (t, (functor.map f).app m y) =
      cylinderSimplexMap f m (cylinderPrismSimplex K m (t, y))
    by_cases ht : t = RealizedPrism.endpointSimplex true m
    · simp only [cylinderPrismSimplex, dite_eq_left ht, cylinderSimplexMap, Sum.map_inl]
      exact congrArg Sum.inl (counit_naturality_apply f m y)
    · simp only [cylinderPrismSimplex, dite_eq_right ht, cylinderSimplexMap, Sum.map_inr]
      rfl
  · have h := (ConcreteCategory.congr_hom
      (NatTrans.congr_app (mappingCylinderTop.naturality f) m) z).symm
    change (mappingCylinder.map f).app m ((mappingCylinderTop.app K).app m z) =
      (mappingCylinderTop.app L).app m (f.app m z) at h
    rw [h, cylinderSimplexEquiv_top, cylinderSimplexEquiv_top]
    rfl

instance (K : SSet.{u}) : Mono (mappingCylinderBottom.app K) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y h
  have h' := congrArg (cylinderSimplexEquiv K m) h
  rw [cylinderSimplexEquiv_bottom, cylinderSimplexEquiv_bottom] at h'
  exact congrArg Prod.snd (Sum.inr_injective h')

instance : mappingCylinder.{u}.PreservesMonomorphisms where
  preserves f hf := by
    let : Mono f := hf
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y h
    apply (cylinderSimplexEquiv _ m).injective
    have h₁ : Function.Injective (f.app m) := (mono_iff_injective _).mp inferInstance
    have h₂ : Function.Injective ((functor.map f).app m) := (mono_iff_injective _).mp inferInstance
    apply h₁.sumMap (Function.injective_id.prodMap h₂)
    exact (cylinderSimplexEquiv_map f m x).symm.trans
      ((congrArg (cylinderSimplexEquiv _ m) h).trans (cylinderSimplexEquiv_map f m y))

private theorem mappingCylinderBottom_degree_isPullback {K L : SSet.{u}} (f : K ⟶ L)
    (m : SimplexCategoryᵒᵖ) :
    IsPullback ((mappingCylinderBottom.app K).app m) ((functor.map f).app m)
      ((mappingCylinder.map f).app m) ((mappingCylinderBottom.app L).app m) := by
  rw [Types.isPullback_iff]
  refine ⟨(NatTrans.congr_app (mappingCylinderBottom.naturality f) m).symm, ?_, ?_⟩
  · intro x y h
    exact (mono_iff_injective _).mp inferInstance h.1
  · intro a b h
    have h' := congrArg (cylinderSimplexEquiv L m) h
    rw [cylinderSimplexEquiv_map, cylinderSimplexEquiv_bottom] at h'
    generalize ha : cylinderSimplexEquiv K m a = z at h'
    cases z with
    | inl z =>
      change Sum.inl (f.app m z) = Sum.inr (lowerTime m, b) at h'
      cases h'
    | inr z =>
      obtain ⟨t, x⟩ := z
      have hp := Sum.inr_injective h'
      change (t, (functor.map f).app m x) = (lowerTime m, b) at hp
      have ht : t = lowerTime m := congrArg Prod.fst hp
      have hx : (functor.map f).app m x = b := congrArg Prod.snd hp
      refine ⟨x, (cylinderSimplexEquiv K m).injective ?_, hx⟩
      rw [cylinderSimplexEquiv_bottom, ha, ht]

/-- The naturality square of the bottom inclusion is a pullback. -/
theorem mappingCylinderBottom_isPullback {K L : SSet.{u}} (f : K ⟶ L) :
    IsPullback (mappingCylinderBottom.app K) (functor.map f)
      (mappingCylinder.map f) (mappingCylinderBottom.app L) :=
  IsPullback.of_forall_isPullback_app (mappingCylinderBottom_degree_isPullback f)

/-- The diagram presenting the bottom inclusion for the relative latching construction. -/
abbrev latchingDiagram : WalkingParallelPair ⥤ SSet.{u} ⥤ SSet.{u} :=
  parallelPair mappingCylinderBottom mappingCylinderBottom

/-- The chosen arrow of the diagram representing the bottom inclusion. -/
abbrev latchingEdge : WalkingParallelPair.zero ⟶ WalkingParallelPair.one :=
  WalkingParallelPairHom.left

/-- The actual relative latching map for the natural bottom is mono over any mono. -/
theorem mappingCylinder_latching_mono {K L : SSet.{u}} (f : K ⟶ L) [Mono f]
    (sq : latchingDiagram.{u}.PushoutObjObj latchingEdge f) : Mono sq.ι := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  have hp := sq.isPushout.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj m)
  exact Types.mono_of_isPushout_of_isPullback hp (mappingCylinderBottom_degree_isPullback f m)
    (NatTrans.congr_app sq.inl_ι m) (NatTrans.congr_app sq.inr_ι m)
    (fun _ _ _ _ h => (mono_iff_injective ((mappingCylinderBottom.app L).app m)).mp inferInstance h)

end

end HigherToposTheory.LabeledSimplicialResolution
