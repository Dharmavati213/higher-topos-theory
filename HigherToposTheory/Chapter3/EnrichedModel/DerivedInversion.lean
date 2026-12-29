module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCancellation
public import HigherToposTheory.Chapter3.EnrichedModel.FullModel
public import HigherToposTheory.Chapter1.ProperModelCategories

/-!
# Derived inversion of an enriched arrow

[HTT Remark A.3.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=880),
April 2017, printed pp. 862–863. The walking isomorphism and localized edge use
the original objects and maps also used by HTT A.3.5.3 (Book #1066).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

/-- The two objects of the enriched walking isomorphism. -/
inductive WalkingIsomorphismObject (V : Type u) : Type w
  | source
  | target

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

instance walkingIsomorphismEnrichment : EnrichedCategory V (WalkingIsomorphismObject.{w} V) where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := (λ_ (𝟙_ V)).hom
  id_comp := by intros; simp
  comp_id := by intros; simp [unitors_equal]
  assoc := by intros; monoidal

/-- The enriched walking isomorphism has the unit object as every hom. -/
def walkingIsomorphism : EnrichedCat.{w,u,w} V :=
  EnrichedCat.of V (WalkingIsomorphismObject.{w} V)

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The canonical inclusion of the forward enriched arrow into the walking isomorphism. -/
def walkingArrowToIsomorphism :
    walkingArrow (𝟙_ V) ⟶ walkingIsomorphism V :=
  WalkingArrow.desc (𝟙_ V) WalkingIsomorphismObject.source WalkingIsomorphismObject.target (𝟙 _)

variable {V} [ModelCategory V] [(weakEquivalences V).IsMonoidal]

open Functor.LaxMonoidal

/-- The localized monoidal base in which the enriched homotopy category is formed. -/
abbrev localizedBase (V : Type u) [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
    [(weakEquivalences V).IsMonoidal] :=
  CategoryTheory.LocalizedMonoidal (weakEquivalences V).Q (weakEquivalences V) (Iso.refl _)

/-- The image of the given arrow in the localized enrichment of the original category. -/
def localizedClassifiedEdge {C : EnrichedCat.{w,u,w} V} (f : walkingArrow (𝟙_ V) ⟶ C) :
    ForgetEnrichment.of (localizedBase V)
        (show TransportEnrichment (homotopyBase V) C from f.obj WalkingArrow.Obj.source) ⟶
      ForgetEnrichment.of (localizedBase V)
        (show TransportEnrichment (homotopyBase V) C from f.obj WalkingArrow.Obj.target) :=
  ForgetEnrichment.homOf _ (ε (homotopyBase V) ≫
    (homotopyBase V).map (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target))

set_option backward.isDefEq.respectTransparency false in
theorem localizedClassifiedEdge_comp {C D : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D) :
    localizedClassifiedEdge (f ≫ g) = (forgetHo g).map (localizedClassifiedEdge f) := by
  let L := homotopyBase V
  let a : walkingArrow (𝟙_ V) := WalkingArrow.Obj.source
  let b : walkingArrow (𝟙_ V) := WalkingArrow.Obj.target
  have h : L.map ((f ≫ g).map a b) = L.map (f.map a b) ≫ L.map (g.map (f.obj a) (f.obj b)) :=
    L.map_comp (f.map a b) (g.map (f.obj a) (f.obj b))
  let x : TransportEnrichment L D := g.obj (f.obj a)
  let y : TransportEnrichment L D := g.obj (f.obj b)
  change ForgetEnrichment.homOf (localizedBase V) (X := x) (Y := y)
      (ε L ≫ L.map ((f ≫ g).map a b)) =
    ForgetEnrichment.homOf (localizedBase V) (X := x) (Y := y)
      ((ε L ≫ L.map (f.map a b)) ≫ L.map (g.map (f.obj a) (f.obj b)))
  rw (config := {transparency := .default}) [h, Category.assoc]

private abbrev LocalizedWalkingIsomorphism (V : Type u) [Category.{w} V] [MonoidalCategory V]
    [ModelCategory V] [(weakEquivalences V).IsMonoidal] :=
  TransportEnrichment (homotopyBase V) (walkingIsomorphism V)

private def localizedWalkingHom (a b : LocalizedWalkingIsomorphism V) :
    ForgetEnrichment.of (localizedBase V) a ⟶ ForgetEnrichment.of (localizedBase V) b :=
  ForgetEnrichment.homOf _ (ε (homotopyBase V))

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem localizedWalkingHom_comp (a b c : LocalizedWalkingIsomorphism V) :
    localizedWalkingHom a b ≫ localizedWalkingHom b c = localizedWalkingHom a c := by
  let L := homotopyBase V
  unfold localizedWalkingHom
  refine (ForgetEnrichment.homOf_comp (localizedBase V) (X := a) (Y := b) (Z := c)
    (ε L) (ε L)).symm.trans ?_
  congr 1
  change (λ_ (𝟙_ _)).inv ≫ (ε L ⊗ₘ ε L) ≫ μ L (𝟙_ V) (𝟙_ V) ≫ L.map (λ_ (𝟙_ V)).hom = ε L
  rw [← Functor.LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom]
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem localizedWalkingHom_id (a : LocalizedWalkingIsomorphism V) :
    localizedWalkingHom a a = 𝟙 _ := by
  unfold localizedWalkingHom
  rw [← ForgetEnrichment.homOf_eId]
  congr 1
  let L := homotopyBase V
  change ε L = ε L ≫ L.map (𝟙 (𝟙_ V))
  rw [L.map_id, Category.comp_id]

theorem isIso_localizedClassifiedEdge_walkingArrowToIsomorphism :
    IsIso (localizedClassifiedEdge (walkingArrowToIsomorphism V)) := by
  let a : LocalizedWalkingIsomorphism V := WalkingIsomorphismObject.source
  let b : LocalizedWalkingIsomorphism V := WalkingIsomorphismObject.target
  have h : localizedClassifiedEdge (walkingArrowToIsomorphism V) = localizedWalkingHom a b := by
    let L := homotopyBase V
    unfold localizedClassifiedEdge localizedWalkingHom
    let ff : 𝟙_ V ⟶ 𝟙_ V := 𝟙 _
    change ForgetEnrichment.homOf (localizedBase V) (X := a) (Y := b) (ε L ≫ L.map ff) =
      ForgetEnrichment.homOf (localizedBase V) (X := a) (Y := b) (ε L)
    exact congrArg (ForgetEnrichment.homOf (localizedBase V) (X := a) (Y := b))
      (show ε L ≫ L.map ff = ε L from by rw [show ff = 𝟙 _ from rfl, L.map_id, Category.comp_id])
  rw [h]
  exact ⟨⟨localizedWalkingHom b a, (localizedWalkingHom_comp a b a).trans (localizedWalkingHom_id a),
    (localizedWalkingHom_comp b a b).trans (localizedWalkingHom_id b)⟩⟩

variable [ModelCategory (EnrichedCat.{w,u,w} V)]

/-- The strict cofibration form of the invertibility hypothesis A.3.2.12
for the original enriched model category. -/
def EnrichedInvertibility : Prop :=
  ∀ {C : EnrichedCat.{w,u,w} V} (f : walkingArrow (𝟙_ V) ⟶ C)
    [Cofibration f] [IsIso (localizedClassifiedEdge f)],
    WeakEquivalence (pushout.inr (walkingArrowToIsomorphism V) f)

theorem isIso_localizedClassifiedEdge_iff_of_weakEquivalence
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {C D : EnrichedCat.{w,u,w} V} (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D)
    [WeakEquivalence g] :
    IsIso (localizedClassifiedEdge (f ≫ g)) ↔ IsIso (localizedClassifiedEdge f) := by
  have hg : enrichedWeakEquivalences V g := hW ▸ ((weakEquivalence_iff _).1 inferInstance)
  let F := forgetHo g
  let hF : F.FullyFaithful := underlyingFullyFaithful (transport (homotopyBase V) g)
    (fun x y ↦ Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      ((weakEquivalence_iff _).1 (hg.1 x y)))
  let : F.Full := hF.full
  let : F.Faithful := hF.faithful
  rw [localizedClassifiedEdge_comp]
  constructor
  · intro h
    let : IsIso (F.map (localizedClassifiedEdge f)) := h
    exact isIso_of_reflects_iso _ F
  · intro h
    let : IsIso (localizedClassifiedEdge f) := h
    exact F.map_isIso _

section PushoutComparison

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- Compare replacement-based inversion with the strict pushout of the same original edge. -/
def strictInversionComparison {E C : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (e : E ⟶ walkingIsomorphism V)
    (he : i ≫ e = walkingArrowToIsomorphism V) (f : walkingArrow (𝟙_ V) ⟶ C) :
    pushout i f ⟶ pushout (walkingArrowToIsomorphism V) f :=
  (IsPushout.of_hasPushout i f).desc (e ≫ pushout.inl (walkingArrowToIsomorphism V) f)
    (pushout.inr (walkingArrowToIsomorphism V) f)
    (by rw [← Category.assoc, he, pushout.condition])

@[reassoc (attr := simp)]
theorem inl_strictInversionComparison {E C : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (e : E ⟶ walkingIsomorphism V)
    (he : i ≫ e = walkingArrowToIsomorphism V) (f : walkingArrow (𝟙_ V) ⟶ C) :
    pushout.inl i f ≫ strictInversionComparison i e he f =
      e ≫ pushout.inl (walkingArrowToIsomorphism V) f := by
  exact (IsPushout.of_hasPushout i f).inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_strictInversionComparison {E C : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (e : E ⟶ walkingIsomorphism V)
    (he : i ≫ e = walkingArrowToIsomorphism V) (f : walkingArrow (𝟙_ V) ⟶ C) :
    pushout.inr i f ≫ strictInversionComparison i e he f =
      pushout.inr (walkingArrowToIsomorphism V) f := by
  exact (IsPushout.of_hasPushout i f).inr_desc _ _ _

/-- For a cofibrant classifier the comparison is the left-proper pushout of the
weak-equivalence leg of the replacement. -/
theorem weakEquivalence_strictInversionComparison
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V))
    {E C : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (e : E ⟶ walkingIsomorphism V)
    (he : i ≫ e = walkingArrowToIsomorphism V) [WeakEquivalence e]
    (f : walkingArrow (𝟙_ V) ⟶ C) [Cofibration f] :
    WeakEquivalence (strictInversionComparison i e he f) := by
  let s₀ := IsPushout.of_hasPushout i f
  have s₁ : IsPushout (i ≫ e) f (pushout.inl (walkingArrowToIsomorphism V) f)
      (pushout.inr (walkingArrowToIsomorphism V) f) :=
    he.symm ▸ IsPushout.of_hasPushout (walkingArrowToIsomorphism V) f
  have s₂ : IsPushout e (pushout.inl i f) (pushout.inl (walkingArrowToIsomorphism V) f)
      (strictInversionComparison i e he f) := s₁.of_left' s₀
  exact (isLeftProper_iff _).1 hProper s₂.flip inferInstance inferInstance

/-- The map between replacement pushouts induced by an enriched functor under
the original walking arrow. -/
def derivedInversionMap {E C D : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D) :
    pushout i f ⟶ pushout i (f ≫ g) :=
  ((IsPushout.of_hasPushout i f).flip).desc (g ≫ pushout.inr i (f ≫ g))
    (pushout.inl i (f ≫ g)) (by rw [← Category.assoc, pushout.condition])

@[reassoc (attr := simp)]
theorem inl_derivedInversionMap {E C D : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D) :
    pushout.inl i f ≫ derivedInversionMap i f g = pushout.inl i (f ≫ g) := by
  exact ((IsPushout.of_hasPushout i f).flip).inr_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_derivedInversionMap {E C D : EnrichedCat.{w,u,w} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D) :
    pushout.inr i f ≫ derivedInversionMap i f g = g ≫ pushout.inr i (f ≫ g) := by
  exact ((IsPushout.of_hasPushout i f).flip).inl_desc _ _ _

/-- The replacement-based construction preserves weak equivalences under
the original walking arrow, including when either classifier is not cofibrant. -/
theorem weakEquivalence_derivedInversionMap
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V))
    {E C D : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E) [Cofibration i]
    (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D) [WeakEquivalence g] :
    WeakEquivalence (derivedInversionMap i f g) := by
  have s : IsPushout g (pushout.inr i f) (pushout.inr i (f ≫ g))
      (derivedInversionMap i f g) :=
    ((IsPushout.of_hasPushout i (f ≫ g)).flip).of_left' ((IsPushout.of_hasPushout i f).flip)
  exact (isLeftProper_iff _).1 hProper s.flip inferInstance inferInstance

end PushoutComparison

/-- The replacement-based invertibility condition allows arbitrary original
classifiers of arrows invertible in the localized enriched category. -/
def EnrichedDerivedInvertibility {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E) : Prop :=
  ∀ {C : EnrichedCat.{w,u,w} V} (f : walkingArrow (𝟙_ V) ⟶ C)
    [IsIso (localizedClassifiedEdge f)], WeakEquivalence (pushout.inr i f)

/-- HTT Remark A.3.2.14. The strict invertibility axiom on cofibrant classifiers
is equivalent to the derived condition on arbitrary classifiers, for any
supplied cofibration followed by a weak equivalence to the walking isomorphism. -/
theorem enrichedInvertibility_iff_derived
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V))
    {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [Cofibration i] [WeakEquivalence e] :
    EnrichedInvertibility (V := V) ↔ EnrichedDerivedInvertibility i := by
  constructor
  · intro hInvert C f _
    let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) f
    let : Cofibration d.i := (cofibration_iff _).2 d.hi
    let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
    have hloc : IsIso (localizedClassifiedEdge (d.i ≫ d.p)) := d.fac.symm ▸ inferInstance
    let : IsIso (localizedClassifiedEdge d.i) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW d.i d.p).1 hloc
    let : WeakEquivalence (strictInversionComparison i e he d.i) :=
      weakEquivalence_strictInversionComparison hProper i e he d.i
    let : WeakEquivalence (pushout.inr (walkingArrowToIsomorphism V) d.i) := hInvert d.i
    let : WeakEquivalence (pushout.inr i d.i) :=
      weakEquivalence_of_postcomp_of_fac (inr_strictInversionComparison i e he d.i)
    let : WeakEquivalence (derivedInversionMap i d.i d.p) :=
      weakEquivalence_derivedInversionMap hProper i d.i d.p
    have h : WeakEquivalence (pushout.inr i (d.i ≫ d.p)) :=
      weakEquivalence_of_precomp_of_fac (inr_derivedInversionMap i d.i d.p).symm
    exact d.fac ▸ h
  · intro hInvert C f _ _
    let : WeakEquivalence (pushout.inr i f) := hInvert f
    let : WeakEquivalence (strictInversionComparison i e he f) :=
      weakEquivalence_strictInversionComparison hProper i e he f
    rw [← inr_strictInversionComparison i e he f]
    infer_instance

end

end HigherToposTheory.EnrichedModel
