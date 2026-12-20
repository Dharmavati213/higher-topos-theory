module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCancellation
public import HigherToposTheory.Chapter3.EnrichedModel.FullModel
public import HigherToposTheory.Chapter1.ProperModelCategories

/-!
# Extending an invertible enriched edge

[HTT Lemma A.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=910),
April 2017, printed p. 892. The extension uses the given factorization of
the canonical map from the enriched walking arrow to the walking isomorphism.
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

private theorem isIso_localizedClassifiedEdge_iff_of_weakEquivalence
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

private theorem weakEquivalence_pushoutExtension
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [Cofibration i] [WeakEquivalence e]
    (f : walkingArrow (𝟙_ V) ⟶ C) [IsIso (localizedClassifiedEdge f)] :
    WeakEquivalence (pushout.inr i f) := by
  let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) f
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have hloc : IsIso (localizedClassifiedEdge (d.i ≫ d.p)) := d.fac.symm ▸ inferInstance
  let : IsIso (localizedClassifiedEdge d.i) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW d.i d.p).1 hloc
  let s₀ := IsPushout.of_hasPushout i d.i
  have s₁ : IsPushout (i ≫ e) d.i (pushout.inl (walkingArrowToIsomorphism V) d.i)
      (pushout.inr (walkingArrowToIsomorphism V) d.i) :=
    he.symm ▸ IsPushout.of_hasPushout (walkingArrowToIsomorphism V) d.i
  let q := s₀.desc (e ≫ pushout.inl (walkingArrowToIsomorphism V) d.i)
    (pushout.inr (walkingArrowToIsomorphism V) d.i) (by rw [← Category.assoc, s₁.w])
  have s₂ : IsPushout e (pushout.inl i d.i) (pushout.inl (walkingArrowToIsomorphism V) d.i) q :=
    s₁.of_left' s₀
  have hw₁ : WeakEquivalence q :=
    (isLeftProper_iff _).1 hProper s₂.flip inferInstance inferInstance
  have hh₁ : pushout.inr i d.i ≫ q = pushout.inr (walkingArrowToIsomorphism V) d.i :=
    s₀.inr_desc _ _ _
  have hgood : WeakEquivalence (pushout.inr (walkingArrowToIsomorphism V) d.i) := hInvert d.i
  have hleg : WeakEquivalence (pushout.inr i d.i) :=
    weakEquivalence_of_postcomp_of_fac hh₁
  let t₀ := s₀.flip
  have t₁ : IsPushout (d.i ≫ d.p) i (pushout.inr i f) (pushout.inl i f) := by
    rw [d.fac]
    exact (IsPushout.of_hasPushout i f).flip
  let t₂ := t₁.of_left' t₀
  have hw₂ : WeakEquivalence
      (t₀.desc (d.p ≫ pushout.inr i f) (pushout.inl i f) (by rw [← Category.assoc, t₁.w])) :=
    (isLeftProper_iff _).1 hProper t₂.flip inferInstance inferInstance
  have : WeakEquivalence (d.p ≫ pushout.inr i f) := by
    rw [t₂.w]
    infer_instance
  exact weakEquivalence_of_precomp d.p (pushout.inr i f)

/-- HTT Lemma A.3.5.3. The actual classified arrow in a fibrant enriched
category is invertible in its homotopy category exactly when it extends
along the given cofibration to the chosen walking-isomorphism replacement. -/
theorem localizedClassifiedEdge_isIso_iff_exists_extension
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
    {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
    (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
    [Cofibration i] [WeakEquivalence e] [IsFibrant C]
    (f : walkingArrow (𝟙_ V) ⟶ C) :
    IsIso (localizedClassifiedEdge f) ↔ ∃ j : E ⟶ C, i ≫ j = f := by
  constructor
  · intro h
    let : WeakEquivalence (pushout.inr i f) := weakEquivalence_pushoutExtension hW hProper hInvert i e he f
    let square : CommSq (𝟙 C) (pushout.inr i f) (terminal.from C) (terminal.from (pushout i f)) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    refine ⟨pushout.inl i f ≫ square.lift, ?_⟩
    rw [← Category.assoc, pushout.condition, Category.assoc, square.fac_left, Category.comp_id]
  · rintro ⟨j, rfl⟩
    have h : IsIso (localizedClassifiedEdge (i ≫ e)) :=
      he.symm ▸ isIso_localizedClassifiedEdge_walkingArrowToIsomorphism (V := V)
    have : IsIso (localizedClassifiedEdge i) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW i e).1 h
    rw [localizedClassifiedEdge_comp]
    exact (forgetHo j).map_isIso _

end

end HigherToposTheory.EnrichedModel
