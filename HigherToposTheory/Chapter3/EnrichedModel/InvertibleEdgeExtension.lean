module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion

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

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w,u,w} V)]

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
