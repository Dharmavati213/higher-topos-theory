module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.ProperModelCategories
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Yoneda

/-!
# Quillen adjunctions out of a left Bousfield localization

[HTT Proposition A.3.7.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930)
(April 9, 2017, printed pp. 912–913). The identity Quillen adjunction compares
the two model structures on the same category, and the two derived adjunctions
compare maps to the right adjoint on fibrant objects. Left properness of the
original source extends the test on cofibrant arrows to arbitrary trivial
cofibrations in the localized model.
-/

universe u v u' v'

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

variable {A : Type u} [Category.{v} A] [original : ModelCategory A]

/-- The cofibrations of the specified model structure on the same category. -/
abbrev modelCofibrations (M : ModelCategory A) : MorphismProperty A :=
  M.categoryWithCofibrations.cofibrations

/-- The weak equivalences of the specified model structure on the same category. -/
abbrev modelWeakEquivalences (M : ModelCategory A) : MorphismProperty A :=
  M.categoryWithWeakEquivalences.weakEquivalences

/-- Fibrancy for the specified model structure on the same category. -/
abbrev modelIsFibrant (M : ModelCategory A) (X : A) : Prop :=
  letI := M
  IsFibrant X

/-- The two class comparisons for a left Bousfield localization on the same category. -/
structure LeftBousfieldLocalization (A : Type u) [Category.{v} A] [original : ModelCategory A] where
  model : ModelCategory A
  cofibrations_eq : modelCofibrations model = modelCofibrations original
  weakEquivalences_le : modelWeakEquivalences original ≤ modelWeakEquivalences model

namespace LeftBousfieldLocalization

variable (h : LeftBousfieldLocalization A)

include h in
/-- The same identity functor is left Quillen from the original model to its localization. -/
theorem identityQuillen :
    @IsQuillenAdjunction A A _ _ original h.model (𝟭 A) (𝟭 A) Adjunction.id := by
  refine @IsQuillenAdjunction.mk A A _ _ original h.model _ _ _ ?_ ?_
  · intro X Y f hf
    change modelCofibrations h.model f
    rwa [h.cofibrations_eq]
  · intro X Y f hf
    change (modelCofibrations h.model ⊓ modelWeakEquivalences h.model) f
    rw [h.cofibrations_eq]
    exact ⟨hf.1, h.weakEquivalences_le f hf.2⟩

private noncomputable abbrev identityLeftDerived :=
  @IsQuillenAdjunction.leftDerived A A _ _ original h.model _ _ _ h.identityQuillen

private noncomputable abbrev identityRightDerived :=
  @IsQuillenAdjunction.rightDerived A A _ _ original h.model _ _ _ h.identityQuillen

private theorem identityDerived_inverts {X Y : A} (f : X ⟶ Y)
    (hf : modelWeakEquivalences h.model f) :
    IsIso (h.identityLeftDerived.map ((weakEquivalences A).Q.map f)) := by
  let Q := (weakEquivalences A).Q
  let Q' := (modelWeakEquivalences h.model).Q
  let α := @IsQuillenAdjunction.leftComparison A A _ _ original h.model _ _ _ h.identityQuillen
  let := @IsQuillenAdjunction.isLeftDerivedFunctor A A _ _ original h.model _ _ _
    h.identityQuillen
  have hinverts : (weakEquivalences A).IsInvertedBy ((𝟭 A) ⋙ Q') := by
    intro U V g hg
    exact Localization.inverts Q' _ g (h.weakEquivalences_le g hg)
  have : IsIso α := Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ hinverts
  have hQ : IsIso (Q'.map f) := Localization.inverts Q' _ f hf
  have hn := α.naturality f
  change h.identityLeftDerived.map (Q.map f) ≫ α.app Y = α.app X ≫ Q'.map f at hn
  apply (isIso_comp_right_iff _ (α.app Y)).1
  rw [hn]
  exact IsIso.comp_isIso' (NatIso.isIso_app_of_isIso α X) hQ

end LeftBousfieldLocalization

section OrdinaryAdjunction

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

private theorem precomp_bijective_of_isIso {S T : C} (f : S ⟶ T) [IsIso f] (Z : C) :
    Function.Bijective (fun g : T ⟶ Z ↦ f ≫ g) := by
  refine ⟨fun g h e ↦ (cancel_epi f).1 e, fun g ↦ ⟨inv f ≫ g, ?_⟩⟩
  change f ≫ inv f ≫ g = g
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

private theorem precomp_bijective_transport {S T Z Z' : C} (f : S ⟶ T) (e : Z ≅ Z')
    (h : Function.Bijective (fun g : T ⟶ Z ↦ f ≫ g)) :
    Function.Bijective (fun g : T ⟶ Z' ↦ f ≫ g) := by
  let eT : (T ⟶ Z') ≃ (T ⟶ Z) := (Iso.refl T).homCongr e.symm
  let eS : (S ⟶ Z) ≃ (S ⟶ Z') := (Iso.refl S).homCongr e
  have he : (fun g : T ⟶ Z' ↦ f ≫ g) = eS ∘ (fun g : T ⟶ Z ↦ f ≫ g) ∘ eT := by
    funext g
    simp [eS, eT, Category.assoc]
  rw [he]
  exact eS.bijective.comp (h.comp eT.bijective)

private theorem precomp_bijective_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {S T : C} (f : S ⟶ T) (Z : D) :
    Function.Bijective (fun g : F.obj T ⟶ Z ↦ F.map f ≫ g) ↔
      Function.Bijective (fun g : T ⟶ G.obj Z ↦ f ≫ g) := by
  let eT := adj.homEquiv T Z
  let eS := adj.homEquiv S Z
  have h₁ : (fun g : T ⟶ G.obj Z ↦ f ≫ g) =
      eS ∘ (fun g : F.obj T ⟶ Z ↦ F.map f ≫ g) ∘ eT.symm := by
    funext g
    simpa [eT, eS] using (adj.homEquiv_naturality_left f (eT.symm g)).symm
  have h₂ : (fun g : F.obj T ⟶ Z ↦ F.map f ≫ g) =
      eS.symm ∘ (fun g : T ⟶ G.obj Z ↦ f ≫ g) ∘ eT := by
    funext g
    exact ((adj.homEquiv_naturality_left_symm f (eT g)).trans
      (congrArg (F.map f ≫ ·) (eT.symm_apply_apply g))).symm
  exact ⟨fun h ↦ h₁.symm ▸ eS.bijective.comp (h.comp eT.symm.bijective),
    fun h ↦ h₂.symm ▸ eS.symm.bijective.comp (h.comp eT.bijective)⟩

end OrdinaryAdjunction

section QuillenAdjunction

variable {B : Type u'} [Category.{v'} B] [target : ModelCategory B]
  {F : A ⥤ B} {G : B ⥤ A} {adj : F ⊣ G} (h : IsQuillenAdjunction adj)

include h in
private theorem isFibrant_right_of_quillen (Z : B) [IsFibrant Z] : IsFibrant (G.obj Z) := by
  let := adj.isRightAdjoint
  rw [isFibrant_iff_of_isTerminal (G.map (terminal.from Z)) (terminalIsTerminal.isTerminalObj G _)]
  apply (fibration_iff _).2
  rw [← trivialCofibrations_rlp]
  intro X Y i hi
  apply (adj.hasLiftingProperty_iff i (terminal.from Z)).1
  have hp : fibrations B (terminal.from Z) := mem_fibrations _
  rw [← trivialCofibrations_rlp] at hp
  exact hp _ (h.map_trivialCofibration i hi)

variable (loc : LeftBousfieldLocalization A)

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)
local notation "Q[loc]" => MorphismProperty.Q (modelWeakEquivalences loc.model)

include loc in
private theorem inverts_of_preserves_local_fibrant
    (hfib : ∀ Z : B, IsFibrant Z → modelIsFibrant loc.model (G.obj Z))
    {S T : A} (f : S ⟶ T) (hf : modelWeakEquivalences loc.model f) :
    IsIso (h.leftDerived.map (Q[A].map f)) := by
  let image := h.leftDerived.map (Q[A].map f)
  apply isIso_of_coyoneda_map_bijective image
  intro Z
  -- Every object of the target homotopy category comes from a fibrant representative.
  let Z₀ := Q[B].objPreimage Z
  let Zf := FibrantObject.HoCat.resolutionObj Z₀
  let p := FibrantObject.HoCat.iResolutionObj Z₀
  have : IsIso (Q[B].map p) := Localization.inverts Q[B] _ p (mem_weakEquivalences p)
  let e : Z ≅ Q[B].obj Zf := (Q[B].objObjPreimageIso Z).symm ≪≫
    asIso (Q[B].map p)
  refine precomp_bijective_transport image e.symm ?_
  apply (precomp_bijective_adjunction h.derivedAdjunction (Q[A].map f) (Q[B].obj Zf)).2
  have hG : modelIsFibrant loc.model (G.obj Zf) := hfib Zf inferInstance
  have := loc.identityDerived_inverts f hf
  let adjId := @IsQuillenAdjunction.derivedAdjunction A A _ _ original loc.model _ _ _
    loc.identityQuillen
  have hlocal : Function.Bijective (fun g :
      Q[A].obj T ⟶ loc.identityRightDerived.obj (Q[loc].obj (G.obj Zf)) ↦ Q[A].map f ≫ g) :=
    (precomp_bijective_adjunction adjId (Q[A].map f)
      (Q[loc].obj (G.obj Zf))).1 (precomp_bijective_of_isIso _ _)
  -- Both right derived comparisons identify their values with the original Q[A](G Zf).
  let β := @IsQuillenAdjunction.rightComparison A A _ _ original loc.model _ _ _
    loc.identityQuillen
  have : IsIso (β.app (G.obj Zf)) :=
    @IsQuillenAdjunction.isIso_rightComparison A A _ _ original loc.model _ _ _
      loc.identityQuillen _ hG
  let comparison := (asIso (β.app (G.obj Zf))).symm ≪≫ asIso (h.rightComparison.app Zf)
  exact precomp_bijective_transport (Q[A].map f) comparison hlocal

include h loc in
private theorem quillen_of_inverts (proper : IsLeftProper A)
    (hinv : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), modelWeakEquivalences loc.model f →
      IsIso (h.leftDerived.map (Q[A].map f))) :
    @IsQuillenAdjunction A B _ _ loc.model target F G adj := by
  refine @IsQuillenAdjunction.mk A B _ _ loc.model target _ _ _ ?_ ?_
  · intro X Y f hf
    apply h.map_cofibration
    change modelCofibrations original f
    rw [← loc.cofibrations_eq]
    exact hf
  · intro X Y f hf
    have hcof : Cofibration f := (cofibration_iff f).2 (by
      change modelCofibrations original f
      rw [← loc.cofibrations_eq]
      exact hf.1)
    -- Start with the original cofibrant replacement so the left comparison applies.
    let q := CofibrantObject.HoCat.pResolutionObj X
    let d := factorizationData (cofibrations A) (trivialFibrations A) (q ≫ f)
    have hj : Cofibration d.i := (cofibration_iff _).2 d.hi
    have hp : WeakEquivalence d.p := ((mem_trivialFibrations_iff _).1 d.hp).2
    have hX : IsCofibrant (CofibrantObject.HoCat.resolutionObj X) := inferInstance
    have hY : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
    have hjloc : modelWeakEquivalences loc.model d.i := by
      have : (modelWeakEquivalences loc.model).HasTwoOutOfThreeProperty := loc.model.cm2
      apply (modelWeakEquivalences loc.model).of_postcomp d.i d.p
        (loc.weakEquivalences_le _ (mem_weakEquivalences d.p))
      rw [d.fac]
      exact (modelWeakEquivalences loc.model).comp_mem _ _
        (loc.weakEquivalences_le _ (mem_weakEquivalences q)) hf.2
    have himage : trivialCofibrations B (F.map d.i) := by
      refine (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 (h.map_cofibration _ d.hi),
        (weakEquivalence_iff_localization_isIso _).2 ?_⟩
      have := hinv d.i hjloc
      have eq := h.leftComparison.naturality d.i
      change h.leftDerived.map (Q[A].map d.i) ≫ h.leftComparison.app d.Z =
        h.leftComparison.app (CofibrantObject.HoCat.resolutionObj X) ≫ Q[B].map (F.map d.i) at eq
      apply (isIso_comp_left_iff (h.leftComparison.app
        (CofibrantObject.HoCat.resolutionObj X)) _).1
      rw [← eq]
      infer_instance
    -- The cobase change along d.i uses left properness in the original source.
    let k := pushout.inr d.i q
    let e := pushout.desc d.p f d.fac
    have hke : k ≫ e = f := pushout.inr_desc _ _ _
    have hwInl : WeakEquivalence (pushout.inl d.i q) :=
      (isLeftProper_iff A).1 proper (IsPushout.of_hasPushout d.i q) hj inferInstance
    have he : WeakEquivalence e :=
      weakEquivalence_of_precomp_of_fac (pushout.inl_desc d.p f d.fac)
    have hk : trivialCofibrations B (F.map k) := by
      let := adj.isLeftAdjoint
      exact (trivialCofibrations B).of_isPushout
        ((IsPushout.of_hasPushout d.i q).flip.map F) himage
    let eFac := factorizationData (trivialCofibrations A) (fibrations A) e
    have hleft : WeakEquivalence eFac.i := ((mem_trivialCofibrations_iff _).1 eFac.hi).2
    have hright : WeakEquivalence eFac.p := weakEquivalence_of_precomp_of_fac eFac.fac
    have hright' : trivialFibrations A eFac.p :=
      (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 eFac.hp, hright⟩
    have fac : (k ≫ eFac.i) ≫ eFac.p = f := by rw [Category.assoc, eFac.fac, hke]
    -- Lifting against the original trivial fibration exhibits the actual f as a retract.
    let sq : CommSq (k ≫ eFac.i) f eFac.p (𝟙 Y) :=
      ⟨by rw [fac, Category.comp_id]⟩
    have : HasLiftingProperty f eFac.p := by
      exact (show (cofibrations A).rlp eFac.p from (cofibrations_rlp A).symm ▸ hright')
        f (mem_cofibrations f)
    let r : RetractArrow f (k ≫ eFac.i) :=
      { i := Arrow.homMk (𝟙 X) sq.lift (by simp)
        r := Arrow.homMk (𝟙 X) eFac.p (by simpa using fac.symm)
        retract := by
          ext
          · simp
          · exact sq.fac_right }
    exact (trivialCofibrations B).of_retract (r.map F) (by
      rw [Functor.map_comp]
      exact (trivialCofibrations B).comp_mem _ _ hk (h.map_trivialCofibration _ eFac.hi))

/-- HTT Proposition A.3.7.9. For the same Quillen adjunction, being Quillen out of
the localized source, inverting its weak equivalences under the original total
left derived functor, and carrying the original target's fibrant objects into
the localized source's fibrant objects are equivalent. -/
theorem bousfieldQuillenTransfer (proper : IsLeftProper A) :
    let quillen := @IsQuillenAdjunction A B _ _ loc.model target F G adj
    let inverts := ∀ ⦃X Y : A⦄ (f : X ⟶ Y), modelWeakEquivalences loc.model f →
      IsIso (h.leftDerived.map (Q[A].map f))
    let preserves := ∀ Z : B, IsFibrant Z → modelIsFibrant loc.model (G.obj Z)
    (quillen ↔ inverts) ∧ (inverts ↔ preserves) := by
  have hp := fun (q : @IsQuillenAdjunction A B _ _ loc.model target F G adj)
      (Z : B) (hf : IsFibrant Z) ↦
    @isFibrant_right_of_quillen A _ loc.model B _ target _ _ _ q Z hf
  have hi := fun (hf : ∀ Z : B, IsFibrant Z → modelIsFibrant loc.model (G.obj Z))
      ⦃X Y : A⦄ (f : X ⟶ Y) (hw : modelWeakEquivalences loc.model f) ↦
    inverts_of_preserves_local_fibrant h loc hf f hw
  have hq := quillen_of_inverts h loc proper
  exact ⟨⟨fun q ↦ hi (hp q), hq⟩, ⟨fun i ↦ hp (hq i), hi⟩⟩

end QuillenAdjunction

end HigherToposTheory
