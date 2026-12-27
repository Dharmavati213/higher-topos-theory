module

import HigherToposTheory.Chapter1.EnrichedSmallObjectRepair

/-!
# Examples for the sharp tensor-closure repair (HTT Remark A.1.2.6 / Hub #3427)

Discriminating positive instances, satisfiability witnesses, and negative
controls exercising the exported theorems of
`HigherToposTheory.Chapter1.EnrichedSmallObjectRepair`:

1. **Boolean powerset positive witness (`Ω = Bool`, `G = {{false}}`)**:
   Exercises `boolFalseSingletonFamily_enrichedFactorization`,
   `powerset_forced_middle`, and `powerset_enrichedFactorization_tfae` to
   produce an enriched functorial factorization with strictly nontrivial middle
   `{false}` on `∅ ⟶ univ`, even though `G` itself is not closed under
   meet-tensoring (`{true} ∩ {false} = ∅ ∉ G`).
2. **Boolean powerset negative controls (`G' = {{false}, univ}` and `{univ}`)**:
   Exercises `boolMixedFamily_no_enrichedFactorization` and
   `powerset_enrichedFactorization_tfae` to show that neither `{{false}, univ}`
   nor `{univ}` admits an enriched functorial factorization.
3. **General sharp TFAE & accessible enriched factorization witness**:
   Instantiates `enrichedSmallObjectFactorization_tfae` and
   `exists_accessible_enrichedSmallObjectFactorization` on the concrete
   locally presentable self-enriched category `PowersetCat Bool` with
   `I = powersetGenerators boolFalseSingletonFamily`, obtaining both split-epi
   enriched lifting comparisons (`enrichedLiftingComparison`) and a `κ`-accessible
   endpoint-preserving enriched functorial factorization.
4. **`ℤ`-Set rank negative control and positive contrast**:
   Exercises `isCardinalPresentable_zReg_aleph0`,
   `isCardinalPresentable_zEmpty_aleph0`, `isCardinalPresentable_zRegPair_aleph0`,
   `zSetGenerators_rlp_iff_isIso`, `weakSaturation_zSetGenerators_eq_top`,
   `zReg_tensor_zReg_not_aleph0_presentable`, `zReg_ihom_not_finitelyAccessible`,
   `zReg_weightedAttachment_not_finitelyAccessible`, and
   `zSetTrivialEnrichedFactorization_spec`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory HigherToposTheory
open HigherToposTheory.EnrichedSmallObjectRepair
open scoped CategoryTheory.SemilatticeInf CategoryTheory.MonoidalClosed

attribute [local instance] Cardinal.fact_isRegular_aleph0

noncomputable section

open scoped Classical in
private def powersetBoolEquiv :
    PowersetCat Bool ≌ EnrichedSmallObjectObstruction.BooleanSquare where
  functor :=
    { obj s := (decide (false ∈ (s : Set Bool)), decide (true ∈ (s : Set Bool)))
      map {s t} h := homOfLE (by
        have hst : s ≤ t := leOfHom h
        constructor
        · by_cases hf : false ∈ (s : Set Bool)
          · simp [hf, show false ∈ (t : Set Bool) from hst hf]
          · simp [hf]
        · by_cases ht : true ∈ (s : Set Bool)
          · simp [ht, show true ∈ (t : Set Bool) from hst ht]
          · simp [ht]) }
  inverse :=
    { obj p := {b : Bool | if b then p.2 else p.1}
      map {p q} h := homOfLE (by
        intro b hb
        have hpq := leOfHom h
        cases b
        · exact hpq.1 hb
        · exact hpq.2 hb) }
  unitIso := NatIso.ofComponents (fun s ↦ eqToIso (by
    apply Set.ext
    intro b
    cases b <;> exact decide_eq_true_iff.symm)) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun p ↦
    { hom := homOfLE ⟨Bool.le_iff_imp.2 (fun h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h),
        Bool.le_iff_imp.2 (fun h ↦ @of_decide_eq_true _ (Classical.propDecidable _) h)⟩
      inv := homOfLE ⟨Bool.le_iff_imp.2 (fun h ↦ @decide_eq_true _ (Classical.propDecidable _) h),
        Bool.le_iff_imp.2 (fun h ↦ @decide_eq_true _ (Classical.propDecidable _) h)⟩ }) (fun _ ↦ Subsingleton.elim _ _)

private theorem isLocallyPresentable_powersetBool :
    IsLocallyPresentable.{0} (PowersetCat Bool) := by
  let : IsLocallyPresentable.{0} EnrichedSmallObjectObstruction.BooleanSquare :=
    EnrichedSmallObjectObstruction.isLocallyPresentable
  obtain ⟨κ, hκ, hPres⟩ :=
    (⊤ : ObjectProperty EnrichedSmallObjectObstruction.BooleanSquare).le_isCardinalPresentable
  refine ⟨⟨κ, hκ, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2 ?_⟩⟩
  refine ⟨⊤, inferInstance, ObjectProperty.isStrongGenerator_iff.2 ⟨?_, ?_⟩, ?_⟩
  · intro _ _ _ _ _
    exact Subsingleton.elim _ _
  · intro X Y i _ hi
    obtain ⟨r, _⟩ := hi Y trivial (𝟙 Y)
    exact (Iso.mk i r (Subsingleton.elim _ _) (Subsingleton.elim _ _)).isIso_hom
  · intro x _
    have : IsCardinalPresentable (powersetBoolEquiv.functor.obj x) κ := hPres _ trivial
    have : IsCardinalPresentable ((powersetBoolEquiv.functor ⋙ powersetBoolEquiv.inverse).obj x) κ :=
      isCardinalPresentable_of_equivalence (powersetBoolEquiv.functor.obj x) κ powersetBoolEquiv.symm
    exact isCardinalPresentable_of_iso (powersetBoolEquiv.unitIso.app x).symm κ

/-- Positive witness on `PowersetCat Bool` with `G = {{false}}`:
an enriched functorial factorization exists with strictly nontrivial forced
middle `{false}` on `∅ ⟶ univ`, even though `{true} ∩ {false} ∉ G`. -/
example :
    (∃ T : EnrichedFunctor (PowersetCat Bool) (Fin 2 ⥤ PowersetCat Bool)
        (Fin 3 ⥤ PowersetCat Bool),
      (∀ f, IsOriginalPowersetFactorization boolFalseSingletonFamily f (T.obj f)) ∧
      (T.obj (arrowOfHom (homOfLE (Set.empty_subset Set.univ) :
        (∅ : PowersetCat Bool) ⟶ Set.univ))).obj 1 = ({false} : Set Bool)) ∧
    (({true} : Set Bool) ∩ {false} ∉ boolFalseSingletonFamily) := by
  obtain ⟨⟨T, hT⟩, hnot⟩ := boolFalseSingletonFamily_enrichedFactorization
  refine ⟨⟨T, hT, ?_⟩, hnot⟩
  let q : Fin 2 ⥤ PowersetCat Bool :=
    arrowOfHom (homOfLE (Set.empty_subset Set.univ) : (∅ : PowersetCat Bool) ⟶ Set.univ)
  rw [powerset_forced_middle boolFalseSingletonFamily (hT q)]
  apply Set.ext
  intro b
  change b ∈ (∅ : Set Bool) ∪ powersetSupport boolFalseSingletonFamily Set.univ ↔
    b ∈ ({false} : Set Bool)
  simp only [Set.empty_union, mem_powersetSupport_iff, boolFalseSingletonFamily,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl, _, hb⟩
    exact hb
  · rintro rfl
    exact ⟨{false}, rfl, Set.subset_univ _, rfl⟩

/-- Negative control 1 on `PowersetCat Bool`: adjoining `{false}` to `{univ}`
(`boolMixedFamily = {{false}, univ}`) still obstructs enriched functorial
factorization. -/
example :
    ¬ ∃ T : EnrichedFunctor (PowersetCat Bool) (Fin 2 ⥤ PowersetCat Bool)
        (Fin 3 ⥤ PowersetCat Bool),
      ∀ f, IsOriginalPowersetFactorization boolMixedFamily f (T.obj f) :=
  boolMixedFamily_no_enrichedFactorization

/-- Negative control 2 on `PowersetCat Bool`: the single generator `{univ}`
(matching `EnrichedSmallObjectObstruction`) also fails `powerset_enrichedFactorization_tfae`. -/
example :
    ¬ ∃ T : EnrichedFunctor (PowersetCat Bool) (Fin 2 ⥤ PowersetCat Bool)
        (Fin 3 ⥤ PowersetCat Bool),
      ∀ f, IsOriginalPowersetFactorization ({Set.univ} : Set (Set Bool)) f (T.obj f) := by
  have hiff := (powerset_enrichedFactorization_tfae Bool {Set.univ}).out 1 3
  rw [hiff]
  intro h
  have hmem : ({false} : Set Bool) ∈ ({Set.univ} : Set (Set Bool)) :=
    h false (mem_powersetSupport_iff.2 ⟨Set.univ, rfl, le_rfl, trivial⟩)
  have htrue : true ∈ ({false} : Set Bool) := by
    rw [Set.mem_singleton_iff.1 hmem]
    trivial
  exact Bool.false_ne_true (Set.mem_singleton_iff.1 htrue).symm

/-- Concrete satisfiability witness for `enrichedSmallObjectFactorization_tfae`
and `exists_accessible_enrichedSmallObjectFactorization` on `PowersetCat Bool`
with `I = powersetGenerators boolFalseSingletonFamily`. -/
example :
    (∀ ⦃A B X Z : PowersetCat Bool⦄ (ℓ : A ⟶ B) (r : X ⟶ Z),
      weakSaturation.{0} (powersetGenerators boolFalseSingletonFamily) ℓ →
      (powersetGenerators boolFalseSingletonFamily).rlp r →
      IsSplitEpi (enrichedLiftingComparison (PowersetCat Bool) ℓ r)) ∧
    (∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular)
        (F : EnrichedFactorizationFunctor (PowersetCat Bool) (PowersetCat Bool)),
      IsEnrichedFunctorialFactorization (PowersetCat Bool)
        (weakSaturation.{0} (powersetGenerators boolFalseSingletonFamily))
        (powersetGenerators boolFalseSingletonFamily).rlp F ∧
      (underlyingOrdinaryFunctor (V := PowersetCat Bool) F).IsCardinalAccessible κ) := by
  let : IsLocallyPresentable.{0} (PowersetCat Bool) := isLocallyPresentable_powersetBool
  let : MorphismProperty.IsSmall.{0} (powersetGenerators boolFalseSingletonFamily) :=
    ⟨inferInstance⟩
  have hTensor : ∀ (W : PowersetCat Bool) ⦃A B : PowersetCat Bool⦄ (ℓ : A ⟶ B),
      weakSaturation.{0} (powersetGenerators boolFalseSingletonFamily) ℓ →
      weakSaturation.{0} (powersetGenerators boolFalseSingletonFamily)
        (((powersetEnrichedTensors Bool).tensorCoefficient W).map ℓ) :=
    ((powerset_enrichedFactorization_tfae Bool boolFalseSingletonFamily).out 1 4).1
      boolFalseSingletonFamily_enrichedFactorization.1
  have hGen : ∀ (W : PowersetCat Bool) ⦃A B : PowersetCat Bool⦄ (i : A ⟶ B),
      powersetGenerators boolFalseSingletonFamily i →
      weakSaturation.{0} (powersetGenerators boolFalseSingletonFamily)
        (((powersetEnrichedTensors Bool).tensorCoefficient W).map i) :=
    fun W _ _ i hi ↦ hTensor W i (le_weakSaturation _ _ hi)
  have hSplit :
      ∀ ⦃A B X Z : PowersetCat Bool⦄ (ℓ : A ⟶ B) (r : X ⟶ Z),
        weakSaturation.{0} (powersetGenerators boolFalseSingletonFamily) ℓ →
        (powersetGenerators boolFalseSingletonFamily).rlp r →
        IsSplitEpi (enrichedLiftingComparison (PowersetCat Bool) ℓ r) :=
    ((enrichedSmallObjectFactorization_tfae (V := PowersetCat Bool)
      (powersetEnrichedTensors Bool) (powersetEnrichedCotensors Bool)
      (powersetGenerators boolFalseSingletonFamily)).out 3 2).1 hTensor
  exact ⟨hSplit,
    exists_accessible_enrichedSmallObjectFactorization (V := PowersetCat Bool)
      (powersetEnrichedTensors Bool) (powersetEnrichedCotensors Bool)
      (powersetGenerators boolFalseSingletonFamily) hGen⟩

/-- `ℤ`-Set rank negative control and positive contrast:
all generator endpoints (`zEmpty`, `zRegPair`, `zReg`) are `ℵ₀`-presentable and
`weakSaturation zSetGenerators = ⊤` (with `rlp = IsIso`), yet `zReg ⊗ zReg` is
not `ℵ₀`-presentable, `[zReg, -]` and the weighted attachment `zReg ⊗ [zReg, -]`
are not `ℵ₀`-accessible, while `zSetTrivialEnrichedFactorization` is an
`ℵ₀`-accessible enriched functorial factorization. -/
example :
    IsCardinalPresentable zEmpty Cardinal.aleph0.{0} ∧
    IsCardinalPresentable zRegPair Cardinal.aleph0.{0} ∧
    IsCardinalPresentable zReg Cardinal.aleph0.{0} ∧
    weakSaturation.{0} zSetGenerators = ⊤ ∧
    (∀ ⦃X Y : ZSet⦄ (p : X ⟶ Y), zSetGenerators.rlp p ↔ IsIso p) ∧
    ¬ IsCardinalPresentable (zReg ⊗ zReg) Cardinal.aleph0.{0} ∧
    ¬ (ihom zReg).IsCardinalAccessible Cardinal.aleph0.{0} ∧
    ¬ (ihom zReg ⋙ MonoidalCategory.tensorLeft zReg).IsCardinalAccessible Cardinal.aleph0.{0} ∧
    IsEnrichedFunctorialFactorization ZSet
      (weakSaturation.{0} zSetGenerators) zSetGenerators.rlp zSetTrivialEnrichedFactorization ∧
    (underlyingOrdinaryFunctor (V := ZSet) zSetTrivialEnrichedFactorization).IsCardinalAccessible
      Cardinal.aleph0.{0} :=
  ⟨isCardinalPresentable_zEmpty_aleph0,
   isCardinalPresentable_zRegPair_aleph0,
   isCardinalPresentable_zReg_aleph0,
   weakSaturation_zSetGenerators_eq_top,
   fun _ _ p ↦ zSetGenerators_rlp_iff_isIso p,
   zReg_tensor_zReg_not_aleph0_presentable,
   zReg_ihom_not_finitelyAccessible,
   zReg_weightedAttachment_not_finitelyAccessible,
   zSetTrivialEnrichedFactorization_spec.1,
   zSetTrivialEnrichedFactorization_spec.2⟩

end
