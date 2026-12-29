module

import HigherToposTheory.Chapter1.AccessibleSubcategories
import all HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open Cardinal.SharplyLT
open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT

universe w u v

namespace HigherToposTheory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {C : Type u} [Category.{v} C]

/- The bounded presentation, solution set and recognition argument adapt
`HigherToposTheory.Chapter1.PerfectModelRecognition` to a prescribed
accessibility cardinal. As there, the bounded presentation adapts
Mathlib's `Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.isColimit`
(copyright 2026 Joël Riou, Apache-2.0). -/

private theorem exists_cardinal_bounded_filtered_colimit [HasColimitsOfSize.{w, w} C]
    {κ ρ : Cardinal.{w}} [Fact κ.IsRegular] [Fact ρ.IsRegular]
    {J : Type w} [PartialOrder J] {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c) :
    ∃ (L : Subtype (IsCardinalFilteredAndHasCardinalLT ρ κ J) ⥤ C)
      (s : Cocone L) (_ : IsColimit s), s.pt = c.pt ∧
      ∀ A, L.obj A = colimit (A.val.mono_coe.functor ⋙ D) := by
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT ρ κ J)
  let E (A : K) := A.val.mono_coe.functor ⋙ D
  let ι (A : K) (j : A.val) := colimit.ι (E A) j
  have hι (A : K) {a b : A.val} (f : a ⟶ b) :
      D.map (homOfLE (leOfHom f) : a.val ⟶ b.val) ≫ ι A b = ι A a := colimit.w (E A) f
  let m {A B : K} (e : A ⟶ B) : colimit (E A) ⟶ colimit (E B) :=
    colimit.desc _ ⟨_, { app a := ι B ⟨a.val, (leOfHom e) a.prop⟩
                         naturality a b f := by
                           change D.map (homOfLE (leOfHom f) : a.val ⟶ b.val) ≫ _ = _ ≫ 𝟙 _
                           exact (hι B (homOfLE (leOfHom f) :
                             (⟨a.val, (leOfHom e) a.prop⟩ : B.val) ⟶ ⟨b.val, (leOfHom e) b.prop⟩)).trans
                               (Category.comp_id _).symm }⟩
  have hm {A B : K} (e : A ⟶ B) (a : A.val) :
      ι A a ≫ m e = ι B ⟨a.val, (leOfHom e) a.prop⟩ := colimit.ι_desc ..
  have hm_assoc {A B : K} {T : C} (e : A ⟶ B) (a : A.val) (f : colimit (E B) ⟶ T) :
      ι A a ≫ m e ≫ f = ι B ⟨a.val, (leOfHom e) a.prop⟩ ≫ f := by
    rw [← Category.assoc, hm e]
  let L : K ⥤ C :=
    { obj A := colimit (E A)
      map e := m e
      map_id A := colimit.hom_ext (fun a ↦ by simpa [ι] using hm (𝟙 A) a)
      map_comp f g := colimit.hom_ext (fun a ↦ by
        change ι _ a ≫ m (f ≫ g) = ι _ a ≫ m f ≫ m g
        rw [hm (f ≫ g), ← Category.assoc, hm f, hm g]) }
  let π (A : K) := colimit.desc (E A) (c.whisker A.val.mono_coe.functor)
  have hπ (A : K) (a : A.val) : ι A a ≫ π A = c.ι.app a.val := colimit.ι_desc ..
  let s : Cocone L :=
    ⟨c.pt, { app A := π A
             naturality A B e := colimit.hom_ext (fun a ↦ by
               change ι _ a ≫ m e ≫ π B = ι _ a ≫ π A ≫ 𝟙 _
               rw [Category.comp_id, ← Category.assoc, hm e, hπ, hπ]) }⟩
  let one (j : J) : K := ⟨{j}, by
    let : OrderTop ({j} : Set J) := { top := ⟨j, by simp⟩, le_top := by simp }
    exact ⟨isCardinalFiltered_of_hasTerminal _ _,
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩⟩
  let two {a b : J} (h : a ≤ b) : K := ⟨{a, b}, by
    let : OrderTop ({a, b} : Set J) := { top := ⟨b, by simp⟩, le_top := by aesop }
    exact ⟨isCardinalFiltered_of_hasTerminal _ _,
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)⟩⟩
  let c' (t : Cocone L) : Cocone D :=
    ⟨t.pt, { app j := ι (one j) ⟨j, by simp [one]⟩ ≫ t.ι.app (one j)
             naturality a b f := by
               let B : K := two (leOfHom f)
               let ea : one a ⟶ B := homOfLE (by
                 change ({a} : Set J) ⊆ {a, b}
                 simp)
               let eb : one b ⟶ B := homOfLE (by
                 change ({b} : Set J) ⊆ {a, b}
                 simp)
               have ht {j : J} (e : one j ⟶ B) : m e ≫ t.ι.app B = t.ι.app (one j) := t.w e
               change D.map f ≫ ι (one b) ⟨b, by simp [one]⟩ ≫ t.ι.app (one b) =
                 (ι (one a) ⟨a, by simp [one]⟩ ≫ t.ι.app (one a)) ≫ 𝟙 _
               rw [← ht ea, ← ht eb, hm_assoc ea, hm_assoc eb, ← Category.assoc]
               exact (congrArg (· ≫ t.ι.app B) (hι B (homOfLE (leOfHom f) :
                 (⟨a, (leOfHom ea) (by simp [one])⟩ : B.val) ⟶
                   ⟨b, (leOfHom eb) (by simp [one])⟩))).trans (Category.comp_id _).symm }⟩
  have fac (t : Cocone L) (A : K) : π A ≫ hc.desc (c' t) = t.ι.app A := by
    apply Limits.colimit.hom_ext
    intro a
    change ι A a ≫ _ = _
    rw [← Category.assoc, hπ, hc.fac]
    let e : one a.val ⟶ A := homOfLE (by
      change ({a.val} : Set J) ⊆ A.val
      simp)
    have ht : m e ≫ t.ι.app A = t.ι.app (one a.val) := t.w e
    change ι (one a.val) ⟨a.val, by simp [one]⟩ ≫ _ = _
    rw [← ht, ← Category.assoc, hm e]
  refine ⟨L, s, ⟨fun t ↦ hc.desc (c' t), fac, fun t g hg ↦ ?_⟩, rfl, fun _ ↦ rfl⟩
  apply hc.hom_ext
  intro j
  rw [hc.fac]
  have h := congrArg (ι (one j) ⟨j, by simp [one]⟩ ≫ ·) (hg (one j))
  change ι (one j) _ ≫ π (one j) ≫ g = _ at h
  rw [← Category.assoc, hπ] at h
  exact h

/-- For an accessible actual weak class, all squares from a small class
factor through weak equivalences in one small family. -/
theorem exists_arrow_solutionSet_of_accessible [IsLocallyPresentable.{w} C]
    {W : MorphismProperty C} (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    (I : MorphismProperty C) [IsSmall.{w} I] :
    ∃ (B : ObjectProperty (Arrow C)) (_ : ObjectProperty.Small.{w} B),
      (∀ b, B b → W b.hom) ∧
      ∀ (i : I.toSet) (A : Arrow C), W A.hom → ∀ f : i.val ⟶ A,
        ∃ (b : Subtype B) (l : i.val ⟶ b.val) (r : b.val ⟶ A), l ≫ r = f := by
  let : HasColimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  obtain ⟨ρ, _, hW⟩ := hW
  obtain ⟨Q, _, hQW, hQ⟩ :=
    ((isKappaAccessibleSubcategory_iff_posets (fun a : Arrow C ↦ W a.hom) ρ).1 hW).2
  let P : ObjectProperty (Arrow C) := fun a ↦ a ∈ I.toSet
  let : ObjectProperty.Small.{w} P := inferInstanceAs (Small.{w} I.toSet)
  obtain ⟨κ₀, _, hκ₀⟩ := ObjectProperty.le_isCardinalPresentable.{w} (P ⊔ Q)
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} (Arrow C)
  obtain ⟨κ, _, hκ, hκ₀κ, hκ₁κ⟩ := Cardinal.SharplyLT.exists_of_triple ρ κ₀ κ₁
  let : IsCardinalAccessibleCategory (Arrow C) κ := hκ₁κ.isCardinalAccessibleCategory _
  let S := isCardinalPresentable (Arrow C) κ ⊓ (fun a : Arrow C ↦ W a.hom)
  let : ObjectProperty.EssentiallySmall.{w} S := .of_le inf_le_left
  obtain ⟨B, hB, hBS, hSB⟩ := ObjectProperty.EssentiallySmall.exists_small_le S
  refine ⟨B, hB, fun b hb ↦ (hBS b hb).2, ?_⟩
  intro i A hA f
  obtain ⟨J, _, _, ⟨p⟩⟩ := hQ A hA
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT ρ κ J)
  let : IsCardinalFiltered K κ :=
    IsCardinalFilteredAndHasCardinalLT.isCardinalFiltered_subtype (fun _ ↦ hκ.exists_isCardinalFiltered_set _)
  obtain ⟨L, s, hs, hpt, hL⟩ := exists_cardinal_bounded_filtered_colimit (κ := κ) (ρ := ρ) p.isColimit
  let : IsCardinalPresentable i.val κ :=
    isCardinalPresentable_monotone _ hκ₀κ.le _ (hκ₀ i.val (Or.inl i.prop))
  obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hs (f ≫ eqToHom hpt.symm)
  have hk : S (L.obj k) := by
    rw [hL]
    let E := k.val.mono_coe.functor ⋙ p.diag
    let : IsCardinalFiltered k.val ρ := k.prop.1
    let : IsFiltered k.val := isFiltered_of_isCardinalFiltered _ ρ
    let A : ObjectProperty (Arrow C) := fun a ↦ W a.hom
    let : A.IsClosedUnderColimitsOfShape k.val := hW.closedUnderColimits k.val
    refine ⟨?_, ObjectProperty.prop_of_isColimit A (colimit.isColimit E)
      (fun j ↦ hQW _ (p.prop_diag_obj j.val))⟩
    let (j : k.val) : IsCardinalPresentable (E.obj j) κ :=
      isCardinalPresentable_monotone _ hκ₀κ.le _ (hκ₀ _ (Or.inr (p.prop_diag_obj j.val)))
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
      ((hasCardinalLT_arrow_iff_of_isThin _ _ (Fact.out : κ.IsRegular).aleph0_le).2 k.prop.2)
  obtain ⟨b, hb, ⟨e⟩⟩ := hSB _ hk
  exact ⟨⟨b, hb⟩, a ≫ e.hom, e.inv ≫ s.ι.app k ≫ eqToHom hpt, by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% ha, eqToHom_trans, eqToHom_refl,
      Category.comp_id]⟩


private theorem exists_small_trivialGenerators_of_accessible [IsLocallyPresentable.{w} C]
    {W I : MorphismProperty C} [W.HasTwoOutOfThreeProperty] [IsSmall.{w} I]
    (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    [HasFactorization (weakSaturation.{w} I) I.rlp] (hIR : I.rlp ≤ W)
    [IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W)] :
    ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
      weakSaturation.{w} J = weakSaturation.{w} I ⊓ W ∧ J.rlp ⊓ W ≤ I.rlp := by
  let cof := weakSaturation.{w} I
  obtain ⟨B, _, hBW, hB⟩ := exists_arrow_solutionSet_of_accessible hW I
  let K := Σ (i : I.toSet) (b : Subtype B), i.val ⟶ b.val
  let p (k : K) : pushout k.1.val.hom k.2.2.left ⟶ k.2.1.val.right :=
    pushout.desc k.2.2.right k.2.1.val.hom (Arrow.w k.2.2).symm
  let d (k : K) := factorizationData cof I.rlp (p k)
  let j (k : K) : k.2.1.val.left ⟶ (d k).Z :=
    pushout.inr k.1.val.hom k.2.2.left ≫ (d k).i
  let J := ofHoms j
  let : Small.{w} K := inferInstance
  let : IsSmall.{w} J := isSmall_ofHoms _
  have hj (k : K) : j k ≫ (d k).p = k.2.1.val.hom := by
    simp [j, (d k).fac, p]
  have hcof : I.rlp.llp = cof :=
    llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts (weakSaturation_le_llp_rlp I)
  let : cof.IsStableUnderComposition := by rw [← hcof]; infer_instance
  have hJ : J ≤ cof ⊓ W := (ofHoms_le_iff _ _).2 (fun k ↦ by
    refine ⟨?_, ?_⟩
    · have h := cof.of_isPushout (IsPushout.of_hasPushout k.1.val.hom k.2.2.left).flip
        (le_weakSaturation I _ k.1.prop)
      exact cof.comp_mem _ _ h (d k).hi
    · exact W.of_postcomp _ _ (hIR _ (d k).hp) (by rw [hj]; exact hBW _ k.2.1.prop))
  have hJr : J.rlp ⊓ W ≤ I.rlp := by
    intro X Y g hg A D i hi
    refine ⟨fun {x y} s ↦ ?_⟩
    let a : I.toSet := ⟨Arrow.mk i, hi⟩
    let m : a.val ⟶ Arrow.mk g := Arrow.homMk x y s.w
    obtain ⟨b, l, r, hlr⟩ := hB a (Arrow.mk g) hg.2 m
    let k : K := ⟨a, b, l⟩
    have h₁ : l.left ≫ r.left = x := congrArg (fun z ↦ z.left) hlr
    have h₂ : l.right ≫ r.right = y := congrArg (fun z ↦ z.right) hlr
    let t : CommSq r.left (j k) g ((d k).p ≫ r.right) := ⟨by
      rw [← Category.assoc, hj]
      exact Arrow.w r⟩
    let : HasLiftingProperty (j k) g := hg.1 _ (ofHoms.mk k)
    let ι := pushout.inl i l.left
    apply CommSq.HasLift.mk'
    exact
      { l := ι ≫ (d k).i ≫ t.lift
        fac_left := by
          calc
            i ≫ ι ≫ (d k).i ≫ t.lift = l.left ≫ j k ≫ t.lift := by
              change i ≫ ι ≫ (d k).i ≫ t.lift =
                l.left ≫ (pushout.inr i l.left ≫ (d k).i) ≫ t.lift
              rw [Category.assoc (pushout.inr i l.left)]
              exact (reassoc_of% (pushout.condition (f := i) (g := l.left))) ((d k).i ≫ t.lift)
            _ = x := by rw [t.fac_left, h₁]
        fac_right := by
          rw [Category.assoc, Category.assoc, t.fac_right, ← Category.assoc (d k).i, (d k).fac]
          have hp : ι ≫ p k = l.right := pushout.inl_desc ..
          rw [reassoc_of% hp, h₂] }
  refine ⟨J, inferInstance, le_antisymm (weakSaturation_le hJ) (fun X Y f hf ↦ ?_), hJr⟩
  let : HasFunctorialFactorization (weakSaturation.{w} J) J.rlp :=
    hasFunctorialFactorization_smallObject J
  let d := factorizationData (weakSaturation.{w} J) J.rlp f
  have hW₁ := (weakSaturation_le hJ _ d.hi).2
  have hW₂ : W d.p := W.of_precomp _ _ hW₁ (by rw [d.fac]; exact hf.2)
  let : HasLiftingProperty f d.p := weakSaturation_le_llp_rlp I f hf.1 _ (hJr _ ⟨d.hp, hW₂⟩)
  exact (weakSaturation.{w} J).of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

/-- Smith recognition using an accessible weak class, an actual left-proper
condition and a weakly saturated intersection of cofibrations and weak
equivalences. -/
theorem exists_leftProper_combinatorialModelCategory_of_accessible [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [IsSmall.{w} I] [W.HasTwoOutOfThreeProperty]
    [IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W)]
    (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    (hP : W.IsStableUnderCobaseChangeAgainst (weakSaturation.{w} I)) (hIR : I.rlp ≤ W) :
    ∃ M : ModelCategory C, letI := M
      IsLeftProper C ∧ cofibrations C = weakSaturation.{w} I ∧ weakEquivalences C = W ∧
        fibrations C = (weakSaturation.{w} I ⊓ W).rlp ∧
        ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
          trivialCofibrations C = weakSaturation.{w} J := by
  let cof := weakSaturation.{w} I
  let ac := cof ⊓ W
  let fib := ac.rlp
  let : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isLocallyPresentable
  let : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{w, w} C
  let : HasFunctorialFactorization cof I.rlp := hasFunctorialFactorization_smallObject I
  obtain ⟨J, _, hJ, hJR⟩ := exists_small_trivialGenerators_of_accessible hW hIR
  let : IsWeakFactorizationSystem cof I.rlp :=
    .mk' _ _ (fun i p hi hp ↦ weakSaturation_le_llp_rlp I i hi p hp)
  have hJ' : weakSaturation.{w} J = ac := hJ
  have hF : fib = J.rlp := by simp only [fib, ← hJ', rlp_weakSaturation]
  have hTF : fib ⊓ W = I.rlp := le_antisymm (by rw [hF]; exact hJR) (le_inf
    ((rlp_weakSaturation I).ge.trans (antitone_rlp inf_le_left)) hIR)
  let : HasFactorization ac fib := by
    rw [← hJ', hF]
    let : HasFunctorialFactorization (weakSaturation.{w} J) J.rlp :=
      hasFunctorialFactorization_smallObject J
    infer_instance
  let : IsWeakFactorizationSystem ac fib := .mk' _ _ (fun i p hi hp ↦ hp i hi)
  let : CategoryWithCofibrations C := ⟨cof⟩
  let : CategoryWithWeakEquivalences C := ⟨W⟩
  let : CategoryWithFibrations C := ⟨fib⟩
  let : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem cof (fib ⊓ W)
    rw [hTF]
    infer_instance
  let : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) :=
    inferInstanceAs (IsWeakFactorizationSystem ac fib)
  let : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs W.HasTwoOutOfThreeProperty
  let M := ModelCategory.mk' C
  refine ⟨M, ?_⟩
  change W.IsStableUnderCobaseChangeAgainst cof ∧ cof = cof ∧ W = W ∧ fib = fib ∧ _
  exact ⟨hP, rfl, rfl, rfl, J, inferInstance, hJ.symm⟩


end

end HigherToposTheory
