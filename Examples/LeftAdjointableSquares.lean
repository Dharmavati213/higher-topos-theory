module

import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import all LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Examples and Negative Controls for Left Adjointable Squares (HTT 7.3.1.1–7.3.1.3)

1. **Ordinary left adjointable squares (HTT Definition `7.3.1.1`)**:
   - Positive witness: horizontal identity square for `constFalse ⊣ constTrue` on `Bool`.
   - Negative control: on the preorder category `Bool`, the strictly commuting square
     `q'_* = 𝟭 Bool`, `q_* = constTrue`, `p'_* = p_* = constTrue` has left adjoints on both
     `q_*` (`constFalse ⊣ constTrue`) and `q'_*` (`𝟭 ⊣ 𝟭`), yet is **not** left adjointable
     because the push-pull component at `true` is `false ⟶ true`, which is not an isomorphism.
2. **Cartesian / coCartesian correspondence criterion (HTT Definition `7.3.1.2` & Remark `7.3.1.3`)**:
   - Let `F : Fin 4 ⥤ ULift (Fin 2)` send `0, 1 ↦ ⟨0⟩` and `2, 3 ↦ ⟨1⟩` (the Grothendieck
     correspondence for `(const 2 : {0 ≤ 1} ⥤ {2 ≤ 3}) ⊣ (const 1 : {2 ≤ 3} ⥤ {0 ≤ 1})`), and let
     `fProj : nerve (Fin 4) ⟶ Δ[1]` be the corresponding Cartesian and coCartesian fibration.
   - We test three sections `P_good`, `P_badCart`, `P_badCo : Δ[1] ⟶ nerve (Fin 4)` over `𝟙 Δ[1]`:
     - **`P_good` (`0 ↦ 1, 1 ↦ 2`)**: preserves both Cartesian and coCartesian edges →
       `IsIso (correspondenceMate ...)` AND `IsLeftAdjointableSquare (correspondenceMateIso ...)`.
     - **`P_badCart` (`0 ↦ 0, 1 ↦ 2`)**: fails to preserve Cartesian edges →
       `¬ IsIso (correspondenceMate ...)`.
     - **`P_badCo` (`0 ↦ 1, 1 ↦ 3`)**: preserves all Cartesian edges (`IsIso (correspondenceMate ...)`)
       yet fails to preserve coCartesian edges →
       `¬ IsLeftAdjointableSquare (correspondenceMateIso ...)`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace LeftAdjointableSquaresExamples

noncomputable section

/-! ### Part 1: Ordinary categories (HTT Definition 7.3.1.1) — Positive & Negative Controls -/

private def constTrue : Bool ⥤ Bool := (Functor.const Bool).obj true
private def constFalse : Bool ⥤ Bool := (Functor.const Bool).obj false

private def adjFalseTrue : constFalse ⊣ constTrue :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun _ ↦ homOfLE (Bool.le_true _)
          invFun := fun _ ↦ homOfLE (Bool.false_le _)
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Positive witness for HTT Definition `7.3.1.1`: the horizontal identity square for
`constFalse ⊣ constTrue` is left adjointable. -/
example : IsLeftAdjointable (constTrue.rightUnitor ≪≫ constTrue.leftUnitor.symm) :=
  isLeftAdjointable_id_horizontal adjFalseTrue

/-- Negative control for HTT Definition `7.3.1.1`: even when both horizontal functors
`q'_* = 𝟭 Bool` and `q_* = constTrue` admit left adjoints and the square commutes strictly
(`η : 𝟭 Bool ⋙ constTrue ≅ constTrue ⋙ constTrue`), the square need not be left adjointable. -/
example :
    let η : (𝟭 Bool) ⋙ constTrue ≅ constTrue ⋙ constTrue :=
      NatIso.ofComponents (fun _ ↦ Iso.refl true) (fun _ ↦ Subsingleton.elim _ _)
    ¬ IsLeftAdjointable η := by
  intro η
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adjFalseTrue Adjunction.id η]
  intro hIso
  have hApp : IsIso ((pushPullTransform adjFalseTrue Adjunction.id η.hom).app true) :=
    NatIso.isIso_app_of_isIso _ true
  have hInv : (true : Bool) ⟶ (false : Bool) :=
    @inv _ _ _ _ _ hApp
  exact absurd (leOfHom hInv) (by decide)

/-! ### Part 2: Correspondence criterion (HTT Definition 7.3.1.2 & Remark 7.3.1.3) -/

private abbrev Two := ULift.{0} (Fin 2)

private theorem two_cases (x : Two) : x = ⟨0⟩ ∨ x = ⟨1⟩ := by
  rcases x with ⟨k⟩
  fin_cases k
  · left; rfl
  · right; rfl

/-- The monotone map `F : Fin 4 ⥤ ULift (Fin 2)` sending `0, 1 ↦ ⟨0⟩` and `2, 3 ↦ ⟨1⟩`,
realizing the correspondence for `(const 2 : {0 ≤ 1} ⥤ {2 ≤ 3}) ⊣ (const 1 : {2 ≤ 3} ⥤ {0 ≤ 1})`. -/
private def F : Fin 4 ⥤ Two :=
  Monotone.functor (f := fun i : Fin 4 ↦ if i.val ≤ 1 then (⟨0⟩ : Two) else ⟨1⟩) (by
    intro a b hab
    by_cases ha : a.val ≤ 1 <;> by_cases hb : b.val ≤ 1 <;> simp [ha, hb]
    omega)

/-- The correspondence projection `fProj : nerve (Fin 4) ⟶ Δ[1]`. -/
private def fProj : nerve (Fin 4) ⟶ (Δ[1] : SSet.{0}) :=
  nerveMap F ≫ (stdSimplex.isoNerve.{0} 1).inv

private theorem F_obj_eq (i : Fin 4) :
    F.obj i = if i.val ≤ 1 then (⟨0⟩ : Two) else ⟨1⟩ :=
  rfl

private theorem isStronglyCartesian_F_iff {a b : Fin 4} (φ : a ⟶ b) :
    F.IsStronglyCartesian (F.map φ) φ ↔
      (F.obj a = F.obj b → a = b) ∧ (F.obj a ≠ F.obj b → a = 1) := by
  have hab : a.val ≤ b.val := leOfHom φ
  constructor
  · intro hCart
    constructor
    · intro hEq
      have : F.IsHomLift (eqToHom hEq.symm ≫ F.map φ) (𝟙 b) :=
        IsHomLift.of_fac F (eqToHom hEq.symm ≫ F.map φ) (𝟙 b) rfl rfl (Subsingleton.elim _ _)
      obtain ⟨χ, _, _⟩ :=
        Functor.IsStronglyCartesian.universal_property (p := F) (f := F.map φ) (φ := φ)
          (g := eqToHom hEq.symm) (φ' := 𝟙 b) (eqToHom hEq.symm ≫ F.map φ) rfl
      exact Fin.ext (Nat.le_antisymm hab (leOfHom χ))
    · intro hNe
      have ha0 : F.obj a = ⟨0⟩ := by
        rcases two_cases (F.obj a) with h | h
        · exact h
        · rcases two_cases (F.obj b) with hb | hb
          · have : (1 : Fin 2) ≤ 0 := by
              have hm := leOfHom (F.map φ)
              rw [h, hb] at hm; exact hm
            exact absurd this (by decide)
          · exact (hNe (h.trans hb.symm)).elim
      have haLe1 : a.val ≤ 1 := by
        by_contra h
        have : F.obj a = ⟨1⟩ := by simp [F_obj_eq, h]
        rw [ha0] at this; exact Fin.zero_ne_one (congrArg ULift.down this)
      have h1LeB : (1 : Fin 4) ≤ b := by
        have hbGt1 : ¬ b.val ≤ 1 := by
          intro h
          have : F.obj b = ⟨0⟩ := by simp [F_obj_eq, h]
          exact hNe (ha0.trans this.symm)
        change 1 ≤ b.val; omega
      have hF1 : F.obj 1 = F.obj a := by rw [ha0]; rfl
      have : F.IsHomLift (eqToHom hF1 ≫ F.map φ) (homOfLE h1LeB) :=
        IsHomLift.of_fac F (eqToHom hF1 ≫ F.map φ) (homOfLE h1LeB) rfl rfl
          (Subsingleton.elim _ _)
      obtain ⟨χ, _, _⟩ :=
        Functor.IsStronglyCartesian.universal_property (p := F) (f := F.map φ) (φ := φ)
          (g := eqToHom hF1) (φ' := homOfLE h1LeB) (eqToHom hF1 ≫ F.map φ) rfl
      exact Fin.ext (Nat.le_antisymm haLe1 (leOfHom χ))
  · rintro ⟨hEq, hNe⟩
    refine ⟨fun {a'} g φ' _ ↦ ?_⟩
    have ha'Le : a' ≤ a := by
      by_cases h : F.obj a = F.obj b
      · rw [hEq h]; exact leOfHom φ'
      · rw [hNe h]
        have ha0 : F.obj a = ⟨0⟩ := by
          rcases two_cases (F.obj a) with ha | ha
          · exact ha
          · rcases two_cases (F.obj b) with hb | hb
            · have : (1 : Fin 2) ≤ 0 := by
                have hm := leOfHom (F.map φ)
                rw [ha, hb] at hm; exact hm
              exact absurd this (by decide)
            · exact (h (ha.trans hb.symm)).elim
        have ha'0 : F.obj a' = ⟨0⟩ := by
          rcases two_cases (F.obj a') with h' | h'
          · exact h'
          · have : (1 : Fin 2) ≤ 0 := by
              have hm := leOfHom g
              rw [h', ha0] at hm; exact hm
            exact absurd this (by decide)
        have : a'.val ≤ 1 := by
          by_contra hc
          have : F.obj a' = ⟨1⟩ := by simp [F_obj_eq, hc]
          rw [ha'0] at this; exact Fin.zero_ne_one (congrArg ULift.down this)
        exact this
    refine ⟨homOfLE ha'Le, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
    exact IsHomLift.of_fac F g (homOfLE ha'Le) rfl rfl (Subsingleton.elim _ _)

private theorem F_isFibered : F.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  by_cases h : R = F.obj a
  · subst h
    refine ⟨a, 𝟙 a, (isStronglyCartesian_F_iff (𝟙 a)).2 ⟨fun _ ↦ rfl, fun hne ↦ (hne rfl).elim⟩⟩
  · have hR0 : R = ⟨0⟩ := by
      rcases two_cases R with hR | hR
      · exact hR
      · rcases two_cases (F.obj a) with ha | ha
        · have : (1 : Fin 2) ≤ 0 := by
            have hm := leOfHom g
            rw [hR, ha] at hm; exact hm
          exact absurd this (by decide)
        · exact (h (hR.trans ha.symm)).elim
    have ha1 : F.obj a = ⟨1⟩ := by
      rcases two_cases (F.obj a) with ha | ha
      · exact (h (hR0.trans ha.symm)).elim
      · exact ha
    have h1a : (1 : Fin 4) ≤ a := by
      have : ¬ a.val ≤ 1 := by
        intro hc
        have : F.obj a = ⟨0⟩ := by simp [F_obj_eq, hc]
        rw [ha1] at this; exact Fin.zero_ne_one (congrArg ULift.down this.symm)
      change 1 ≤ a.val; omega
    refine ⟨1, homOfLE h1a, ?_⟩
    subst hR0
    have hCart := (isStronglyCartesian_F_iff (homOfLE h1a)).2
      ⟨fun heq ↦ (h heq).elim, fun _ ↦ rfl⟩
    rwa [Subsingleton.elim (F.map (homOfLE h1a)) g] at hCart

private theorem F_op_isStronglyCartesian_iff {a b : (Fin 4)ᵒᵖ} (φ : a ⟶ b) :
    F.op.IsStronglyCartesian (F.op.map φ) φ ↔
      (F.obj b.unop = F.obj a.unop → b.unop = a.unop) ∧
        (F.obj b.unop ≠ F.obj a.unop → a.unop = 2) := by
  have hba : b.unop.val ≤ a.unop.val := leOfHom φ.unop
  constructor
  · intro hCart
    constructor
    · intro hEq
      have : F.op.IsHomLift (eqToHom (congrArg op hEq) ≫ F.op.map φ) (𝟙 b) :=
        IsHomLift.of_fac F.op (eqToHom (congrArg op hEq) ≫ F.op.map φ) (𝟙 b)
          rfl rfl (Subsingleton.elim _ _)
      obtain ⟨χ, _, _⟩ :=
        Functor.IsStronglyCartesian.universal_property (p := F.op) (f := F.op.map φ) (φ := φ)
          (g := eqToHom (congrArg op hEq)) (φ' := 𝟙 b) (eqToHom (congrArg op hEq) ≫ F.op.map φ) rfl
      exact Fin.ext (Nat.le_antisymm hba (leOfHom χ.unop))
    · intro hNe
      have ha1 : F.obj a.unop = ⟨1⟩ := by
        rcases two_cases (F.obj a.unop) with ha | ha
        · rcases two_cases (F.obj b.unop) with hb | hb
          · exact (hNe (hb.trans ha.symm)).elim
          · have : (1 : Fin 2) ≤ 0 := by
              have hm := leOfHom (F.map φ.unop)
              rw [hb, ha] at hm; exact hm
            exact absurd this (by decide)
        · exact ha
      have haGe2 : 2 ≤ a.unop.val := by
        by_contra h
        have : F.obj a.unop = ⟨0⟩ := by simp [F_obj_eq]; omega
        rw [ha1] at this; exact Fin.zero_ne_one (congrArg ULift.down this.symm)
      have hbLe2 : b.unop ≤ (2 : Fin 4) := by
        have hbLe1 : b.unop.val ≤ 1 := by
          by_contra h
          have : F.obj b.unop = ⟨1⟩ := by simp [F_obj_eq, h]
          exact hNe (this.trans ha1.symm)
        change b.unop.val ≤ 2; omega
      have hF2 : F.op.obj (op 2) = F.op.obj a := congrArg op (by rw [ha1]; rfl)
      have : F.op.IsHomLift (eqToHom hF2 ≫ F.op.map φ) (homOfLE hbLe2).op :=
        IsHomLift.of_fac F.op (eqToHom hF2 ≫ F.op.map φ) (homOfLE hbLe2).op
          rfl rfl (Subsingleton.elim _ _)
      obtain ⟨χ, _, _⟩ :=
        Functor.IsStronglyCartesian.universal_property (p := F.op) (f := F.op.map φ) (φ := φ)
          (g := eqToHom hF2) (φ' := (homOfLE hbLe2).op) (eqToHom hF2 ≫ F.op.map φ) rfl
      exact Fin.ext (Nat.le_antisymm (leOfHom χ.unop) haGe2)
  · rintro ⟨hEq, hNe⟩
    refine ⟨fun {a'} g φ' _ ↦ ?_⟩
    have haLe : a.unop ≤ a'.unop := by
      by_cases h : F.obj b.unop = F.obj a.unop
      · rw [← hEq h]; exact leOfHom φ'.unop
      · rw [hNe h]
        have ha1 : F.obj a.unop = ⟨1⟩ := by
          rcases two_cases (F.obj a.unop) with ha | ha
          · rcases two_cases (F.obj b.unop) with hb | hb
            · exact (h (hb.trans ha.symm)).elim
            · have : (1 : Fin 2) ≤ 0 := by
                have hm := leOfHom (F.map φ.unop)
                rw [hb, ha] at hm; exact hm
              exact absurd this (by decide)
          · exact ha
        have ha'1 : F.obj a'.unop = ⟨1⟩ := by
          rcases two_cases (F.obj a'.unop) with h' | h'
          · have : (1 : Fin 2) ≤ 0 := by
              have hm : F.obj a.unop ≤ F.obj a'.unop := leOfHom g.unop
              rw [ha1, h'] at hm; exact hm
            exact absurd this (by decide)
          · exact h'
        have : ¬ a'.unop.val ≤ 1 := by
          intro hc
          have : F.obj a'.unop = ⟨0⟩ := by simp [F_obj_eq, hc]
          rw [ha'1] at this; exact Fin.zero_ne_one (congrArg ULift.down this.symm)
        change 2 ≤ a'.unop.val; omega
    refine ⟨(homOfLE haLe).op, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
    exact IsHomLift.of_fac F.op g (homOfLE haLe).op rfl rfl (Subsingleton.elim _ _)

private theorem F_op_isFibered : F.op.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  by_cases h : R.unop = F.obj a.unop
  · have hEq : R = F.op.obj a := congrArg op h
    subst hEq
    refine ⟨a, 𝟙 a, (F_op_isStronglyCartesian_iff (𝟙 a)).2 ⟨fun _ ↦ rfl, fun hne ↦ (hne rfl).elim⟩⟩
  · have hR1 : R.unop = ⟨1⟩ := by
      rcases two_cases R.unop with hR | hR
      · rcases two_cases (F.obj a.unop) with ha | ha
        · exact (h (hR.trans ha.symm)).elim
        · have : (1 : Fin 2) ≤ 0 := by
            have hm : F.obj a.unop ≤ R.unop := leOfHom g.unop
            rw [ha, hR] at hm; exact hm
          exact absurd this (by decide)
      · exact hR
    have ha0 : F.obj a.unop = ⟨0⟩ := by
      rcases two_cases (F.obj a.unop) with ha | ha
      · exact ha
      · exact (h (hR1.trans ha.symm)).elim
    have ha2 : a.unop ≤ (2 : Fin 4) := by
      have : a.unop.val ≤ 1 := by
        by_contra hc
        have : F.obj a.unop = ⟨1⟩ := by simp [F_obj_eq, hc]
        rw [ha0] at this; exact Fin.zero_ne_one (congrArg ULift.down this)
      change a.unop.val ≤ 2; omega
    refine ⟨op 2, (homOfLE ha2).op, ?_⟩
    have hR1' : R = op ⟨1⟩ := (op_unop R).symm.trans (congrArg op hR1)
    subst hR1'
    have hCart := (F_op_isStronglyCartesian_iff (homOfLE ha2).op).2
      ⟨fun heq ↦ (h (hR1.trans heq.symm)).elim, fun _ ↦ rfl⟩
    rwa [Subsingleton.elim (F.op.map (homOfLE ha2).op) g] at hCart

private theorem fProj_isCartesianFibration : IsCartesianFibration fProj := by
  have : F.IsFibered := F_isFibered
  exact isCartesianFibration_comp
    (isCartesianFibration_nerveMap F)
    (isCartesianFibration_of_isIso _)

private theorem fProj_isCocartesianFibration : IsCocartesianFibration fProj := by
  have : F.op.IsFibered := F_op_isFibered
  have hOp : IsCartesianFibration (SSet.opFunctor.map (nerveMap F)) := by
    have hEq : SSet.opFunctor.map (nerveMap F) =
        (nerveOpIso (Fin 4)).inv ≫ nerveMap F.op ≫ (nerveOpIso Two).hom := by
      rw [Iso.eq_inv_comp, nerveMap_op_comp_nerveOpIso_hom]
    rw [hEq]
    exact isCartesianFibration_comp
      (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp
        (isCartesianFibration_nerveMap F.op)
        (isCartesianFibration_of_isIso _))
  change IsCartesianFibration (SSet.opFunctor.map fProj)
  rw [fProj, Functor.map_comp]
  exact isCartesianFibration_comp hOp (isCartesianFibration_of_isIso _)

/-- Postcomposing a map `p : X ⟶ Y` by an isomorphism `e : Y ≅ S` preserves Cartesian edges. -/
private theorem isCartesianEdge_comp_iso_iff {X Y S : SSet.{0}} (p : X ⟶ Y) (e : Y ≅ S)
    (u : (Δ[1] : SSet.{0}) ⟶ X) :
    IsCartesianEdge (p ≫ e.hom) u ↔ IsCartesianEdge p u := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn, isCartesianEdge_iff_hasLift_lastOuterHorn]
  constructor
  · intro h n d c sq hLast
    have sq' : CommSq d _ (p ≫ e.hom) (c ≫ e.hom) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨L⟩ := (h n sq' hLast).exists_lift
    exact ⟨⟨{ l := L.l
              fac_left := L.fac_left
              fac_right := (cancel_mono e.hom).1 (by rw [Category.assoc, L.fac_right]) }⟩⟩
  · intro h n d c sq hLast
    have sq' : CommSq d _ p (c ≫ e.inv) :=
      ⟨by rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, sq.w]⟩
    obtain ⟨L⟩ := (h n sq' hLast).exists_lift
    exact ⟨⟨{ l := L.l
              fac_left := L.fac_left
              fac_right := by rw [← Category.assoc, L.fac_right, Category.assoc, Iso.inv_hom_id, Category.comp_id] }⟩⟩

/-- Precomposing a map `p : Y ⟶ S` by an isomorphism `e : X ≅ Y` preserves Cartesian edges. -/
private theorem isCartesianEdge_iso_comp_iff {X Y S : SSet.{0}} (e : X ≅ Y) (p : Y ⟶ S)
    (u : (Δ[1] : SSet.{0}) ⟶ X) :
    IsCartesianEdge (e.hom ≫ p) u ↔ IsCartesianEdge p (u ≫ e.hom) := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn, isCartesianEdge_iff_hasLift_lastOuterHorn]
  constructor
  · intro h n d c sq hLast
    have sq' : CommSq (d ≫ e.inv) _ (e.hom ≫ p) c :=
      ⟨by rw [Category.assoc, Iso.inv_hom_id_assoc, sq.w]⟩
    have hLast' : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d ≫ e.inv = u := by
      rw [← Category.assoc, hLast, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨L⟩ := (h n sq' hLast').exists_lift
    exact ⟨⟨{ l := L.l ≫ e.hom
              fac_left := by rw [← Category.assoc, L.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
              fac_right := by rw [Category.assoc, L.fac_right] }⟩⟩
  · intro h n d c sq hLast
    have sq' : CommSq (d ≫ e.hom) _ p c :=
      ⟨by rw [Category.assoc, sq.w]⟩
    have hLast' : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d ≫ e.hom = u ≫ e.hom := by
      rw [← Category.assoc, hLast]
    obtain ⟨L⟩ := (h n sq' hLast').exists_lift
    exact ⟨⟨{ l := L.l ≫ e.inv
              fac_left := by rw [← Category.assoc, L.fac_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
              fac_right := by rw [Category.assoc, Iso.inv_hom_id_assoc, L.fac_right] }⟩⟩

/-- Helper: map `Δ[1] ⟶ nerve (Fin 4)` classifying an arrow `a ≤ b` in `Fin 4`. -/
private def sectionOfLe {a b : Fin 4} (h : a ≤ b) : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 4) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h))

private theorem sectionOfLe_comp_fProj {a b : Fin 4} (h : a ≤ b)
    (ha : F.obj a = ⟨0⟩) (hb : F.obj b = ⟨1⟩) :
    sectionOfLe h ≫ fProj = 𝟙 (Δ[1] : SSet.{0}) := by
  rw [fProj, ← Category.assoc, Iso.comp_inv_eq, Category.id_comp]
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext₁ (left := ha) (right := hb) (Subsingleton.elim _ _)

private theorem isCartesianEdge_fProj_iff {a b : Fin 4} (h : a ≤ b) :
    IsCartesianEdge fProj (sectionOfLe h) ↔
      (F.obj a = F.obj b → a = b) ∧ (F.obj a ≠ F.obj b → a = 1) := by
  exact (isCartesianEdge_comp_iso_iff (nerveMap F) (stdSimplex.isoNerve.{0} 1).symm _).trans <|
    (isCartesianEdge_nerveMap_iff_isStronglyCartesian F (homOfLE h)).trans
      (isStronglyCartesian_F_iff (homOfLE h))

private theorem isCocartesianEdge_fProj_iff {a b : Fin 4} (h : a ≤ b) :
    IsCocartesianEdge fProj (sectionOfLe h) ↔
      (F.obj a = F.obj b → a = b) ∧ (F.obj a ≠ F.obj b → b = 2) := by
  have hOp : IsCocartesianEdge fProj (sectionOfLe h) ↔
      IsCartesianEdge (nerveMap F.op)
        ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (sectionOfLe h) ≫ (nerveOpIso (Fin 4)).inv) := by
    rw [isCocartesianEdge_iff_shared,
      LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
      ← isCartesianEdge_iff_shared]
    let eR : (nerve Two).op ≅ (Δ[1] : SSet.{0}).op :=
      SSet.opFunctor.mapIso (stdSimplex.isoNerve.{0} 1).symm
    let eCod : nerve Twoᵒᵖ ≅ (Δ[1] : SSet.{0}).op := nerveOpIso Two ≪≫ eR
    have hComp : SSet.opFunctor.map fProj =
        ((nerveOpIso (Fin 4)).inv ≫ nerveMap F.op) ≫ eCod.hom := by
      dsimp only [eCod, eR, Iso.trans_hom, Functor.mapIso_hom]
      rw [fProj, Functor.map_comp, Category.assoc, ← Category.assoc (nerveMap F.op),
        nerveMap_op_comp_nerveOpIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    rw [hComp, isCartesianEdge_comp_iso_iff _ eCod]
    have hL := isCartesianEdge_iso_comp_iff (nerveOpIso (Fin 4)).symm (nerveMap F.op)
      (LeanFormalizations.Quasicategories.opEdgeMap (sectionOfLe h))
    exact hL.trans (by
      dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
      rw [Category.assoc]; rfl)
  rw [hOp, isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom F.op, F_op_isStronglyCartesian_iff]
  have hRev : SSet.yonedaEquiv
      ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (sectionOfLe h) ≫ (nerveOpIso (Fin 4)).inv) =
      reverseNerveChain (Fin 4) (ComposableArrows.mk₁ (homOfLE h)) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp,
      LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap]
    change (nerveOpIso (Fin 4)).inv.app (op ⦋1⦌)
      (opObjEquiv.symm (SSet.yonedaEquiv (sectionOfLe h))) = _
    have hs : SSet.yonedaEquiv (sectionOfLe h) = ComposableArrows.mk₁ (homOfLE h) :=
      Equiv.apply_symm_apply SSet.yonedaEquiv _
    rw [hs, nerveOpIso_inv_app]
  rw [hRev]
  rfl

/-- Every edge `Δ[1] ⟶ Δ[1]` is either constant (`0 → 0` or `1 → 1`) or `𝟙 Δ[1]`. -/
private theorem edge_stdSimplex_one_cases (e : (Δ[1] : SSet.{0}) ⟶ Δ[1]) :
    e = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
      e = SSet.const (stdSimplex.obj₀Equiv.symm 1) ∨
      e = 𝟙 (Δ[1] : SSet.{0}) := by
  have hMono : SSet.yonedaEquiv e 0 ≤ SSet.yonedaEquiv e 1 :=
    (SSet.yonedaEquiv e).down.toOrderHom.monotone (Fin.zero_le 1)
  have h01 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases h01 (SSet.yonedaEquiv e 0) with h0 | h0 <;>
    rcases h01 (SSet.yonedaEquiv e 1) with h1 | h1
  · left
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> [exact h0; exact h1]
  · right; right
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> [exact h0; exact h1]
  · rw [h0, h1] at hMono; exact absurd hMono (by decide)
  · right; left
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> [exact h0; exact h1]

private theorem const_comp_sectionOfLe {a b : Fin 4} (h : a ≤ b) :
    SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ sectionOfLe h = sectionOfLe (le_refl a) ∧
    SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ sectionOfLe h = sectionOfLe (le_refl b) := by
  constructor
  · apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext₁ (left := rfl) (right := rfl) (Subsingleton.elim _ _)
  · apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext₁ (left := rfl) (right := rfl) (Subsingleton.elim _ _)

/-- **Positive witness for HTT Definition `7.3.1.2` and Remark `7.3.1.3`**:
The section `P_good : Δ[1] ⟶ nerve (Fin 4)` sending `0 ↦ 1` and `1 ↦ 2` preserves BOTH
Cartesian edges and coCartesian edges over `Δ[1]`. Consequently, `correspondenceMate` is an
isomorphism AND the induced square `correspondenceMateIso` is left adjointable. -/
example :
    let P_good : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 4) := sectionOfLe (show (1 : Fin 4) ≤ 2 by decide)
    have hPf : P_good ≫ fProj = 𝟙 (Δ[1] : SSet.{0}) := sectionOfLe_comp_fProj _ rfl rfl
    have hfC : IsCartesianFibration fProj := fProj_isCartesianFibration
    have hf'C : IsCartesianFibration (P_good ≫ fProj) := by
      rw [hPf]; exact isCartesianFibration_of_isIso _
    ∀ {q : correspondenceFiber fProj 1 ⟶ correspondenceFiber fProj 0}
      {q' : correspondenceFiber (P_good ≫ fProj) 1 ⟶ correspondenceFiber (P_good ≫ fProj) 0}
      (hqR : (strictIntervalCorrespondence fProj).IsAssociatedRight q)
      (hq'R : (strictIntervalCorrespondence (P_good ≫ fProj)).IsAssociatedRight q'),
      ∃ hPres : (∀ e : (Δ[1] : SSet.{0}) ⟶ Δ[1],
          IsCartesianEdge (P_good ≫ fProj) e → IsCartesianEdge fProj (e ≫ P_good)),
        IsIso (correspondenceMate P_good fProj hfC hf'C hqR hq'R) ∧
          IsLeftAdjointableSquare (correspondenceMateIso P_good fProj hfC hf'C hqR hq'R hPres) := by
  intro P_good hPf hfC hf'C q q' hqR hq'R
  have hfCo : IsCocartesianFibration fProj := fProj_isCocartesianFibration
  have hf'Co : IsCocartesianFibration (P_good ≫ fProj) := by
    rw [hPf]; change IsCartesianFibration (SSet.opFunctor.map (𝟙 _))
    exact isCartesianFibration_of_isIso _
  have hPresCart : ∀ e : (Δ[1] : SSet.{0}) ⟶ Δ[1],
      IsCartesianEdge (P_good ≫ fProj) e → IsCartesianEdge fProj (e ≫ P_good) := by
    intro e _
    rcases edge_stdSimplex_one_cases e with rfl | rfl | rfl
    · rw [(const_comp_sectionOfLe _).1, isCartesianEdge_fProj_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · rw [(const_comp_sectionOfLe _).2, isCartesianEdge_fProj_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · rw [Category.id_comp, isCartesianEdge_fProj_iff]
      exact ⟨fun h ↦ absurd (congrArg ULift.down h) (by decide), fun _ ↦ rfl⟩
  have hPresCo : ∀ e : (Δ[1] : SSet.{0}) ⟶ Δ[1],
      IsCocartesianEdge (P_good ≫ fProj) e → IsCocartesianEdge fProj (e ≫ P_good) := by
    intro e _
    rcases edge_stdSimplex_one_cases e with rfl | rfl | rfl
    · rw [(const_comp_sectionOfLe _).1, isCocartesianEdge_fProj_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · rw [(const_comp_sectionOfLe _).2, isCocartesianEdge_fProj_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · rw [Category.id_comp, isCocartesianEdge_fProj_iff]
      exact ⟨fun h ↦ absurd (congrArg ULift.down h) (by decide), fun _ ↦ rfl⟩
  exact ⟨hPresCart,
    (isIso_correspondenceMate_iff_preservesCartesian P_good fProj hfC hf'C hqR hq'R).2 hPresCart,
    (isLeftAdjointable_correspondence_iff_preservesCocartesian
      P_good fProj hfC hfCo hf'C hf'Co hqR hq'R hPresCart).2 hPresCo⟩

/-- **Negative control 1 for HTT Remark `7.3.1.3` (Cartesian preservation fails)**:
The section `P_badCart : Δ[1] ⟶ nerve (Fin 4)` sending `0 ↦ 0` and `1 ↦ 2` does NOT preserve
Cartesian edges (the image edge `0 → 2` is not `fProj`-Cartesian), so `correspondenceMate` is
NOT an isomorphism. -/
example :
    let P_badCart : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 4) := sectionOfLe (show (0 : Fin 4) ≤ 2 by decide)
    have hPf : P_badCart ≫ fProj = 𝟙 (Δ[1] : SSet.{0}) := sectionOfLe_comp_fProj _ rfl rfl
    have hfC : IsCartesianFibration fProj := fProj_isCartesianFibration
    have hf'C : IsCartesianFibration (P_badCart ≫ fProj) := by
      rw [hPf]; exact isCartesianFibration_of_isIso _
    ∀ {q : correspondenceFiber fProj 1 ⟶ correspondenceFiber fProj 0}
      {q' : correspondenceFiber (P_badCart ≫ fProj) 1 ⟶ correspondenceFiber (P_badCart ≫ fProj) 0}
      (hqR : (strictIntervalCorrespondence fProj).IsAssociatedRight q)
      (hq'R : (strictIntervalCorrespondence (P_badCart ≫ fProj)).IsAssociatedRight q'),
      ¬ IsIso (correspondenceMate P_badCart fProj hfC hf'C hqR hq'R) := by
  intro P_badCart hPf hfC hf'C q q' hqR hq'R hIso
  have hPres := (isIso_correspondenceMate_iff_preservesCartesian
    P_badCart fProj hfC hf'C hqR hq'R).1 hIso
  have hIdCart : IsCartesianEdge (P_badCart ≫ fProj) (𝟙 (Δ[1] : SSet.{0})) := by
    rw [hPf, isCartesianEdge_iff_hasLift_lastOuterHorn]
    intro n d c sq _
    exact ⟨⟨{ l := c, fac_left := sq.w.symm.trans (Category.comp_id _), fac_right := Category.comp_id _ }⟩⟩
  have h02 := hPres (𝟙 _) hIdCart
  rw [Category.id_comp, isCartesianEdge_fProj_iff] at h02
  exact absurd (h02.2 (fun h ↦ absurd (congrArg ULift.down h) (by decide))) (by decide)

/-- **Negative control 2 for HTT Remark `7.3.1.3` (Cartesian holds, coCartesian fails)**:
The section `P_badCo : Δ[1] ⟶ nerve (Fin 4)` sending `0 ↦ 1` and `1 ↦ 3` preserves ALL
Cartesian edges (so `correspondenceMate` IS an isomorphism), YET fails to preserve coCartesian
edges (the image edge `1 → 3` is not `fProj`-coCartesian). Consequently, the induced square
`correspondenceMateIso` is NOT left adjointable! -/
example :
    let P_badCo : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 4) := sectionOfLe (show (1 : Fin 4) ≤ 3 by decide)
    have hPf : P_badCo ≫ fProj = 𝟙 (Δ[1] : SSet.{0}) := sectionOfLe_comp_fProj _ rfl rfl
    have hfC : IsCartesianFibration fProj := fProj_isCartesianFibration
    have hf'C : IsCartesianFibration (P_badCo ≫ fProj) := by
      rw [hPf]; exact isCartesianFibration_of_isIso _
    ∀ {q : correspondenceFiber fProj 1 ⟶ correspondenceFiber fProj 0}
      {q' : correspondenceFiber (P_badCo ≫ fProj) 1 ⟶ correspondenceFiber (P_badCo ≫ fProj) 0}
      (hqR : (strictIntervalCorrespondence fProj).IsAssociatedRight q)
      (hq'R : (strictIntervalCorrespondence (P_badCo ≫ fProj)).IsAssociatedRight q'),
      ∃ hPres : (∀ e : (Δ[1] : SSet.{0}) ⟶ Δ[1],
          IsCartesianEdge (P_badCo ≫ fProj) e → IsCartesianEdge fProj (e ≫ P_badCo)),
        IsIso (correspondenceMate P_badCo fProj hfC hf'C hqR hq'R) ∧
          ¬ IsLeftAdjointableSquare (correspondenceMateIso P_badCo fProj hfC hf'C hqR hq'R hPres) := by
  intro P_badCo hPf hfC hf'C q q' hqR hq'R
  have hfCo : IsCocartesianFibration fProj := fProj_isCocartesianFibration
  have hf'Co : IsCocartesianFibration (P_badCo ≫ fProj) := by
    rw [hPf]; change IsCartesianFibration (SSet.opFunctor.map (𝟙 _))
    exact isCartesianFibration_of_isIso _
  have hPresCart : ∀ e : (Δ[1] : SSet.{0}) ⟶ Δ[1],
      IsCartesianEdge (P_badCo ≫ fProj) e → IsCartesianEdge fProj (e ≫ P_badCo) := by
    intro e _
    rcases edge_stdSimplex_one_cases e with rfl | rfl | rfl
    · rw [(const_comp_sectionOfLe _).1, isCartesianEdge_fProj_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · rw [(const_comp_sectionOfLe _).2, isCartesianEdge_fProj_iff]
      exact ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
    · rw [Category.id_comp, isCartesianEdge_fProj_iff]
      exact ⟨fun h ↦ absurd (congrArg ULift.down h) (by decide), fun _ ↦ rfl⟩
  refine ⟨hPresCart,
    (isIso_correspondenceMate_iff_preservesCartesian P_badCo fProj hfC hf'C hqR hq'R).2 hPresCart,
    fun hLA ↦ ?_⟩
  have hPresCo := (isLeftAdjointable_correspondence_iff_preservesCocartesian
    P_badCo fProj hfC hfCo hf'C hf'Co hqR hq'R hPresCart).1 hLA
  have hIdCo : IsCocartesianEdge (P_badCo ≫ fProj) (𝟙 (Δ[1] : SSet.{0})) := by
    rw [hPf, isCocartesianEdge_iff_hasLift_firstOuterHorn]
    intro n d c sq _
    exact ⟨⟨{ l := c, fac_left := sq.w.symm.trans (Category.comp_id _), fac_right := Category.comp_id _ }⟩⟩
  have h13 := hPresCo (𝟙 _) hIdCo
  rw [Category.id_comp, isCocartesianEdge_fProj_iff] at h13
  exact absurd (h13.2 (fun h ↦ absurd (congrArg ULift.down h) (by decide))) (by decide)

/-- Explicit non-vacuity check: `strictIntervalCorrespondence fProj` admits an associated right
functor `q`, and the identity homotopy square on `Δ[1]` is left adjointable via
`IsLeftAdjointableHomotopySquare`. -/
example :
    (∃ q : correspondenceFiber fProj 1 ⟶ correspondenceFiber fProj 0,
      (strictIntervalCorrespondence fProj).IsAssociatedRight q) ∧
    IsLeftAdjointableHomotopySquare (p' := 𝟙 (Δ[1] : SSet.{0})) (q' := 𝟙 (Δ[1] : SSet.{0}))
      (p := 𝟙 (Δ[1] : SSet.{0})) (q := 𝟙 (Δ[1] : SSet.{0}))
      ({ h := CartesianMonoidalCategory.fst (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})
         h₀ := by rw [SSet.ι₀_fst]; exact (Category.id_comp _).symm
         h₁ := by rw [SSet.ι₁_fst]; exact (Category.id_comp _).symm
         rel := ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{0}))).isInitialObj
           (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ })
      (fun x ↦ by
        change IsIso (HomotopyCategory.homMk (Edge.id x))
        rw [HomotopyCategory.homMk_id]; infer_instance) := by
  let : InnerFibration fProj := fProj_isCartesianFibration.innerFibration
  let : (correspondenceFiber fProj 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd fProj _)
  refine ⟨(strictIntervalCorrespondence fProj).exists_isAssociatedRight fProj_isCartesianFibration, ?_⟩
  have hIdIso : 𝟭 (Δ[1] : SSet.{0}).HomotopyCategory ≅ mapHomotopyCategory (𝟙 (Δ[1] : SSet.{0})) :=
    eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id (Δ[1] : SSet.{0}))).symm
  have : (mapHomotopyCategory (𝟙 (Δ[1] : SSet.{0}))).IsEquivalence :=
    Functor.isEquivalence_of_iso hIdIso
  exact isLeftAdjointable_of_isEquivalence _

end

end LeftAdjointableSquaresExamples
