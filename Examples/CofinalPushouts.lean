import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.NerveOuterHorns
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Examples and Negative Controls for HTT Corollaries 4.1.2.7 and 4.1.2.3

Concrete witnesses and genuine negative controls for `HigherToposTheory.Chapter4.CofinalPushouts`:

1. **Positive witness 1 (HTT Corollary 4.1.2.7, `Mono f` case):**
   Pushing out the cofinal monomorphism `d⁰ : Δ[0] ↪ Δ[1]` along `d¹ : Δ[0] ⟶ Δ[1]` yields a
   cofinal map.
2. **Positive witness 2 (HTT Corollary 4.1.2.7, `Mono g` case, non-monic `f`):**
   Pushing out the non-monic cofinal collapse `Δ[1] ⟶ Δ[0]` along the monomorphism
   `d¹ : Δ[1] ↪ Δ[2]` yields a cofinal map.
3. **Positive witness 3 (dual left cofinal pushout):**
   Pushing out the left cofinal monomorphism `d¹ : Δ[0] ↪ Δ[1]` along `d⁰ : Δ[0] ⟶ Δ[1]` yields a
   left cofinal map.
4. **Genuine negative control for HTT Corollary 4.1.2.7 (the cofibration hypothesis
   `Mono f ∨ Mono g` is essential):**
   Let `S¹ := pushout (∂Δ[1].ι) (∂Δ[1] ⟶ Δ[0])` be the simplicial circle, `g : Δ[1] ⟶ S¹` the
   quotient map (epimorphic, not monic), and `f : Δ[1] ⟶ Δ[0]` the cofinal collapse (not monic).
   Then `IsPushout g f f' (𝟙 Δ[0])` holds, `f` is cofinal, neither `f` nor `g` is a monomorphism,
   and `f' : S¹ ⟶ Δ[0]` is **not cofinal** (`¬ IsCofinal f'`), proved by testing sections over
   the right fibration `q : nerve Z2Obj ⟶ Δ[0]` where `Z2Obj` is the two-element groupoid `ℤ/2`.
5. **Counterexample to printed HTT Corollary 4.1.2.3 (without `Mono φ`):**
   Exercises `HigherToposTheory.exists_isPushout_isRightAnodyne_not_isRightAnodyne`.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial MonoidalCategory

namespace CofinalPushoutsExamples

/-! ### Positive witnesses for HTT Corollary 4.1.2.7 -/

/-- Case `Mono f`: pushout of `d⁰ : Δ[0] ↪ Δ[1]` along `d¹ : Δ[0] ⟶ Δ[1]` is cofinal. -/
example :
    let f : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
    let g : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
    HigherToposTheory.IsCofinal (pushout.inl g f) := by
  let f : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let g : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
  exact HigherToposTheory.isCofinal_of_isPushout
    (IsPushout.of_hasPushout g f) HigherToposTheory.isCofinal_terminalEndpoint
    (Or.inl inferInstance)

/-- Case `Mono g` with non-monic `f`: pushout of the cofinal collapse `Δ[1] ⟶ Δ[0]` along the
monomorphism `d¹ : Δ[1] ↪ Δ[2]` is cofinal. -/
example :
    let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Δ[1]
    let g : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
    HigherToposTheory.IsCofinal (pushout.inl g f) := by
  let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Δ[1]
  let g : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
  exact HigherToposTheory.isCofinal_of_isPushout
    (IsPushout.of_hasPushout g f) (HigherToposTheory.isCofinal_stdSimplexOne_toPoint f)
    (Or.inr inferInstance)

/-- Dual positive witness: pushout of the left cofinal map `d¹ : Δ[0] ↪ Δ[1]` along
`d⁰ : Δ[0] ⟶ Δ[1]` is left cofinal. -/
example :
    let f : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
    let g : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
    LeanFormalizations.Quasicategories.IsLeftCofinal (pushout.inl g f) := by
  let f : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
  let g : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  exact HigherToposTheory.isLeftCofinal_of_isPushout
    (IsPushout.of_hasPushout g f)
    LeanFormalizations.Quasicategories.isLeftCofinal_initialEndpoint
    (Or.inl inferInstance)

/-! ### Genuine negative control for HTT Corollary 4.1.2.7: `S¹ ⟶ Δ[0]` -/

/-- One-object category with automorphism group `Bool` under `xor` (i.e., `ℤ/2`). -/
private inductive Z2Obj : Type where
  | pt

private instance : Category.{0} Z2Obj where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := Bool.false_xor a
  comp_id a := Bool.xor_false a
  assoc a b c := Bool.xor_assoc a b c

private def z2Pt : (nerve Z2Obj) _⦋0⦌ := ComposableArrows.mk₀ Z2Obj.pt

private def z2Hom (b : Bool) : Z2Obj.pt ⟶ Z2Obj.pt := b

private lemma nerve_Z2_zero_eq (v : (nerve Z2Obj) _⦋0⦌) : v = z2Pt := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
  cases x
  rfl

/-- Every edge of `nerve Z2Obj` is invertible in the homotopy category. -/
private lemma isIso_homMk_nerve_Z2 (e : (nerve Z2Obj) _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective e
  cases x; cases y
  let σ : (nerve Z2Obj) _⦋2⦌ := ComposableArrows.mk₂ f f
  have hσ_d2 : (nerve Z2Obj).δ 2 σ = e := by
    rw [hf]; exact nerve.δ₂_mk₂_eq f f
  have hσ_d0 : (nerve Z2Obj).δ 0 σ = e := by
    rw [hf]; exact nerve.δ₀_mk₂_eq f f
  have hσ_d1 : (nerve Z2Obj).δ 1 σ = (SSet.Edge.id z2Pt).edge := by
    refine (nerve.δ₁_mk₂_eq f f).trans ?_
    change ComposableArrows.mk₁ (z2Hom (xor f f)) = (SSet.Edge.id z2Pt).edge
    rw [Bool.xor_self]
    apply ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rfl
  have hsrc : (nerve Z2Obj).δ 1 e = z2Pt := nerve_Z2_zero_eq _
  have htgt : (nerve Z2Obj).δ 0 e = z2Pt := nerve_Z2_zero_eq _
  let e0 : SSet.Edge (X := nerve Z2Obj) z2Pt z2Pt := ⟨e, hsrc, htgt⟩
  have hcomp_e0 : SSet.HomotopyCategory.homMk e0 ≫ SSet.HomotopyCategory.homMk e0 =
      𝟙 (SSet.HomotopyCategory.mk z2Pt) := by
    have hcs : SSet.Edge.CompStruct e0 e0 (SSet.Edge.id z2Pt) :=
      SSet.Edge.CompStruct.ofTruncated ⟨σ, hσ_d2, hσ_d0, hσ_d1⟩
    rw [SSet.HomotopyCategory.homMk_comp_homMk hcs, SSet.HomotopyCategory.homMk_id]
  have he0_iso : IsIso (SSet.HomotopyCategory.homMk e0) :=
    ⟨⟨SSet.HomotopyCategory.homMk e0, hcomp_e0, hcomp_e0⟩⟩
  have he_eq : ∀ {a b : (nerve Z2Obj) _⦋0⦌} (ha : (nerve Z2Obj).δ 1 e = a)
      (hb : (nerve Z2Obj).δ 0 e = b) (ha' : a = z2Pt) (hb' : b = z2Pt),
      IsIso (SSet.HomotopyCategory.homMk (⟨e, ha, hb⟩ : SSet.Edge (X := nerve Z2Obj) a b)) := by
    intro a b ha hb ha' hb'
    subst ha'; subst hb'
    exact he0_iso
  exact he_eq rfl rfl hsrc htgt

private lemma kanComplex_nerve_Z2 : (nerve Z2Obj).KanComplex := by
  have htop : SSet.equivalenceCore (nerve Z2Obj) = ⊤ := by
    apply top_unique
    refine (HigherToposTheory.isGreatest_equivalences_equivalenceCore (nerve Z2Obj)).2 ?_
    rintro ⟨e, _⟩
    exact isIso_homMk_nerve_Z2 e
  have hkan : ((SSet.equivalenceCore (nerve Z2Obj)).toSSet).KanComplex :=
    HigherToposTheory.equivalenceCore_kanComplex (nerve Z2Obj)
  have hι_iso : IsIso (SSet.equivalenceCore (nerve Z2Obj)).ι := by
    have hsurj : ∀ d, Function.Surjective ((SSet.equivalenceCore (nerve Z2Obj)).ι.app d) := by
      intro d x
      have hx : x ∈ (SSet.equivalenceCore (nerve Z2Obj)).obj d := by rw [htop]; trivial
      exact ⟨⟨x, hx⟩, rfl⟩
    have hbij : ∀ d, Function.Bijective ((SSet.equivalenceCore (nerve Z2Obj)).ι.app d) :=
      fun d ↦ ⟨(CategoryTheory.mono_iff_injective _).1 inferInstance, hsurj d⟩
    have : ∀ d, IsIso ((SSet.equivalenceCore (nerve Z2Obj)).ι.app d) :=
      fun d ↦ (isIso_iff_bijective _).2 (hbij d)
    exact NatIso.isIso_of_isIso_app _
  let e : (SSet.equivalenceCore (nerve Z2Obj)).toSSet ≅ nerve Z2Obj :=
    asIso (SSet.equivalenceCore (nerve Z2Obj)).ι
  refine (HigherToposTheory.kanComplex_iff_hornFilling (nerve Z2Obj)).2 fun n i f ↦ ?_
  obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling (f ≫ e.inv)
  exact ⟨g ≫ e.hom, by rw [← Category.assoc, ← hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private lemma isRightFibration_terminal_of_kanComplex {Z : SSet.{0}} [Z.KanComplex] :
    HigherToposTheory.IsRightFibration (SSet.stdSimplex.isTerminalObj₀.from Z) := by
  intro n i _
  exact ⟨fun {t _} _ ↦ by
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling t
    exact ⟨⟨{
      l := l
      fac_left := hl.symm
      fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    }⟩⟩⟩

/-- Simplicial circle `S¹ = Δ[1] / ∂Δ[1]`. -/
private noncomputable abbrev S1 : SSet.{0} :=
  pushout (∂Δ[1].ι : (∂Δ[1] : SSet.{0}) ⟶ Δ[1])
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))

/-- **Genuine negative control for HTT Corollary 4.1.2.7:**
Pushing out the cofinal collapse `f : Δ[1] ⟶ Δ[0]` along the quotient map `g : Δ[1] ⟶ S¹`
gives the pushout square `IsPushout g f f' (𝟙 Δ[0])` where `f` is cofinal, neither `f` nor `g`
is a monomorphism, and `f' : S¹ ⟶ Δ[0]` is NOT cofinal. -/
example :
    ∃ (A B A' B' : SSet.{0}) (g : A ⟶ A') (f : A ⟶ B) (f' : A' ⟶ B') (g' : B ⟶ B'),
      IsPushout g f f' g' ∧ HigherToposTheory.IsCofinal f ∧
      ¬ Mono f ∧ ¬ Mono g ∧ ¬ HigherToposTheory.IsCofinal f' := by
  let bι : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] := ∂Δ[1].ι
  let bt : (∂Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let g : (Δ[1] : SSet.{0}) ⟶ S1 := pushout.inl bι bt
  let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Δ[1]
  let f' : S1 ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from S1
  have hbt_epi : Epi bt := by
    have hsec : (SSet.boundary.ι (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ ∂Δ[1]) ≫ bt =
        𝟙 (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    exact epi_of_epi_fac hsec
  have hg_epi : Epi g := ⟨fun {_} u v h ↦ by
    apply pushout.hom_ext h
    apply (cancel_epi bt).1
    rw [← pushout.condition_assoc, h, pushout.condition_assoc]⟩
  have hPO : IsPushout g f f' (𝟙 (Δ[0] : SSet.{0})) := by
    refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
      ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ s.inr) (fun s ↦ ?_) (fun _ ↦ by simp)
        (fun s m _ hm2 ↦ by simpa using hm2)⟩⟩
    apply (cancel_epi g).1
    calc g ≫ (f' ≫ s.inr) = (g ≫ f') ≫ s.inr := (Category.assoc _ _ _).symm
      _ = f ≫ s.inr := by rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ f') f]
      _ = g ≫ s.inl := s.condition.symm
  have h01_g : SSet.stdSimplex.δ (1 : Fin 2) ≫ g = SSet.stdSimplex.δ (0 : Fin 2) ≫ g := by
    have h0 : (SSet.boundary.ι (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ ∂Δ[1]) ≫ bι =
        SSet.stdSimplex.δ (1 : Fin 2) := SSet.boundary.ι_ι 1
    have h1 : (SSet.boundary.ι (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ ∂Δ[1]) ≫ bι =
        SSet.stdSimplex.δ (0 : Fin 2) := SSet.boundary.ι_ι 0
    calc SSet.stdSimplex.δ (1 : Fin 2) ≫ g
        = SSet.boundary.ι (1 : Fin 2) ≫ bι ≫ pushout.inl bι bt := by rw [← h0, Category.assoc]
      _ = SSet.boundary.ι (1 : Fin 2) ≫ bt ≫ pushout.inr bι bt := by rw [pushout.condition]
      _ = (SSet.boundary.ι (1 : Fin 2) ≫ bt) ≫ pushout.inr bι bt := (Category.assoc _ _ _).symm
      _ = (SSet.boundary.ι (0 : Fin 2) ≫ bt) ≫ pushout.inr bι bt := by
          rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.boundary.ι (1 : Fin 2) ≫ bt)
            (SSet.boundary.ι (0 : Fin 2) ≫ bt)]
      _ = SSet.boundary.ι (0 : Fin 2) ≫ bι ≫ pushout.inl bι bt := by
          rw [Category.assoc, ← pushout.condition]
      _ = SSet.stdSimplex.δ (0 : Fin 2) ≫ g := by rw [← Category.assoc, h1]
  have hNotMono_f : ¬ Mono f := by
    intro hMono
    have heq : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
        SSet.stdSimplex.δ (0 : Fin 2) :=
      (cancel_mono f).1 (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hval := congrArg (fun m : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
      (SSet.yonedaEquiv m).down.toOrderHom 0) heq
    change (0 : Fin 2) = (1 : Fin 2) at hval
    exact absurd hval (by decide)
  have hNotMono_g : ¬ Mono g := by
    intro hMono
    have heq : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
        SSet.stdSimplex.δ (0 : Fin 2) := (cancel_mono g).1 h01_g
    have hval := congrArg (fun m : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
      (SSet.yonedaEquiv m).down.toOrderHom 0) heq
    change (0 : Fin 2) = (1 : Fin 2) at hval
    exact absurd hval (by decide)
  have hNotCofinal_f' : ¬ HigherToposTheory.IsCofinal f' := by
    intro hCof
    have : (nerve Z2Obj).KanComplex := kanComplex_nerve_Z2
    let q : nerve Z2Obj ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from _
    have hq_rf : HigherToposTheory.IsRightFibration q := isRightFibration_terminal_of_kanComplex
    obtain ⟨r, _, hright⟩ := hCof q hq_rf
    let e0S : (nerve Z2Obj) _⦋1⦌ := ComposableArrows.mk₁ (z2Hom false)
    let e1S : (nerve Z2Obj) _⦋1⦌ := ComposableArrows.mk₁ (z2Hom true)
    let e0 : (Δ[1] : SSet.{0}) ⟶ nerve Z2Obj := SSet.yonedaEquiv.symm e0S
    let e1 : (Δ[1] : SSet.{0}) ⟶ nerve Z2Obj := SSet.yonedaEquiv.symm e1S
    let ptMap : (Δ[0] : SSet.{0}) ⟶ nerve Z2Obj :=
      SSet.yonedaEquiv.symm z2Pt
    have hbdry : ∀ (m : (Δ[1] : SSet.{0}) ⟶ nerve Z2Obj), bι ≫ m = bt ≫ ptMap := by
      intro m
      apply SSet.boundary.hom_ext
      intro i
      apply SSet.yonedaEquiv.injective
      exact (nerve_Z2_zero_eq _).trans (nerve_Z2_zero_eq _).symm
    let l0 : S1 ⟶ nerve Z2Obj := pushout.desc e0 ptMap (hbdry e0)
    let l1 : S1 ⟶ nerve Z2Obj := pushout.desc e1 ptMap (hbdry e1)
    let ρHom : S1 ⊗ (Δ[0] : SSet.{0}) ⟶ S1 := CartesianMonoidalCategory.fst S1 Δ[0]
    let ρInv : S1 ⟶ S1 ⊗ (Δ[0] : SSet.{0}) :=
      CartesianMonoidalCategory.lift (𝟙 S1) (SSet.stdSimplex.isTerminalObj₀.from S1)
    have hρ_inv_hom : ρInv ≫ ρHom = 𝟙 S1 := CartesianMonoidalCategory.lift_fst _ _
    let s0 : (Δ[0] : SSet.{0}) ⟶ LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0]) :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0]).symm
        ⟨ρHom ≫ l0, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    let s1 : (Δ[0] : SSet.{0}) ⟶ LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0]) :=
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0]).symm
        ⟨ρHom ≫ l1, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hpt_eq : s0 ≫ r = s1 ≫ r := by
      apply (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (𝟙 Δ[0]) Δ[0]).injective
      apply Subtype.ext
      let d0Iso : (Δ[0] : SSet.{0}) ≅ (Δ[0] : SSet.{0}) ⊗ Δ[0] :=
        { hom := CartesianMonoidalCategory.lift (𝟙 Δ[0]) (𝟙 Δ[0])
          inv := CartesianMonoidalCategory.fst Δ[0] Δ[0]
          hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
          inv_hom_id := by
            apply CartesianMonoidalCategory.hom_ext
            · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
      apply (d0Iso.cancel_iso_hom_left _ _).1
      apply SSet.yonedaEquiv.injective
      exact (nerve_Z2_zero_eq _).trans (nerve_Z2_zero_eq _).symm
    have hloop_inv : ∀ (a b : S1 ⟶ nerve Z2Obj)
        (H : S1 ⊗ (Δ[1] : SSet.{0}) ⟶ nerve Z2Obj),
        ρInv ≫ (S1 ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H = a →
        ρInv ≫ (S1 ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H = b →
        (SSet.yonedaEquiv (g ≫ a)).map' 0 1 (Nat.zero_le 1) =
          (SSet.yonedaEquiv (g ≫ b)).map' 0 1 (Nat.zero_le 1) := by
      intro a b H ha hb
      let sq : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve Z2Obj := (g ▷ Δ[1]) ≫ H
      let m011 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨fun i ↦ if i.val = 0 then 0 else 1, by decide⟩
      let m001 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨fun i ↦ if i.val = 2 then 1 else 0, by decide⟩
      let τ₁ : (Δ[2] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
        CartesianMonoidalCategory.lift (SSet.stdSimplex.map m011) (SSet.stdSimplex.map m001)
      let τ₂ : (Δ[2] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
        CartesianMonoidalCategory.lift (SSet.stdSimplex.map m001) (SSet.stdSimplex.map m011)
      let c₁ : (nerve Z2Obj) _⦋2⦌ := SSet.yonedaEquiv (τ₁ ≫ sq)
      let c₂ : (nerve Z2Obj) _⦋2⦌ := SSet.yonedaEquiv (τ₂ ≫ sq)
      have hdiag : (nerve Z2Obj).δ 1 c₁ = (nerve Z2Obj).δ 1 c₂ := by
        have hτ : SSet.stdSimplex.δ (1 : Fin 3) ≫ τ₁ = SSet.stdSimplex.δ (1 : Fin 3) ≫ τ₂ := by
          apply CartesianMonoidalCategory.hom_ext <;> dsimp only [τ₁, τ₂] <;>
            simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.lift_snd] <;>
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
              SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ <;>
            rw [← Functor.map_comp, ← Functor.map_comp] <;>
            congr 1 <;> ext i <;> fin_cases i <;> rfl
        dsimp only [c₁, c₂]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv (by
          rw [← Category.assoc (SSet.stdSimplex.δ (1 : Fin 3)) τ₁ sq, hτ, Category.assoc])
      have hvert : (nerve Z2Obj).δ 0 c₁ = (nerve Z2Obj).δ 2 c₂ := by
        dsimp only [c₁, c₂]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
        refine congrArg SSet.yonedaEquiv ?_
        rw [← Category.assoc, ← Category.assoc]
        have hcomp_eq : (SSet.stdSimplex.δ (0 : Fin 3) ≫ τ₁) ≫ (g ▷ Δ[1]) =
            (SSet.stdSimplex.δ (2 : Fin 3) ≫ τ₂) ≫ (g ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [τ₁, τ₂, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc]
            have hL : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.map m011 =
                SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
              apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
            have hR : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.map m001 =
                SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
              apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
            rw [← Category.assoc, ← Category.assoc, hL, hR, Category.assoc, Category.assoc, h01_g]
          · simp only [τ₁, τ₂, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.lift_snd]
            change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
              SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            congr 1; ext i; fin_cases i <;> rfl
        dsimp only [sq]
        rw [← Category.assoc, ← Category.assoc, hcomp_eq]
      have hbot : (nerve Z2Obj).δ 2 c₁ = SSet.yonedaEquiv (g ≫ a) := by
        dsimp only [c₁]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← ha]
        refine congrArg SSet.yonedaEquiv ?_
        dsimp only [sq]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp only [τ₁, ρInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.whiskerLeft_fst]
          have hL : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.map m011 = 𝟙 Δ[1] := by
            apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
          rw [← Category.assoc, hL, Category.id_comp, CartesianMonoidalCategory.lift_fst,
            Category.comp_id]
        · simp only [τ₁, ρInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc]
          have hL : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.map m001 =
              SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
          rw [hL, ← Category.assoc]
          exact congrArg (· ≫ SSet.stdSimplex.δ (1 : Fin 2))
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      have htop : (nerve Z2Obj).δ 0 c₂ = SSet.yonedaEquiv (g ≫ b) := by
        dsimp only [c₂]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hb]
        refine congrArg SSet.yonedaEquiv ?_
        dsimp only [sq]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp only [τ₂, ρInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.whiskerLeft_fst]
          have hL : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.map m001 = 𝟙 Δ[1] := by
            apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
          rw [← Category.assoc, hL, Category.id_comp, CartesianMonoidalCategory.lift_fst,
            Category.comp_id]
        · simp only [τ₂, ρInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc]
          have hL : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.map m011 =
              SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
          rw [hL, ← Category.assoc]
          exact congrArg (· ≫ SSet.stdSimplex.δ (0 : Fin 2))
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      have h1 : (c₁.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) : Bool) =
          (SSet.yonedaEquiv (g ≫ a)).map' 0 1 (Nat.zero_le 1) :=
        congrArg (fun x : ComposableArrows Z2Obj 1 ↦ (x.map' 0 1 (Nat.zero_le 1) : Bool)) hbot
      have h2 : (c₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) : Bool) =
          (SSet.yonedaEquiv (g ≫ b)).map' 0 1 (Nat.zero_le 1) :=
        congrArg (fun x : ComposableArrows Z2Obj 1 ↦ (x.map' 0 1 (Nat.zero_le 1) : Bool)) htop
      have hk : (c₁.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) : Bool) =
          (c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) : Bool) :=
        congrArg (fun x : ComposableArrows Z2Obj 1 ↦ (x.map' 0 1 (Nat.zero_le 1) : Bool)) hvert
      have hd : (c₁.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) : Bool) =
          (c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) : Bool) :=
        congrArg (fun x : ComposableArrows Z2Obj 1 ↦ (x.map' 0 1 (Nat.zero_le 1) : Bool)) hdiag
      have hc1 : (c₁.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) : Bool) =
          xor (c₁.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) : Bool)
            (c₁.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) : Bool) :=
        c₁.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
          (homOfLE (by decide : (1 : Fin 3) ≤ 2))
      have hc2 : (c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) : Bool) =
          xor (c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) : Bool)
            (c₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) : Bool) :=
        c₂.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
          (homOfLE (by decide : (1 : Fin 3) ≤ 2))
      rw [hc1, hc2, h1, h2, hk] at hd
      have hcancel : ∀ (x y z : Bool), xor x y = xor y z → x = z := by decide
      exact hcancel _ _ _ hd
    obtain ⟨hH⟩ := hright
    have heval : ∀ (s : (Δ[0] : SSet.{0}) ⟶
          LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0]))
        (l : S1 ⟶ nerve Z2Obj),
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0] s).val =
          ρHom ≫ l →
        (SSet.yonedaEquiv (g ≫ l)).map' 0 1 (Nat.zero_le 1) =
          (SSet.yonedaEquiv (g ≫
            ρInv ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0]
                (s ≫ r ≫ LeanFormalizations.Quasicategories.sectionSpaceRestriction f' q (𝟙 Δ[0]))).val)).map'
            0 1 (Nat.zero_le 1) := by
      intro s l hsl
      let lInv : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) ⊗ Δ[1] :=
        CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
      let hMap : LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0]) ⊗ Δ[1] ⟶
          LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0]) := hH.h
      let Hsec : (Δ[1] : SSet.{0}) ⟶
          LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0]) :=
        lInv ≫ (s ▷ Δ[1]) ≫ hMap
      let Hmap : S1 ⊗ (Δ[1] : SSet.{0}) ⟶ nerve Z2Obj :=
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[1] Hsec).val
      have hEnd : ∀ (i : Fin 2) (k : (Δ[0] : SSet.{0}) ⟶
            LeanFormalizations.Quasicategories.sectionSpace q (f' ≫ 𝟙 Δ[0])),
          SSet.stdSimplex.δ i ≫ Hsec = k →
          ρInv ≫ (S1 ◁ SSet.stdSimplex.δ i) ≫ Hmap =
            ρInv ≫
              (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0] k).val := by
        intro i k hk
        have hnat := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv_comp_parameter
          q (f' ≫ 𝟙 Δ[0]) Hsec (SSet.stdSimplex.δ i)
        rw [hk] at hnat
        exact congrArg (ρInv ≫ ·) hnat.symm
      have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hsec =
          s ≫ r ≫ LeanFormalizations.Quasicategories.sectionSpaceRestriction f' q (𝟙 Δ[0]) := by
        have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ lInv ≫ (s ▷ Δ[1]) = s ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc, SSet.ι₀_fst, Category.comp_id]
            rw [← Category.assoc,
              SSet.stdSimplex.isTerminalObj₀.hom_ext
                (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1])
                (𝟙 Δ[0]),
              Category.id_comp]
          · simp only [lInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.ι₀_snd]
            apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
        calc SSet.stdSimplex.δ (1 : Fin 2) ≫ Hsec
            = (SSet.stdSimplex.δ (1 : Fin 2) ≫ lInv ≫ (s ▷ Δ[1])) ≫ hMap := by
              simp only [Hsec, Category.assoc]
          _ = s ≫ SSet.ι₀ ≫ hMap := by rw [h1, Category.assoc]
          _ = s ≫ r ≫ LeanFormalizations.Quasicategories.sectionSpaceRestriction f' q (𝟙 Δ[0]) :=
              congrArg (s ≫ ·) hH.h₀
      have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hsec = s := by
        have h2 : SSet.stdSimplex.δ (0 : Fin 2) ≫ lInv ≫ (s ▷ Δ[1]) = s ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc, SSet.ι₁_fst, Category.comp_id]
            rw [← Category.assoc,
              SSet.stdSimplex.isTerminalObj₀.hom_ext
                (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1])
                (𝟙 Δ[0]),
              Category.id_comp]
          · simp only [lInv, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.ι₁_snd]
            apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
        calc SSet.stdSimplex.δ (0 : Fin 2) ≫ Hsec
            = (SSet.stdSimplex.δ (0 : Fin 2) ≫ lInv ≫ (s ▷ Δ[1])) ≫ hMap := by
              simp only [Hsec, Category.assoc]
          _ = s ≫ SSet.ι₁ ≫ hMap := by rw [h2, Category.assoc]
          _ = s ≫ 𝟙 _ := congrArg (s ≫ ·) hH.h₁
          _ = s := Category.comp_id _
      have ha_end := hEnd 1 _ h0
      have hb_end := hEnd 0 _ h1
      rw [hsl, ← Category.assoc ρInv ρHom l, hρ_inv_hom, Category.id_comp] at hb_end
      exact (hloop_inv _ l Hmap ha_end hb_end).symm
    have hs0_val :
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0] s0).val =
          ρHom ≫ l0 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hs1_val :
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (f' ≫ 𝟙 Δ[0]) Δ[0] s1).val =
          ρHom ≫ l1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have heq_bool :
        (SSet.yonedaEquiv (g ≫ l0)).map' 0 1 (Nat.zero_le 1) =
          (SSet.yonedaEquiv (g ≫ l1)).map' 0 1 (Nat.zero_le 1) := by
      rw [heval s0 l0 hs0_val, heval s1 l1 hs1_val]
      rw [← Category.assoc s0, ← Category.assoc s1, hpt_eq]
    have hl0_val : (SSet.yonedaEquiv (g ≫ l0)).map' 0 1 (Nat.zero_le 1) = false := by
      have hg0 : g ≫ l0 = e0 := pushout.inl_desc _ _ _
      rw [hg0]
      change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e0S)).map' 0 1 (Nat.zero_le 1) = false
      rw [Equiv.apply_symm_apply]
      rfl
    have hl1_val : (SSet.yonedaEquiv (g ≫ l1)).map' 0 1 (Nat.zero_le 1) = true := by
      have hg1 : g ≫ l1 = e1 := pushout.inl_desc _ _ _
      rw [hg1]
      change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e1S)).map' 0 1 (Nat.zero_le 1) = true
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hl0_val, hl1_val] at heq_bool
    exact Bool.noConfusion heq_bool
  exact ⟨Δ[1], Δ[0], S1, Δ[0], g, f, f', 𝟙 Δ[0],
    hPO, HigherToposTheory.isCofinal_stdSimplexOne_toPoint f,
    hNotMono_f, hNotMono_g, hNotCofinal_f'⟩

/-! ### Source erratum counterexample for printed HTT Corollary 4.1.2.3 -/

example :
    ∃ (A A' A'' PA B B' B'' PB : SSet.{0})
      (u : A ⟶ A') (a : A ⟶ A'') (lA : A' ⟶ PA) (rA : A'' ⟶ PA)
      (v : B ⟶ B') (b : B ⟶ B'') (lB : B' ⟶ PB) (rB : B'' ⟶ PB)
      (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'') (φ : PA ⟶ PB),
      IsPushout u a lA rA ∧ IsPushout v b lB rB ∧
      Mono u ∧ Mono v ∧
      u ≫ f' = f ≫ v ∧ a ≫ f'' = f ≫ b ∧
      lA ≫ φ = f' ≫ lB ∧ rA ≫ φ = f'' ≫ rB ∧
      HigherToposTheory.IsRightAnodyne f ∧ HigherToposTheory.IsRightAnodyne f' ∧
      HigherToposTheory.IsRightAnodyne f'' ∧
      HigherToposTheory.IsCofinal φ ∧ ¬ Mono φ ∧ ¬ HigherToposTheory.IsRightAnodyne φ := by
  obtain ⟨A, A', A'', PA, B, B', B'', PB, u, a, lA, rA, v, b, lB, rB, f, f', f'', φ,
    hA, hB, huM, hvM, hu, ha, hl, hr, hf, hf', hf'', hNotMono, hNotRA⟩ :=
    HigherToposTheory.exists_isPushout_isRightAnodyne_not_isRightAnodyne.{0}
  exact ⟨A, A', A'', PA, B, B', B'', PB, u, a, lA, rA, v, b, lB, rB, f, f', f'', φ,
    hA, hB, huM, hvM, hu, ha, hl, hr, hf, hf', hf'',
    HigherToposTheory.isCofinal_of_isPushout_of_isRightAnodyne hA hB φ hu ha hl hr hf hf' hf'',
    hNotMono, hNotRA⟩

end CofinalPushoutsExamples
