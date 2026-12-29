module

import HigherToposTheory.Chapter2.NerveInnerFibrations
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
Examples and negative controls for HTT Lemma 5.2.2.3 and Corollary 5.2.2.4.
Run with `lake env lean -DwarningAsError=true Examples/LocallyCocartesianCriterion.lean`
after building the Book.

- **Positive witnesses** (`Grid →o Fin 3`, the product poset `Fin 2 × Fin 3` over `Fin 3`):
  a Cartesian fibration where Corollary 5.2.2.4 identifies coCartesian edges with locally
  coCartesian edges (witnessing both a coCartesian edge and a non-coCartesian edge).
- **Negative control** (`FivePoset →o Fin 3`, a 5-element finite poset over `Fin 3`):
  a locally Cartesian fibration having a locally coCartesian edge `x₁ ≤ y₁` over `0 → 1`
  that is NOT coCartesian. This simultaneously witnesses the necessity of hypothesis `(*)`
  in Lemma 5.2.2.3 (with an explicit 2-simplex `σ = (x₀ ≤ y₀ ≤ z)` whose edges `d₂σ` and
  `d₀σ` are locally Cartesian while `d₁σ` is not) and the necessity of `IsCartesianFibration`
  in Corollary 5.2.2.4.
-/

namespace LocallyCocartesianCriterionExamples

/-! ### Finite posets used in the witnesses (computable definitions) -/

/-- A `2 × 3` grid poset projecting to `Fin 3` (avoiding the `Prod` category instance diamond). -/
@[ext]
structure Grid where
  row : Fin 2
  col : Fin 3
  deriving DecidableEq

namespace Grid

instance : PartialOrder Grid where
  le a b := a.row ≤ b.row ∧ a.col ≤ b.col
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := Grid.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

instance : DecidableRel (α := Grid) (· ≤ ·) := fun a b ↦
  inferInstanceAs (Decidable (a.row ≤ b.row ∧ a.col ≤ b.col))

/-- The column projection `Grid →o Fin 3`. -/
def proj : Grid →o Fin 3 where
  toFun g := g.col
  monotone' _ _ h := h.2

end Grid

/-- A 5-element finite poset over `Fin 3`:
- Fiber over `0`: `x₀ < x₁`
- Fiber over `1`: `y₀, y₁` (incomparable)
- Fiber over `2`: `z`
with `x₀ < y₀ < z`, `x₁ < y₁`, and `x₁ < z` (so `¬ (x₁ ≤ y₀)` and `¬ (y₁ ≤ z)`). -/
inductive FivePoset
  | x₀ | x₁ | y₀ | y₁ | z
  deriving DecidableEq

namespace FivePoset

def leb : FivePoset → FivePoset → Bool
  | x₀, _ => true
  | x₁, x₁ => true
  | x₁, y₁ => true
  | x₁, z => true
  | y₀, y₀ => true
  | y₀, z => true
  | y₁, y₁ => true
  | z, z => true
  | _, _ => false

instance : PartialOrder FivePoset where
  le a b := leb a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

instance : DecidableRel (α := FivePoset) (· ≤ ·) := fun a b ↦
  inferInstanceAs (Decidable (leb a b = true))

def rank : FivePoset → Fin 3
  | x₀ => 0
  | x₁ => 0
  | y₀ => 1
  | y₁ => 1
  | z => 2

def proj : FivePoset →o Fin 3 where
  toFun := rank
  monotone' a b := by cases a <;> cases b <;> decide

end FivePoset

open CategoryTheory CategoryTheory.Limits HigherToposTheory SSet
open scoped Simplicial

noncomputable section

/-! ### Poset nerve helpers -/

/-- Canonical isomorphism `Δ[1] ≅ nerve (Fin 2)`. -/
private def stdSimplexOneIsoNerveFin2 : (Δ[1] : SSet.{0}) ≅ nerve (Fin 2) :=
  let downF : ULift.{0, 0} (Fin 2) ⥤ Fin 2 :=
    (show Monotone (ULift.down : ULift.{0, 0} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor
  let upF : Fin 2 ⥤ ULift.{0, 0} (Fin 2) :=
    (show Monotone (ULift.up : Fin 2 → ULift.{0, 0} (Fin 2)) from fun _ _ h ↦ h).functor
  stdSimplex.isoNerve 1 ≪≫
    { hom := nerveMap downF
      inv := nerveMap upF
      hom_inv_id := by
        change nerveMap (downF ⋙ upF) = 𝟙 _
        have h : downF ⋙ upF = 𝟭 _ :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rw [h]
        exact nerveFunctor.map_id (Cat.of _)
      inv_hom_id := by
        change nerveMap (upF ⋙ downF) = 𝟙 _
        have h : upF ⋙ downF = 𝟭 _ :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rw [h]
        exact nerveFunctor.map_id (Cat.of _) }

private def mkNerveEdge {A : Type} [PartialOrder A] {a b : A} (hab : a ≤ b) : (nerve A) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE hab)

private def mkNerveTriangle {A : Type} [PartialOrder A] {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    (nerve A) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE hab) (homOfLE hbc)

/-- The edge `Δ[1] ⟶ nerve A` determined by `a ≤ b` in a partial order `A`. -/
def posetEdge {A : Type} [PartialOrder A] {a b : A} (hab : a ≤ b) :
    (Δ[1] : SSet.{0}) ⟶ nerve A :=
  SSet.yonedaEquiv.symm (mkNerveEdge hab)

/-- The 2-simplex `Δ[2] ⟶ nerve A` determined by `a ≤ b ≤ c` in a partial order `A`. -/
def posetTriangle {A : Type} [PartialOrder A] {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    (Δ[2] : SSet.{0}) ⟶ nerve A :=
  SSet.yonedaEquiv.symm (mkNerveTriangle hab hbc)

private theorem posetEdge_comp_nerveMap {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) {a b : A} (hab : a ≤ b) :
    posetEdge hab ≫ nerveMap f.monotone.functor = posetEdge (f.monotone hab) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, posetEdge, posetEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext
    (fun i ↦ by fin_cases i <;> rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

private theorem delta_two_comp_posetTriangle {A : Type} [PartialOrder A]
    {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    stdSimplex.δ (2 : Fin 3) ≫ posetTriangle hab hbc = posetEdge hab := by
  apply SSet.yonedaEquiv.injective
  rw [posetTriangle, posetEdge, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ComposableArrows.ext
    (fun i ↦ by fin_cases i <;> rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

private theorem delta_zero_comp_posetTriangle {A : Type} [PartialOrder A]
    {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    stdSimplex.δ (0 : Fin 3) ≫ posetTriangle hab hbc = posetEdge hbc := by
  apply SSet.yonedaEquiv.injective
  rw [posetTriangle, posetEdge, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ComposableArrows.ext
    (fun i ↦ by fin_cases i <;> rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

private theorem delta_one_comp_posetTriangle {A : Type} [PartialOrder A]
    {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    stdSimplex.δ (1 : Fin 3) ≫ posetTriangle hab hbc = posetEdge (hab.trans hbc) := by
  apply SSet.yonedaEquiv.injective
  rw [posetTriangle, posetEdge, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ComposableArrows.ext
    (fun i ↦ by fin_cases i <;> rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- Pullback of a monotone map `f : A →o B` along `g : Fin 2 →o B`. -/
abbrev PullbackPoset {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (g : Fin 2 →o B) :=
  { p : A × Fin 2 // f p.1 = g p.2 }

private def pullbackPosetFst {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (g : Fin 2 →o B) : PullbackPoset f g →o A :=
  ⟨fun p ↦ p.1.1, fun _ _ h ↦ h.1⟩

private def pullbackPosetSnd {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (g : Fin 2 →o B) : PullbackPoset f g →o Fin 2 :=
  ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩

private theorem pullbackPoset_isPullback {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) (g : Fin 2 →o B) :
    IsPullback
      (nerveMap (pullbackPosetFst f g).monotone.functor)
      (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv)
      (nerveMap f.monotone.functor)
      (stdSimplexOneIsoNerveFin2.hom ≫ nerveMap g.monotone.functor) := by
  have hnerve : IsPullback
      (nerveMap (pullbackPosetFst f g).monotone.functor)
      (nerveMap (pullbackPosetSnd f g).monotone.functor)
      (nerveMap f.monotone.functor)
      (nerveMap g.monotone.functor) := by
    apply IsPullback.of_forall_isPullback_app
    intro d
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro x
      exact ComposableArrows.ext (fun i ↦ (x.obj i).property) (fun _ _ ↦ Subsingleton.elim _ _)
    · intro x y h
      exact ComposableArrows.ext
        (fun i ↦ Subtype.ext (Prod.ext
          (congrArg (fun z : (nerve A).obj d ↦ z.obj i) h.1)
          (congrArg (fun z : (nerve (Fin 2)).obj d ↦ z.obj i) h.2)))
        (fun _ _ ↦ Subsingleton.elim _ _)
    · intro x t h
      let y : (nerve (PullbackPoset f g)).obj d :=
        (show Monotone (fun i ↦ (⟨(x.obj i, t.obj i),
            congrArg (fun z : (nerve B).obj d ↦ z.obj i) h⟩ : PullbackPoset f g)) from
          fun _ _ hij ↦ ⟨leOfHom (x.map (homOfLE hij)), leOfHom (t.map (homOfLE hij))⟩).functor
      refine ⟨y,
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _),
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  exact hnerve.of_iso (Iso.refl _) (Iso.refl _) stdSimplexOneIsoNerveFin2.symm (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

private def orderHomOfEdge {B : Type} [PartialOrder B] (e : (Δ[1] : SSet.{0}) ⟶ nerve B) :
    Fin 2 →o B where
  toFun i := (SSet.yonedaEquiv e).obj i
  monotone' _ _ h := leOfHom ((SSet.yonedaEquiv e).map (homOfLE h))

private theorem edge_eq_isoNerve_comp {B : Type} [PartialOrder B]
    (e : (Δ[1] : SSet.{0}) ⟶ nerve B) :
    stdSimplexOneIsoNerveFin2.hom ≫ nerveMap (orderHomOfEdge e).monotone.functor = e := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact ComposableArrows.ext
    (fun i ↦ by fin_cases i <;> rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

private theorem isCartesianFibration_of_iso_base {X S S' : SSet.{0}} (p : X ⟶ S) (e : S ≅ S')
    (hp : IsCartesianFibration p) : IsCartesianFibration (p ≫ e.hom) :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso (fst := 𝟙 X) (snd := p ≫ e.hom) (f := p) (g := e.inv)
      ⟨by simp⟩)
    hp

private theorem isLocallyCartesianFibration_nerveMap_of_exists_fiber_greatest
    {A B : Type} [PartialOrder A] [PartialOrder B] (f : A →o B)
    (h : ∀ (b : A) (k : B), k ≤ f b →
      ∃ a : A, a ≤ b ∧ f a = k ∧ ∀ x : A, x ≤ b → f x = k → x ≤ a) :
    IsLocallyCartesianFibration (nerveMap f.monotone.functor) := by
  refine ⟨innerFibration_nerveMap _, fun e ↦ ?_⟩
  let g := orderHomOfEdge e
  have hpb : IsPullback
      (nerveMap (pullbackPosetFst f g).monotone.functor)
      (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv)
      (nerveMap f.monotone.functor) e := by
    rw [← edge_eq_isoNerve_comp e]
    exact pullbackPoset_isPullback f g
  have hfib : (pullbackPosetSnd f g).monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    intro ⟨⟨b, j⟩, hbj⟩ k hkj
    by_cases hkeq : k = j
    · subst hkeq
      exact ⟨⟨(b, k), hbj⟩, le_rfl, rfl, fun ⟨⟨x, i⟩, _⟩ hxb _ ↦ hxb⟩
    · have hk0 : k = 0 ∧ j = 1 := by
        fin_cases k <;> fin_cases j <;> simp_all
        exact absurd (show (1 : Fin 2) ≤ 0 from hkj) (by decide)
      rcases hk0 with ⟨rfl, rfl⟩
      have hle : g 0 ≤ f b := hbj ▸ g.monotone (Fin.zero_le 1)
      obtain ⟨a, hab, hfa, hmax⟩ := h b (g 0) hle
      refine ⟨⟨(a, 0), hfa⟩, ⟨hab, Fin.zero_le 1⟩, rfl, ?_⟩
      rintro ⟨⟨x, i⟩, hxi⟩ ⟨hxb, _⟩ hi0
      have hi : i = 0 := le_antisymm hi0 (Fin.zero_le i)
      subst hi
      exact ⟨hmax x hxb hxi, le_rfl⟩
  have hcart : IsCartesianFibration
      (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv) :=
    isCartesianFibration_of_iso_base _ stdSimplexOneIsoNerveFin2.symm
      ((isCartesianFibration_nerveMap_iff_isFibered _).2 hfib)
  exact isCartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso (fst := hpb.isoPullback.inv) (snd := pullback.snd _ e)
      (f := nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv)
      (g := 𝟙 _) ⟨by rw [IsPullback.isoPullback_inv_snd, Category.comp_id]⟩)
    hcart

private theorem isCartesianEdge_iff_of_iso {X X' S S' : SSet.{0}} (eX : X ≅ X') (eS : S ≅ S')
    {p : X ⟶ S} {p' : X' ⟶ S'} (hp : p ≫ eS.hom = eX.hom ≫ p')
    {f : (Δ[1] : SSet.{0}) ⟶ X} {f' : (Δ[1] : SSet.{0}) ⟶ X'} (hf : f ≫ eX.hom = f') :
    IsCartesianEdge p f ↔ IsCartesianEdge p' f' := by
  have pb₁ : IsPullback eX.hom p p' eS.hom := IsPullback.of_horiz_isIso ⟨hp.symm⟩
  have pb₂ : IsPullback eX.inv p' p eS.inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]⟩
  refine ⟨fun h ↦ isCartesianEdge_of_isPullback pb₂ f' ?_,
    fun h ↦ isCartesianEdge_of_isPullback pb₁ f ?_⟩
  · rw [← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]; exact h
  · rw [hf]; exact h

private theorem isCocartesianEdge_nerveMap_orderHom_iff {A B : Type} [PartialOrder A] [PartialOrder B]
    (f : A →o B) {a b : A} (hab : a ≤ b) :
    IsCocartesianEdge (nerveMap f.monotone.functor) (posetEdge hab) ↔
      ∀ c : A, a ≤ c → f b ≤ f c → b ≤ c := by
  change IsCartesianEdge (SSet.opFunctor.map (nerveMap f.monotone.functor))
    (LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hab)) ↔ _
  let φop : Opposite.op b ⟶ Opposite.op a := (homOfLE hab).op
  let sOp : (nerve Aᵒᵖ) _⦋1⦌ := ComposableArrows.mk₁ φop
  have hf : SSet.yonedaEquiv.symm sOp ≫ (nerveOpIso A).hom =
      LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hab) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply SSet.opObjEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [nerveOpIso_hom_app_obj]
    fin_cases i <;> rfl
  rw [← isCartesianEdge_iff_of_iso (nerveOpIso A) (nerveOpIso B)
      (nerveMap_op_comp_nerveOpIso_hom f.monotone.functor) hf,
    isCartesianEdge_nerveMap_iff_isStronglyCartesian f.monotone.functor.op φop]
  constructor
  · intro h c hac hbc
    let g : Opposite.op (f c) ⟶ Opposite.op (f b) := (homOfLE hbc).op
    let ψ : Opposite.op c ⟶ Opposite.op a := (homOfLE hac).op
    have hl : f.monotone.functor.op.IsHomLift (g ≫ f.monotone.functor.op.map φop) ψ := by
      have e : g ≫ f.monotone.functor.op.map φop = f.monotone.functor.op.map ψ :=
        Subsingleton.elim _ _
      rw [e]
      exact Functor.IsHomLift.map ψ
    obtain ⟨χ, _, _⟩ := h.universal_property' g ψ
    exact leOfHom χ.unop
  · intro h
    refine { toIsHomLift := Functor.IsHomLift.map φop, universal_property' := ?_ }
    intro c g ψ _
    let χ : c ⟶ Opposite.op b := (homOfLE (h c.unop (leOfHom ψ.unop) (leOfHom g.unop))).op
    refine ⟨χ, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
    have e : g = f.monotone.functor.op.map χ := Subsingleton.elim _ _
    rw [e]
    exact Functor.IsHomLift.map χ

private theorem isLocallyCartesianEdge_nerveMap_orderHom_iff {A B : Type}
    [PartialOrder A] [PartialOrder B] (f : A →o B) {a b : A} (hab : a ≤ b) :
    IsLocallyCartesianEdge (nerveMap f.monotone.functor) (posetEdge hab) ↔
      ∀ c : A, c ≤ b → f c = f a → c ≤ a := by
  let g : Fin 2 →o B := ⟨fun i ↦ if i = 0 then f a else f b, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f.monotone hab]⟩
  let a' : PullbackPoset f g := ⟨(a, 0), rfl⟩
  let b' : PullbackPoset f g := ⟨(b, 1), rfl⟩
  have hab' : a' ≤ b' := ⟨hab, Fin.zero_le 1⟩
  have hcomp : posetEdge hab' ≫ nerveMap (pullbackPosetFst f g).monotone.functor = posetEdge hab :=
    posetEdge_comp_nerveMap (pullbackPosetFst f g) hab'
  have hpb := pullbackPoset_isPullback f g
  rw [← hcomp, ← isLocallyCartesianEdge_iff_of_isPullback hpb (posetEdge hab')]
  have hbot : posetEdge hab' ≫ nerveMap (pullbackPosetSnd f g).monotone.functor ≫
      stdSimplexOneIsoNerveFin2.inv = 𝟙 Δ[1] := by
    rw [← Category.assoc, posetEdge_comp_nerveMap]
    apply (cancel_mono stdSimplexOneIsoNerveFin2.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [posetEdge, Equiv.apply_symm_apply]
    exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hiff : IsLocallyCartesianEdge
        (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv)
        (posetEdge hab') ↔
      IsCartesianEdge (nerveMap (pullbackPosetSnd f g).monotone.functor) (posetEdge hab') := by
    constructor
    · intro hloc
      have hc := isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ _ hbot hloc
      exact (isCartesianEdge_iff_of_iso (Iso.refl _) stdSimplexOneIsoNerveFin2.symm
        (by simp) (by simp)).2 hc
    · intro hc
      exact ((isCartesianEdge_iff_of_iso (Iso.refl _) stdSimplexOneIsoNerveFin2.symm
        (by simp) (by simp)).1 hc).isLocallyCartesianEdge
  rw [hiff, posetEdge, mkNerveEdge, isCartesianEdge_nerveMap_iff_isStronglyCartesian,
    isStronglyCartesian_orderHom_iff]
  constructor
  · intro h c hcb hfc
    exact (h ⟨(c, 0), hfc⟩ ⟨hcb, Fin.zero_le 1⟩ le_rfl).1
  · rintro h ⟨⟨c, i⟩, hci⟩ ⟨hcb, _⟩ hi0
    have hi : i = 0 := le_antisymm hi0 (Fin.zero_le i)
    subst hi
    exact ⟨h c hcb hci, le_rfl⟩

private theorem isLocallyCocartesianEdge_nerveMap_orderHom_iff {A B : Type}
    [PartialOrder A] [PartialOrder B] (f : A →o B) {a b : A} (hab : a ≤ b) :
    IsLocallyCocartesianEdge (nerveMap f.monotone.functor) (posetEdge hab) ↔
      ∀ c : A, a ≤ c → f c = f b → b ≤ c := by
  let g : Fin 2 →o B := ⟨fun i ↦ if i = 0 then f a else f b, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f.monotone hab]⟩
  let a' : PullbackPoset f g := ⟨(a, 0), rfl⟩
  let b' : PullbackPoset f g := ⟨(b, 1), rfl⟩
  have hab' : a' ≤ b' := ⟨hab, Fin.zero_le 1⟩
  have hcomp : posetEdge hab' ≫ nerveMap (pullbackPosetFst f g).monotone.functor = posetEdge hab :=
    posetEdge_comp_nerveMap (pullbackPosetFst f g) hab'
  have hpb := pullbackPoset_isPullback f g
  rw [← hcomp, ← isLocallyCocartesianEdge_iff_of_isPullback hpb (posetEdge hab')]
  have hbot : posetEdge hab' ≫ nerveMap (pullbackPosetSnd f g).monotone.functor ≫
      stdSimplexOneIsoNerveFin2.inv = 𝟙 Δ[1] := by
    rw [← Category.assoc, posetEdge_comp_nerveMap]
    apply (cancel_mono stdSimplexOneIsoNerveFin2.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [posetEdge, Equiv.apply_symm_apply]
    exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hiff : IsLocallyCocartesianEdge
        (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv)
        (posetEdge hab') ↔
      IsCocartesianEdge (nerveMap (pullbackPosetSnd f g).monotone.functor) (posetEdge hab') := by
    constructor
    · intro hloc
      rw [isLocallyCocartesianEdge_iff_op] at hloc
      have hbotOp : LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hab') ≫
          SSet.opFunctor.map
            (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv) ≫
          (stdSimplex.opIso ⦋1⦌).hom = 𝟙 Δ[1] := by
        rw [LeanFormalizations.Quasicategories.opEdgeMap, Category.assoc, ← Functor.map_comp_assoc,
          hbot, SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]
      have hloc' : IsLocallyCartesianEdge
          (SSet.opFunctor.map
            (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv) ≫
            (stdSimplex.opIso ⦋1⦌).hom)
          (LeanFormalizations.Quasicategories.opEdgeMap (posetEdge hab')) := by
        have pbIso : IsPullback (𝟙 _)
            (SSet.opFunctor.map
              (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv))
            (SSet.opFunctor.map
              (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv) ≫
              (stdSimplex.opIso ⦋1⦌).hom)
            (stdSimplex.opIso ⦋1⦌).hom :=
          IsPullback.of_horiz_isIso ⟨by simp⟩
        rw [isLocallyCartesianEdge_iff_of_isPullback pbIso, Category.comp_id] at hloc
        exact hloc
      have hc' := isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ _ hbotOp hloc'
      let eS : (nerve (Fin 2)).op ≅ (Δ[1] : SSet.{0}) :=
        SSet.opFunctor.mapIso stdSimplexOneIsoNerveFin2.symm ≪≫ stdSimplex.opIso ⦋1⦌
      exact (isCartesianEdge_iff_of_iso (Iso.refl _) eS
        (by simp [eS, Functor.map_comp]) (by simp)).2 hc'
    · intro hc
      let eS : (nerve (Fin 2)).op ≅ (Δ[1] : SSet.{0}).op :=
        SSet.opFunctor.mapIso stdSimplexOneIsoNerveFin2.symm
      have hc' : IsCocartesianEdge
          (nerveMap (pullbackPosetSnd f g).monotone.functor ≫ stdSimplexOneIsoNerveFin2.inv)
          (posetEdge hab') :=
        (isCartesianEdge_iff_of_iso (Iso.refl _) eS
          (by simp [eS, Functor.map_comp]) (by simp)).1 hc
      exact hc'.isLocallyCocartesianEdge
  rw [hiff, isCocartesianEdge_nerveMap_orderHom_iff]
  constructor
  · intro h c hac hfc
    exact (h ⟨(c, 1), hfc⟩ ⟨hac, Fin.zero_le 1⟩ le_rfl).1
  · rintro h ⟨⟨c, i⟩, hci⟩ ⟨hac, _⟩ h1i
    have hi : i = 1 := le_antisymm (Fin.le_last i) h1i
    subst hi
    exact ⟨h c hac hci, le_rfl⟩

/-! ### Positive witnesses (Corollary 5.2.2.4) -/

theorem isCartesianFibration_grid :
    IsCartesianFibration (nerveMap Grid.proj.monotone.functor) := by
  rw [isCartesianFibration_nerveMap_iff_isFibered]
  apply isFibered_orderHom_of_exists_greatest
  intro ⟨a, b⟩ k hk
  exact ⟨⟨a, k⟩, ⟨le_rfl, hk⟩, rfl, fun ⟨x, y⟩ ⟨hxa, _⟩ hyk ↦ ⟨hxa, hyk⟩⟩

/-- In `Grid →o Fin 3`, `⟨0, 0⟩ ≤ ⟨0, 1⟩` is locally coCartesian, hence coCartesian
by HTT Corollary 5.2.2.4. -/
example : IsCocartesianEdge (nerveMap Grid.proj.monotone.functor)
    (posetEdge (show (⟨0, 0⟩ : Grid) ≤ ⟨0, 1⟩ by decide)) := by
  rw [isCartesianFibration_grid.isCocartesianEdge_iff_isLocallyCocartesianEdge,
    isLocallyCocartesianEdge_nerveMap_orderHom_iff]
  rintro ⟨a, b⟩ _ hb
  exact ⟨Fin.zero_le a, hb.symm.le⟩

/-- In `Grid →o Fin 3`, `⟨0, 0⟩ ≤ ⟨1, 1⟩` is NOT locally coCartesian, hence NOT
coCartesian by HTT Corollary 5.2.2.4. -/
example : ¬ IsCocartesianEdge (nerveMap Grid.proj.monotone.functor)
    (posetEdge (show (⟨0, 0⟩ : Grid) ≤ ⟨1, 1⟩ by decide)) := by
  rw [isCartesianFibration_grid.isCocartesianEdge_iff_isLocallyCocartesianEdge,
    isLocallyCocartesianEdge_nerveMap_orderHom_iff]
  intro h
  have hle := h ⟨0, 1⟩ (by decide) rfl
  exact absurd hle.1 (by decide)

/-! ### Negative control: locally Cartesian fibration without `(*)` -/

namespace FivePoset

/-- The locally coCartesian edge `x₁ ≤ y₁` over `0 → 1`. -/
def eBar : (Δ[1] : SSet.{0}) ⟶ nerve FivePoset :=
  posetEdge (show x₁ ≤ y₁ by decide)

/-- The 2-simplex `x₀ ≤ y₀ ≤ z` witnessing failure of `(*)` in Lemma 5.2.2.3. -/
def badTriangle : (Δ[2] : SSet.{0}) ⟶ nerve FivePoset :=
  posetTriangle (show x₀ ≤ y₀ by decide) (show y₀ ≤ z by decide)

/-- `nerveMap proj` is a locally Cartesian fibration. -/
theorem isLocallyCartesianFibration_proj :
    IsLocallyCartesianFibration (nerveMap proj.monotone.functor) := by
  apply isLocallyCartesianFibration_nerveMap_of_exists_fiber_greatest
  intro b k hk
  cases b
  · fin_cases k
    · exact ⟨x₀, le_rfl, rfl, fun c ↦ by cases c <;> decide⟩
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
  · fin_cases k
    · exact ⟨x₁, le_rfl, rfl, fun c ↦ by cases c <;> decide⟩
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
  · fin_cases k
    · exact ⟨x₀, by decide, rfl, fun c ↦ by cases c <;> decide⟩
    · exact ⟨y₀, le_rfl, rfl, fun c ↦ by cases c <;> decide⟩
    · exact absurd hk (by decide)
  · fin_cases k
    · exact ⟨x₁, by decide, rfl, fun c ↦ by cases c <;> decide⟩
    · exact ⟨y₁, le_rfl, rfl, fun c ↦ by cases c <;> decide⟩
    · exact absurd hk (by decide)
  · fin_cases k
    · exact ⟨x₁, by decide, rfl, fun c ↦ by cases c <;> decide⟩
    · exact ⟨y₀, by decide, rfl, fun c ↦ by cases c <;> decide⟩
    · exact ⟨z, le_rfl, rfl, fun c ↦ by cases c <;> decide⟩

/-- `eBar = (x₁ ≤ y₁)` is locally coCartesian. -/
theorem isLocallyCocartesianEdge_eBar :
    IsLocallyCocartesianEdge (nerveMap proj.monotone.functor) eBar := by
  rw [eBar, isLocallyCocartesianEdge_nerveMap_orderHom_iff]
  intro c
  cases c <;> decide

/-- `eBar = (x₁ ≤ y₁)` is NOT coCartesian. -/
theorem not_isCocartesianEdge_eBar :
    ¬ IsCocartesianEdge (nerveMap proj.monotone.functor) eBar := by
  rw [eBar, isCocartesianEdge_nerveMap_orderHom_iff]
  intro h
  exact absurd (h z (by decide) (by decide)) (by decide)

/-- Consequently `nerveMap proj` is NOT a Cartesian fibration (witnessing the necessity of
`IsCartesianFibration` in HTT Corollary 5.2.2.4). -/
example : ¬ IsCartesianFibration (nerveMap proj.monotone.functor) := fun hcart ↦
  not_isCocartesianEdge_eBar
    ((hcart.isCocartesianEdge_iff_isLocallyCocartesianEdge eBar).2 isLocallyCocartesianEdge_eBar)

/-- Explicit witness that hypothesis `(*)` of HTT Lemma 5.2.2.3 fails over `e = (0 → 1)`:
on `σ = (x₀ ≤ y₀ ≤ z)`, we have `p(d₂σ) = p(eBar)`, both `d₂σ` and `d₀σ` are locally
Cartesian, and `d₁σ` is NOT locally Cartesian. -/
example :
    (stdSimplex.δ (2 : Fin 3) ≫ badTriangle) ≫ nerveMap proj.monotone.functor =
      eBar ≫ nerveMap proj.monotone.functor ∧
    IsLocallyCartesianEdge (nerveMap proj.monotone.functor)
      (stdSimplex.δ (2 : Fin 3) ≫ badTriangle) ∧
    IsLocallyCartesianEdge (nerveMap proj.monotone.functor)
      (stdSimplex.δ (0 : Fin 3) ≫ badTriangle) ∧
    ¬ IsLocallyCartesianEdge (nerveMap proj.monotone.functor)
      (stdSimplex.δ (1 : Fin 3) ≫ badTriangle) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [badTriangle, delta_two_comp_posetTriangle, posetEdge_comp_nerveMap,
      eBar, posetEdge_comp_nerveMap]
    rfl
  · rw [badTriangle, delta_two_comp_posetTriangle, isLocallyCartesianEdge_nerveMap_orderHom_iff]
    intro c
    cases c <;> decide
  · rw [badTriangle, delta_zero_comp_posetTriangle, isLocallyCartesianEdge_nerveMap_orderHom_iff]
    intro c
    cases c <;> decide
  · rw [badTriangle, delta_one_comp_posetTriangle, isLocallyCartesianEdge_nerveMap_orderHom_iff]
    intro h
    exact absurd (h x₁ (by decide) rfl) (by decide)

end FivePoset

end

end LocallyCocartesianCriterionExamples
