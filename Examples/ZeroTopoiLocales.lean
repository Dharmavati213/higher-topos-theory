import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Concrete Examples and Negative Controls for HTT §6.4.2

1. **Positive witnesses**:
   - `Opens Bool` is a locale (`isLocale_opens Bool`).
   - `TopCat.of Bool` (discrete finite Hausdorff space) is sober and corresponds to a spatial locale
     under `soberTopEquivSpatialLocale`.
   - `nerve Bool` is a 0-category with universal small colimits (Proposition 6.4.2.5).
2. **Negative control 1 (Non-spatial locale — HTT Example 6.4.2.4)**:
   - `CohenLocale`: regular upward-closed subsets of `List Bool` (the Cohen forcing complete Boolean
     algebra). It is a nontrivial locale (`⊥ ≠ ⊤`) with NO points (`IsEmpty (LocalePrimeFilter
     CohenLocale)`), hence `¬ IsSpatialLocale (Locale.of CohenLocale)` and the counit
     `topToLocaleAdjunction.counit.app (Locale.of CohenLocale)` is NOT an isomorphism.
3. **Negative control 2 (Non-locale complete lattice `M₃` — HTT Proposition 6.4.2.5)**:
   - `DiamondM3 = {⊥, a, b, c, ⊤}` is a `CompleteLattice`, so `nerve DiamondM3` is a 0-category
     admitting all small colimits (`HasSmallColimits`), yet `¬ IsLocale DiamondM3` and hence
     `¬ HasUniversalSmallColimits (nerve DiamondM3)`.
4. **Negative control 3 (Non-disjoint coproducts — HTT Remark 6.4.2.7)**:
   - In `Bool`, `true ≠ ⊥`, so the self-coproduct `true ⊔ true = true` has non-initial pullback
     `true ×_{true ⊔ true} true = true`.
-/

open CategoryTheory Opposite Order SSet TopologicalSpace
open scoped MonoidalCategory Simplicial

namespace HigherToposTheory.ZeroTopoiLocalesExamples

/-! ### 1. Positive witnesses -/

example : IsLocale (Opens Bool) :=
  isLocale_opens Bool

example : IsSpatialLocale (topToLocale.obj (TopCat.of Bool)) :=
  isSpatialLocale_topToLocale (TopCat.of Bool)

example : IsIso (topToLocaleAdjunction.unit.app (TopCat.of Bool)) :=
  (isIso_topToLocaleAdjunction_unit_iff (TopCat.of Bool)).2 ⟨inferInstance, inferInstance⟩

example : HasSmallColimits (nerve Bool) ∧ HasUniversalSmallColimits (nerve Bool) :=
  ⟨hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩),
   (hasUniversalSmallColimits_nerve_iff_isLocale (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)).2
     (Order.Frame.isLocale Bool)⟩

/-! ### 2. Negative control 1: Cohen forcing non-spatial locale (HTT Example 6.4.2.4) -/

/-- A regular upward-closed subset of `List Bool` (ordered by prefix extension `<+:`). -/
structure CohenLocale where
  carrier : Set (List Bool)
  upward : ∀ ⦃p q : List Bool⦄, p ∈ carrier → p <+: q → q ∈ carrier
  regular : ∀ p : List Bool, (∀ q : List Bool, p <+: q → ∃ r : List Bool, q <+: r ∧ r ∈ carrier) →
    p ∈ carrier

namespace CohenLocale

instance : SetLike CohenLocale (List Bool) where
  coe u := u.carrier
  coe_injective u v h := by cases u; cases v; congr

@[ext]
theorem ext {u v : CohenLocale} (h : ∀ p, p ∈ u ↔ p ∈ v) : u = v :=
  SetLike.ext h

/-- Regularization of a subset of `List Bool`. -/
def regularize (A : Set (List Bool)) : CohenLocale where
  carrier := { p | ∀ q : List Bool, p <+: q → ∃ r : List Bool, q <+: r ∧ r ∈ A }
  upward p q hp hpq q' hqq' := hp q' (hpq.trans hqq')
  regular p hp q hpq := by
    obtain ⟨r, hqr, hr⟩ := hp q hpq
    obtain ⟨r', hrr', hr'⟩ := hr r List.prefix_rfl
    exact ⟨r', hqr.trans hrr', hr'⟩

instance : CompleteLattice CohenLocale where
  le u v := ∀ p, p ∈ u → p ∈ v
  le_refl _ _ h := h
  le_trans _ _ _ hab hbc p hp := hbc p (hab p hp)
  le_antisymm _ _ hab hba := ext fun p ↦ ⟨hab p, hba p⟩
  sup u v := regularize (u.carrier ∪ v.carrier)
  le_sup_left u v p hp q hpq := ⟨q, List.prefix_rfl, Or.inl (u.upward hp hpq)⟩
  le_sup_right u v p hp q hpq := ⟨q, List.prefix_rfl, Or.inr (v.upward hp hpq)⟩
  sup_le u v w huw hvw p hp := w.regular p fun q hpq ↦ by
    obtain ⟨r, hqr, hr | hr⟩ := hp q hpq
    · exact ⟨r, hqr, huw r hr⟩
    · exact ⟨r, hqr, hvw r hr⟩
  inf u v :=
    { carrier := u.carrier ∩ v.carrier
      upward := fun p q ⟨hu, hv⟩ hpq ↦ ⟨u.upward hu hpq, v.upward hv hpq⟩
      regular := fun p hp ↦
        ⟨u.regular p fun q hpq ↦ by obtain ⟨r, hqr, hr, _⟩ := hp q hpq; exact ⟨r, hqr, hr⟩,
         v.regular p fun q hpq ↦ by obtain ⟨r, hqr, _, hr⟩ := hp q hpq; exact ⟨r, hqr, hr⟩⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hab hac p hp := ⟨hab p hp, hac p hp⟩
  top :=
    { carrier := Set.univ
      upward := fun _ _ _ _ ↦ trivial
      regular := fun _ _ ↦ trivial }
  le_top _ _ _ := trivial
  bot :=
    { carrier := ∅
      upward := fun _ _ h _ ↦ h.elim
      regular := fun p hp ↦ by obtain ⟨_, _, hr⟩ := hp p List.prefix_rfl; exact hr }
  bot_le _ _ h := h.elim
  sSup S := regularize (⋃ u ∈ S, u.carrier)
  isLUB_sSup S :=
    ⟨fun u hu p hp q hpq ↦ ⟨q, List.prefix_rfl, Set.mem_biUnion hu (u.upward hp hpq)⟩,
     fun w hw p hp ↦ w.regular p fun q hpq ↦ by
       obtain ⟨r, hqr, hr⟩ := hp q hpq
       obtain ⟨u, huS, hru⟩ := Set.mem_iUnion₂.mp hr
       exact ⟨r, hqr, hw huS r hru⟩⟩
  sInf S :=
    { carrier := ⋂ u ∈ S, u.carrier
      upward := fun p q hp hpq ↦ Set.mem_iInter₂.mpr fun u hu ↦
        u.upward (Set.mem_iInter₂.mp hp u hu) hpq
      regular := fun p hp ↦ Set.mem_iInter₂.mpr fun u hu ↦ u.regular p fun q hpq ↦ by
        obtain ⟨r, hqr, hr⟩ := hp q hpq
        exact ⟨r, hqr, Set.mem_iInter₂.mp hr u hu⟩ }
  isGLB_sInf S :=
    ⟨fun u hu p hp ↦ Set.mem_iInter₂.mp hp u hu,
     fun w hw p hp ↦ Set.mem_iInter₂.mpr fun u hu ↦ hw hu p hp⟩

instance : Order.Frame CohenLocale where
  himp u v :=
    { carrier := { p | ∀ q : List Bool, p <+: q → q ∈ u → q ∈ v }
      upward := fun p p' hp hpp' q hp'q hqu ↦ hp q (hpp'.trans hp'q) hqu
      regular := fun p hp q hpq hqu ↦ v.regular q fun q' hqq' ↦ by
        obtain ⟨r, hq'r, hr⟩ := hp q' (hpq.trans hqq')
        exact ⟨r, hq'r, hr r List.prefix_rfl (u.upward hqu (hqq'.trans hq'r))⟩ }
  le_himp_iff w u v :=
    ⟨fun h p ⟨hpw, hpu⟩ ↦ h p hpw p List.prefix_rfl hpu,
     fun h p hpw q hpq hqu ↦ h q ⟨w.upward hpw hpq, hqu⟩⟩
  compl u :=
    { carrier := { p | ∀ q : List Bool, p <+: q → q ∈ u → False }
      upward := fun p p' hp hpp' q hp'q hqu ↦ hp q (hpp'.trans hp'q) hqu
      regular := fun p hp q hpq hqu ↦ by
        obtain ⟨r, hqr, hr⟩ := hp q hpq
        exact hr r List.prefix_rfl (u.upward hqu hqr) }
  himp_bot _ := rfl

theorem bot_ne_top : (⊥ : CohenLocale) ≠ ⊤ := by
  intro h
  have hMem : ([] : List Bool) ∈ (⊤ : CohenLocale) := trivial
  rw [← h] at hMem
  exact hMem

/-- The clopen forcing condition `bitSet n b = { p | n < p.length ∧ p[n] = b }`. -/
def bitSet (n : ℕ) (b : Bool) : CohenLocale where
  carrier := { p | ∃ h : n < p.length, p[n] = b }
  upward := fun p q ⟨hLen, hVal⟩ hpq ↦ by
    obtain ⟨t, rfl⟩ := hpq
    refine ⟨Nat.lt_of_lt_of_le hLen (by simp), ?_⟩
    rw [List.getElem_append_left hLen]
    exact hVal
  regular p hp := by
    by_cases hLen : n < p.length
    · obtain ⟨r, ⟨t, rfl⟩, _, hVal⟩ := hp p List.prefix_rfl
      refine ⟨hLen, ?_⟩
      rw [← hVal, List.getElem_append_left hLen]
    · exfalso
      let q : List Bool := p ++ List.replicate (n - p.length + 1) (!b)
      have hpq : p <+: q := List.prefix_append p _
      have hqLen : n < q.length := by
        simp only [q, List.length_append, List.length_replicate]
        omega
      have hqVal : q[n] = !b := by
        simp only [q]
        rw [List.getElem_append_right (Nat.not_lt.mp hLen)]
        simp
      obtain ⟨r, ⟨t, rfl⟩, _, hrVal⟩ := hp q hpq
      rw [List.getElem_append_left hqLen, hqVal] at hrVal
      cases b <;> cases hrVal

theorem bitSet_inf_not (n : ℕ) (b : Bool) : bitSet n b ⊓ bitSet n (!b) = ⊥ := by
  ext p
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rw [h1] at h2
    cases b <;> cases h2
  · intro h; exact h.elim

theorem bitSet_sup_not (n : ℕ) : bitSet n true ⊔ bitSet n false = ⊤ := by
  ext p
  constructor
  · intro _; trivial
  · intro _ q _
    by_cases hLen : n < q.length
    · refine ⟨q, List.prefix_rfl, ?_⟩
      cases hq : q[n]
      · exact Or.inr ⟨hLen, hq⟩
      · exact Or.inl ⟨hLen, hq⟩
    · let r : List Bool := q ++ List.replicate (n - q.length + 1) true
      refine ⟨r, List.prefix_append q _, Or.inl ⟨?_, ?_⟩⟩
      · simp only [r, List.length_append, List.length_replicate]
        omega
      · simp only [r]
        rw [List.getElem_append_right (Nat.not_lt.mp hLen)]
        simp

/-- The Cohen forcing locale has NO points (no completely prime filters). -/
theorem isEmpty_localePrimeFilter : IsEmpty (LocalePrimeFilter CohenLocale) := by
  refine ⟨fun F ↦ ?_⟩
  have hChoice : ∀ n : ℕ, ∃ b : Bool, bitSet n b ∈ F := by
    intro n
    have hTop : bitSet n true ⊔ bitSet n false ∈ F := by
      rw [bitSet_sup_not n]
      exact F.top_mem
    have hEq : bitSet n true ⊔ bitSet n false = sSup ({bitSet n true, bitSet n false} : Set CohenLocale) :=
      sSup_pair.symm
    rw [hEq, F.sSup_mem_iff] at hTop
    obtain ⟨u, rfl | rfl, huF⟩ := hTop
    · exact ⟨true, huF⟩
    · exact ⟨false, huF⟩
  let f : ℕ → Bool := fun n ↦ (hChoice n).choose
  have hf : ∀ n : ℕ, bitSet n (f n) ∈ F := fun n ↦ (hChoice n).choose_spec
  have hCover : sSup (Set.range fun n : ℕ ↦ bitSet n (!(f n))) = ⊤ := by
    ext p
    constructor
    · intro _; trivial
    · intro _ q _
      let m := q.length
      let r : List Bool := q ++ [!(f m)]
      refine ⟨r, List.prefix_append q _, Set.mem_biUnion ⟨m, rfl⟩ ⟨?_, ?_⟩⟩
      · simp [r, m]
      · simp [r, m]
  have hTopMem : sSup (Set.range fun n : ℕ ↦ bitSet n (!(f n))) ∈ F := by
    rw [hCover]
    exact F.top_mem
  obtain ⟨_, ⟨n, rfl⟩, hNot⟩ := F.sSup_mem' hTopMem
  have hBot : (⊥ : CohenLocale) ∈ F := by
    rw [← bitSet_inf_not n (f n)]
    exact F.inf_mem (hf n) hNot
  exact F.not_bot_mem hBot

/-- **Negative control (HTT Example 6.4.2.4):** `CohenLocale` is a nontrivial locale that is NOT
spatial, so the counit `topToLocale (localeToTop U) ⟶ U` is NOT an isomorphism. -/
theorem not_isSpatialLocale_cohenLocale :
    ¬ IsSpatialLocale (Locale.of CohenLocale) ∧
      ¬ IsIso (topToLocaleAdjunction.counit.app (Locale.of CohenLocale)) := by
  have hNot : ¬ IsSpatialLocale (Locale.of CohenLocale) := by
    intro hSpat
    have hTopLeBot : (⊤ : CohenLocale) ≤ ⊥ :=
      hSpat ⊤ ⊥ fun F _ ↦ (isEmpty_localePrimeFilter.false F).elim
    exact bot_ne_top (le_antisymm bot_le hTopLeBot)
  exact ⟨hNot, fun hIso ↦ hNot ((isIso_topToLocaleAdjunction_counit_iff _).1 hIso)⟩

end CohenLocale

/-! ### 3. Negative control 2: Non-locale complete lattice `M₃` (HTT Proposition 6.4.2.5) -/

/-- The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}`. -/
inductive DiamondM3 : Type where
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

namespace DiamondM3

def le (x y : DiamondM3) : Prop :=
  match x, y with
  | bot, _ => True
  | _, top => True
  | a, a => True
  | b, b => True
  | c, c => True
  | _, _ => False

instance : DecidableRel le := fun x y ↦ by cases x <;> cases y <;> unfold le <;> infer_instance

def supFn (x y : DiamondM3) : DiamondM3 :=
  match x, y with
  | bot, y => y
  | x, bot => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => top

def infFn (x y : DiamondM3) : DiamondM3 :=
  match x, y with
  | top, y => y
  | x, top => x
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => bot

noncomputable def sSupFn (s : Set DiamondM3) : DiamondM3 :=
  open scoped Classical in
  if top ∈ s then top
  else if a ∈ s ∧ b ∈ s then top
  else if a ∈ s ∧ c ∈ s then top
  else if b ∈ s ∧ c ∈ s then top
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else bot

noncomputable def sInfFn (s : Set DiamondM3) : DiamondM3 :=
  open scoped Classical in
  if bot ∈ s then bot
  else if a ∈ s ∧ b ∈ s then bot
  else if a ∈ s ∧ c ∈ s then bot
  else if b ∈ s ∧ c ∈ s then bot
  else if a ∈ s then a
  else if b ∈ s then b
  else if c ∈ s then c
  else top

noncomputable instance : CompleteLattice DiamondM3 where
  le := le
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  sup := supFn
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp [le, supFn] at hxz hyz ⊢
  inf := infFn
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp [le, infFn] at hxy hxz ⊢
  top := top
  le_top x := by cases x <;> decide
  bot := bot
  bot_le x := by cases x <;> decide
  sSup := sSupFn
  isLUB_sSup s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sSupFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sSupFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2; simp [le] at h1' h2')
  sInf := sInfFn
  isGLB_sInf s := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x <;> dsimp only [sInfFn] <;> split_ifs <;> simp_all [le]
    · cases y <;> dsimp only [sInfFn] <;> split_ifs <;>
        first
        | decide
        | (have h1 := hy ‹_›; simp [le] at h1)
        | (rcases ‹_ ∧ _› with ⟨h1, h2⟩; have h1' := hy h1; have h2' := hy h2; simp [le] at h1' h2')

theorem not_isLocale : ¬ IsLocale DiamondM3 := by
  rw [isLocale_iff_sSup_inf_eq]
  intro hDist
  have h := hDist ({a, b} : Set DiamondM3) c
  have hLHS : sSup ((· ⊓ c) '' ({a, b} : Set DiamondM3)) = bot := by
    have hImg : (· ⊓ c) '' ({a, b} : Set DiamondM3) = {bot} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> rfl
      · rintro rfl; exact ⟨a, Or.inl rfl, rfl⟩
    rw [hImg, sSup_singleton]
  have hRHS : sSup ({a, b} : Set DiamondM3) ⊓ c = c := by
    rw [sSup_pair]
    rfl
  rw [hLHS, hRHS] at h
  cases h

/-- **Negative control (HTT Proposition 6.4.2.5):** `nerve DiamondM3` is a 0-category admitting
all small colimits, yet its colimits are NOT universal because `DiamondM3` is not a locale. -/
theorem diamondM3_smallColimits_not_universal :
    IsNCategory 0 (nerve DiamondM3) ∧
      HasSmallColimits (nerve DiamondM3) ∧
      ¬ HasUniversalSmallColimits (nerve DiamondM3) := by
  refine ⟨isNCategory_zero_nerve DiamondM3,
    hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩), ?_⟩
  rw [hasUniversalSmallColimits_nerve_iff_isLocale (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)]
  exact not_isLocale

end DiamondM3

/-! ### 4. Negative control 3: Non-disjoint coproducts in a 0-topos (HTT Remark 6.4.2.7) -/

example :
    IsColimitDiagram (selfCoproductDiagram true) ∧
      IsPullbackSquare (SSet.const (ComposableArrows.mk₀ true) : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve Bool) ∧
      ¬ LeanFormalizations.Quasicategories.IsInitial (nerve Bool) (nerveEquiv.symm true) :=
  not_disjoint_coproducts_of_nontrivial_locale (u := true) (by decide)

end HigherToposTheory.ZeroTopoiLocalesExamples
