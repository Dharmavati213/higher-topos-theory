module

public import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import Mathlib.CategoryTheory.Limits.Final
import Mathlib.Data.Finset.Max
import all HigherToposTheory.Chapter1.AugmentedOrdinalCuts

/-!
# The two-endpoint comma index

The ordinary indexing calculation for the left Kan extension in the proof of
[HTT 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=642),
April 2017, printed p. 624.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.AugmentedParallelPair

noncomputable section

/-- Degree zero of the original positive index. -/
abbrev zero : PositiveIndex.{u} := ⟨op ⟨.degreeZero⟩, by
  nofun⟩

/-- Degree one of the original positive index. -/
abbrev one : PositiveIndex.{u} := ⟨op ⟨.degreeOne⟩, by
  nofun⟩

/-- The original endpoint arrow indexed by its image in `[1]`. -/
@[expose] def endpoint (e : Fin 2) : one.{u} ⟶ zero.{u} :=
  ⟨(AsSmall.up.map ((augmentationHomEquiv 0 .degreeOne).symm
    (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)))).op⟩

/-- The ordinary comma category over degree `n` of the two-endpoint inclusion. -/
abbrev EndpointComma (n : ℕ) :=
  CostructuredArrow positiveToSimplex (op (⟨⦋n⦌⟩ : AsSmall.{u} SimplexCategory))

/-- The degree-zero object in the comma category. -/
@[expose] def commaZero (n : ℕ) : EndpointComma.{u} n :=
  CostructuredArrow.mk (Y := zero) (AsSmall.up.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).op

/-- The degree-one comma object with structure map `c` in the simplex category. -/
@[expose] def commaOne {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) : EndpointComma.{u} n :=
  CostructuredArrow.mk (Y := one) (AsSmall.up.map c).op

@[simp] theorem commaZero_left (n : ℕ) : (commaZero.{u} n).left = zero := rfl

@[simp] theorem commaOne_left {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) : (commaOne.{u} c).left = one := rfl

/-- The original endpoint arrow is the comma morphism from the matching constant. -/
@[expose] def commaCollapse (n : ℕ) (e : Fin 2) :
    commaOne.{u} (SimplexCategory.const ⦋n⦌ ⦋1⦌ e) ⟶ commaZero n :=
  CostructuredArrow.homMk (endpoint e) (by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map (SimplexCategory.const_fac_thru_zero _ _ e).symm)

@[simp] theorem commaCollapse_left (n : ℕ) (e : Fin 2) :
    (commaCollapse.{u} n e).left = endpoint e := rfl

/-- The actual comma transition induced by a simplex morphism. -/
abbrev commaTransition {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    EndpointComma.{u} n ⥤ EndpointComma.{u} m :=
  CostructuredArrow.map (AsSmall.up.map α).op

@[simp] theorem commaTransition_zero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (commaTransition.{u} α).obj (commaZero n) = commaZero m := by
  have h : α ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 :=
    SimplexCategory.eq_const_to_zero _
  exact congrArg (fun f => CostructuredArrow.mk (S := positiveToSimplex) (Y := zero)
    (AsSmall.up.map f).op) h

@[simp] theorem commaTransition_one {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌) :
    (commaTransition.{u} α).obj (commaOne c) = commaOne (α ≫ c) := rfl

/-- If the composite is constant, the image of the original comma leg factors through the
zero summand by the original endpoint with that value. -/
def commaTransition_collapse {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (c : ⦋n⦌ ⟶ ⦋1⦌)
    (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (commaTransition.{u} α).obj (commaOne c) ⟶ commaZero m :=
  CostructuredArrow.homMk (endpoint e) (by
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map ((SimplexCategory.const_fac_thru_zero _ _ e).symm.trans h.symm))

@[simp] theorem commaTransition_collapse_left {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ⦋n⦌ ⟶ ⦋1⦌) (e : Fin 2) (h : α ≫ c = SimplexCategory.const ⦋m⦌ ⦋1⦌ e) :
    (commaTransition_collapse.{u} α c e h).left = endpoint e := by
  unfold commaTransition_collapse
  rfl

/-- The cut with last zero at `j`. -/
@[expose] def cut {n : ℕ} (j : Fin n) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => if i.val ≤ j.val then 0 else 1, by
      intro a b hab
      change a.val ≤ b.val at hab
      change (if a.val ≤ j.val then (0 : Fin 2) else 1) ≤ (if b.val ≤ j.val then 0 else 1)
      split_ifs <;> first | decide | omega⟩

private theorem cut_apply {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    (cut j).toOrderHom i = if i.val ≤ j.val then 0 else 1 := rfl

/-- Every cut takes both values in `[1]`. -/
theorem cut_ne_const {n : ℕ} (j : Fin n) (e : Fin 2) :
    cut j ≠ SimplexCategory.const ⦋n⦌ ⦋1⦌ e := by
  intro h
  have h₀ := SimplexCategory.congr_toOrderHom_apply h (j.castSucc)
  have h₁ := SimplexCategory.congr_toOrderHom_apply h (j.succ)
  rw [cut_apply, ite_eq_left (show j.castSucc.val ≤ j.val from Nat.le_refl _)] at h₀
  rw [cut_apply, ite_eq_right (show ¬j.succ.val ≤ j.val from Nat.not_succ_le_self _)] at h₁
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.trans h₁.symm)

/-- A monotone map to `[1]` is either constant or a cut. -/
theorem eq_const_or_cut {n : ℕ} (c : ⦋n⦌ ⟶ ⦋1⦌) :
    (∃ e, c = SimplexCategory.const ⦋n⦌ ⦋1⦌ e) ∨ ∃ j, c = cut j := by
  classical
  let zeros : Finset (Fin (n + 1)) := Finset.univ.filter fun i => c.toOrderHom i = 0
  by_cases h : zeros.Nonempty
  · let i := zeros.max' h
    have memZeros (k : Fin (n + 1)) : k ∈ zeros ↔ c.toOrderHom k = 0 := by
      simp [zeros]
    have hi : c.toOrderHom i = 0 := (memZeros i).1 (zeros.max'_mem h)
    have isZero (k : Fin (n + 1)) : c.toOrderHom k = 0 ↔ k ≤ i := by
      constructor
      · intro hk
        exact Finset.le_max' _ _ ((memZeros k).2 hk)
      · intro hk
        have hle := c.toOrderHom.monotone hk
        rw [hi] at hle
        exact le_antisymm hle (Fin.zero_le _)
    by_cases hlast : i.val < n
    · right
      refine ⟨⟨i, hlast⟩, ?_⟩
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      rw [cut_apply]
      by_cases hk : k.val ≤ i.val
      · rw [ite_eq_left hk]
        exact (isZero k).2 hk
      · rw [ite_eq_right hk]
        have hne : c.toOrderHom k ≠ 0 := fun e => hk ((isZero k).1 e)
        exact Fin.eq_one_of_ne_zero _ hne
    · left
      refine ⟨0, ?_⟩
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      have hklt : k.val < n + 1 := k.isLt
      exact (isZero k).2 (show k.val ≤ i.val by omega)
  · left
    refine ⟨1, ?_⟩
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    change c.toOrderHom k = 1
    have hne : c.toOrderHom k ≠ 0 := fun e =>
      h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩⟩
    exact Fin.eq_one_of_ne_zero _ hne

/-- The last-zero index of a cut is unique. -/
theorem cut_injective {n : ℕ} : Function.Injective (cut (n := n)) := by
  intro i j h
  have le_of_eq {a b : Fin n} (hab : cut a = cut b) : a ≤ b := by
    have h' := SimplexCategory.congr_toOrderHom_apply hab a.castSucc
    rw [cut_apply, cut_apply, ite_eq_left (show a.castSucc.val ≤ a.val from Nat.le_refl _)] at h'
    by_contra hn
    rw [ite_eq_right (show ¬a.castSucc.val ≤ b.val from hn)] at h'
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  exact le_antisymm (le_of_eq h) (le_of_eq h.symm)

private theorem positiveIndex_cases (a : PositiveIndex.{u}) : a = zero ∨ a = one := by
  obtain ⟨⟨⟨a⟩⟩, ha⟩ := a
  cases a with
  | minusOne => exact (ha rfl).elim
  | degreeZero => exact Or.inl rfl
  | degreeOne => exact Or.inr rfl

/-- Every comma object has one of the two original degrees. -/
theorem endpointComma_cases {n : ℕ} (x : EndpointComma.{u} n) :
    x = commaZero n ∨ ∃ c, x = commaOne c := by
  obtain ⟨a, ⟨⟨⟩⟩, f⟩ := x
  rcases positiveIndex_cases a with rfl | rfl
  · left
    exact congrArg (fun c : ⦋n⦌ ⟶ ⦋0⦌ => CostructuredArrow.mk (S := positiveToSimplex) (Y := zero)
      (AsSmall.up.map c).op) (SimplexCategory.eq_const_to_zero f.unop.down)
  · exact Or.inr ⟨f.unop.down, rfl⟩

private theorem zero_to_one_false (f : zero.{u} ⟶ one.{u}) : False := by
  have hinj := f.hom.unop.down.property
  change Function.Injective (WithInitial.down f.hom.unop.down.val).toOrderHom at hinj
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj (show (_ : Fin 1) = _ from Subsingleton.elim _ _))

private theorem one_to_one_eq_id (f : one.{u} ⟶ one.{u}) : f = 𝟙 _ := by
  let g : ⦋1⦌ ⟶ ⦋1⦌ := WithInitial.down f.hom.unop.down.val
  rcases SimplexCategory.eq_of_one_to_one g with ⟨e, he⟩ | hid
  · have hinj := f.hom.unop.down.property
    change Function.Injective g.toOrderHom at hinj
    rw [he] at hinj
    exact ((by decide : (0 : Fin 2) ≠ 1) (hinj rfl)).elim
  · exact InducedCategory.hom_ext (Quiver.Hom.unop_inj (ULift.ext (Subtype.ext hid)))

private theorem maps_eq_of_commaOne_hom {n : ℕ} {c d : ⦋n⦌ ⟶ ⦋1⦌}
    (f : commaOne.{u} c ⟶ commaOne d) : c = d := by
  have h := f.w
  rw [one_to_one_eq_id f.left] at h
  have h' : d ≫ 𝟙 ⦋1⦌ = c := congrArg (fun k => k.unop.down) h
  exact h'.symm.trans (Category.comp_id d)

private theorem const_of_commaOne_to_zero {n : ℕ} {c : ⦋n⦌ ⟶ ⦋1⦌}
    (f : commaOne.{u} c ⟶ commaZero n) :
    c = SimplexCategory.const ⦋n⦌ ⦋1⦌
      ((WithInitial.down f.left.hom.unop.down.val).toOrderHom 0) := by
  have h := congrArg (fun k => k.unop.down) f.w
  exact h.symm.trans (SimplexCategory.const_comp _ _ _)

private theorem comma_hom_subsingleton {n : ℕ} (x y : EndpointComma.{u} n) :
    Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => CostructuredArrow.hom_ext _ _ ?_⟩
  rcases endpointComma_cases x with rfl | ⟨c, rfl⟩ <;>
    rcases endpointComma_cases y with rfl | ⟨d, rfl⟩
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    exact (SimplexCategory.hom_zero_zero _).trans (SimplexCategory.hom_zero_zero _).symm
  · exact (zero_to_one_false f.left).elim
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    apply SimplexCategory.Hom.ext_zero_left
    exact SimplexCategory.congr_toOrderHom_apply
      ((const_of_commaOne_to_zero f).symm.trans (const_of_commaOne_to_zero g)) 0
  · exact (one_to_one_eq_id f.left).trans (one_to_one_eq_id g.left).symm

/-- The discrete family consists of the zero summand and the `n` cuts. -/
@[expose] def commaFamily (n : ℕ) : Discrete (ULift.{u} (Option (Fin n))) ⥤ EndpointComma.{u} n :=
  Discrete.functor fun a => match a.down with
    | none => commaZero n
    | some j => commaOne (cut j)

private theorem unique_commaFamily_target {n : ℕ} (x : EndpointComma.{u} n) :
    ∃ a : Discrete (ULift.{u} (Option (Fin n))),
      Nonempty (x ⟶ (commaFamily n).obj a) ∧
      ∀ b, (x ⟶ (commaFamily n).obj b) → a = b := by
  have atZero {b : Discrete (ULift.{u} (Option (Fin n)))}
      (f : x ⟶ (commaFamily n).obj b) (hx : x = commaZero n ∨
        ∃ e, x = commaOne (SimplexCategory.const ⦋n⦌ ⦋1⦌ e)) :
      Discrete.mk (ULift.up none) = b := by
    obtain ⟨⟨b⟩⟩ := b
    cases b with
    | none => rfl
    | some j =>
      rcases hx with rfl | ⟨e, rfl⟩
      · exact (zero_to_one_false f.left).elim
      · exact (cut_ne_const j e (maps_eq_of_commaOne_hom f).symm).elim
  rcases endpointComma_cases x with rfl | ⟨c, rfl⟩
  · exact ⟨⟨⟨none⟩⟩, ⟨𝟙 _⟩, fun _ f => atZero f (Or.inl rfl)⟩
  · rcases eq_const_or_cut c with ⟨e, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨⟨⟨none⟩⟩, ⟨commaCollapse n e⟩, fun _ f => atZero f (Or.inr ⟨e, rfl⟩)⟩
    · refine ⟨⟨⟨some j⟩⟩, ⟨𝟙 _⟩, ?_⟩
      rintro ⟨⟨_ | k⟩⟩ f
      · have hf := const_of_commaOne_to_zero f
        exact (cut_ne_const j _ hf).elim
      · obtain rfl := cut_injective (maps_eq_of_commaOne_hom f)
        rfl

private theorem commaFamily_hasInitial {n : ℕ} (x : EndpointComma.{u} n) :
    ∃ a : StructuredArrow x (commaFamily n), Nonempty (IsInitial a) := by
  obtain ⟨a, ⟨f⟩, h⟩ := unique_commaFamily_target x
  refine ⟨StructuredArrow.mk f, ⟨IsInitial.ofUniqueHom ?_ ?_⟩⟩
  · intro b
    exact StructuredArrow.homMk (eqToHom (h b.right b.hom))
      ((comma_hom_subsingleton x _).elim _ _)
  · intro b g
    exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

instance commaFamily_final (n : ℕ) : (commaFamily.{u} n).Final where
  out x := by
    obtain ⟨_, ⟨h⟩⟩ := commaFamily_hasInitial x
    exact isConnected_of_isInitial _ h

/-- The nerve of the discrete family is cofinal in the nerve of the ordinary comma. -/
theorem isCofinal_commaFamily (n : ℕ) : IsCofinal (nerveMap (commaFamily.{u} n)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro x
  obtain ⟨_, ⟨h⟩⟩ := commaFamily_hasInitial x
  exact isWeaklyContractible_nerve_of_isInitial h

end

end HigherToposTheory.AugmentedParallelPair
