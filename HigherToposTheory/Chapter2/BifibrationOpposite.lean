module

public import HigherToposTheory.Chapter2.Bifibrations
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Opposites of bifibrations

[HTT Remark 2.4.7.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=158),
April 9, 2017, printed p. 140. Taking opposites and swapping the base factors
exchanges the two outer horn lifting conditions of a bifibration.

The edge reversal calculations and the comparison of horns with reversed indices
adapt Keima Akasaka’s work in
[Shared Lean at `6e96c78`](https://github.com/higher-category-formalization/lean-formalizations/blob/6e96c78fe982b6fe0a0d54042403859fd87e27f4/LeanFormalizations/Quasicategories/LastOuterHornFilling.lean#L87-L116)
under Apache-2.0, reproduced in `LICENSES/lean-formalizations-Apache-2.0.txt`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories (innerFibrations_iff_op_innerFibrations opHornIso
  opHornIso_inv_right)
open scoped MonoidalCategory Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The opposite product, with its two factors in the order used for bifibrations. -/
def bifibrationOpBaseIso (S T : SSet.{u}) : (S ⊗ T).op ≅ T.op ⊗ S.op :=
  prodComparisonIso SSet.opFunctor S T ≪≫ β_ S.op T.op

/-- The opposite of the given map, with the two base factors exchanged. -/
@[expose] def bifibrationOp {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) : X.op ⟶ T.op ⊗ S.op :=
  SSet.opFunctor.map p ≫ (bifibrationOpBaseIso S T).hom

@[reassoc (attr := simp)]
theorem bifibrationOp_fst {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) :
    bifibrationOp p ≫ fst T.op S.op = SSet.opFunctor.map (p ≫ snd S T) := by
  simp [bifibrationOp, bifibrationOpBaseIso]

@[reassoc (attr := simp)]
theorem bifibrationOp_snd {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) :
    bifibrationOp p ≫ snd T.op S.op = SSet.opFunctor.map (p ≫ fst S T) := by
  simp [bifibrationOp, bifibrationOpBaseIso]

private theorem initialEdge_op (n : ℕ) :
    stdSimplexInitialEdge n ≫ (stdSimplex.opIso ⦋n + 1⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplexFinalEdge.{u} n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem finalEdge_op (n : ℕ) :
    stdSimplexFinalEdge n ≫ (stdSimplex.opIso ⦋n + 1⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplexInitialEdge.{u} n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  · change (Fin.last (n + 1)).rev = (0 : Fin (n + 2))
    exact Fin.rev_last _
  · change ((Fin.last n).castSucc).rev = (1 : Fin (n + 2))
    ext
    simp [Fin.rev]

private theorem isDegenerateEdge_op_iff {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsDegenerateEdge ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e) ↔
      IsDegenerateEdge e := by
  rw [isDegenerateEdge_iff_mem_degenerate, isDegenerateEdge_iff_mem_degenerate,
    ← SSet.opObjEquiv_mem_degenerate_iff]
  have h : SSet.opObjEquiv (SSet.yonedaEquiv
      ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e)) = SSet.yonedaEquiv e := by
    rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply]
    rw [show SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) by
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl, ← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp]
    rfl
  rw [h]

/-- Compare prescribed lifting problems after reversing the horn and changing the target by an
isomorphism. The lower map determines whether each lifting problem is required. -/
private theorem forall_hasLift_op_iff {A B C D X Y Z : SSet.{u}}
    {i : A ⟶ B} {j : C ⟶ D} (p : X ⟶ Y) (t : Y.op ≅ Z)
    (e : Arrow.mk (SSet.opFunctor.map i) ≅ Arrow.mk j)
    (P : (B ⟶ Y) → Prop) (Q : (D ⟶ Z) → Prop)
    (hPred : ∀ f, Q (e.inv.right ≫ SSet.opFunctor.map f ≫ t.hom) ↔ P f) :
    (∀ {a f} (sq : CommSq a j (SSet.opFunctor.map p ≫ t.hom) f), Q f → sq.HasLift) ↔
      (∀ {a f} (sq : CommSq a i p f), P f → sq.HasLift) := by
  let ff := SSet.opEquivalence.{u}.fullyFaithfulFunctor
  let left := Arrow.leftFunc.mapIso e
  let right := Arrow.rightFunc.mapIso e
  let top : (A ⟶ X) ≃ (C ⟶ X.op) := ff.homEquiv.trans (left.homCongr (Iso.refl _))
  let bot : (B ⟶ Y) ≃ (D ⟶ Z) := ff.homEquiv.trans (right.homCongr t)
  let diag : (B ⟶ X) ≃ (D ⟶ X.op) := ff.homEquiv.trans (right.homCongr (Iso.refl _))
  have hArrow : j ≫ right.inv = left.inv ≫ SSet.opFunctor.map i := (Arrow.w e.inv).symm
  have hLeft (l : B ⟶ X) : j ≫ diag l = top (i ≫ l) := by
    change j ≫ (right.inv ≫ SSet.opFunctor.map l ≫ 𝟙 _) =
      left.inv ≫ SSet.opFunctor.map (i ≫ l) ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, ← Category.assoc, hArrow, Category.assoc,
      Functor.map_comp]
  have hRight (l : B ⟶ X) : diag l ≫ (SSet.opFunctor.map p ≫ t.hom) = bot (l ≫ p) := by
    change (right.inv ≫ SSet.opFunctor.map l ≫ 𝟙 _) ≫ (SSet.opFunctor.map p ≫ t.hom) =
      right.inv ≫ SSet.opFunctor.map (l ≫ p) ≫ t.hom
    simp only [Functor.map_comp, Category.comp_id, Category.assoc]
  have hSq (a : A ⟶ X) (f : B ⟶ Y) :
      CommSq (top a) j (SSet.opFunctor.map p ≫ t.hom) (bot f) ↔ CommSq a i p f := by
    have hTop : top a ≫ (SSet.opFunctor.map p ≫ t.hom) =
        left.inv ≫ SSet.opFunctor.map (a ≫ p) ≫ t.hom := by
      change (left.inv ≫ SSet.opFunctor.map a ≫ 𝟙 _) ≫ _ = _
      simp only [Functor.map_comp, Category.comp_id, Category.assoc]
    have hBot : j ≫ bot f = left.inv ≫ SSet.opFunctor.map (i ≫ f) ≫ t.hom := by
      change j ≫ (right.inv ≫ SSet.opFunctor.map f ≫ t.hom) = _
      rw [← Category.assoc, hArrow, Functor.map_comp]
      simp only [Category.assoc]
    have hEq : (top a ≫ (SSet.opFunctor.map p ≫ t.hom) = j ≫ bot f) ↔ a ≫ p = i ≫ f := by
      rw [hTop, hBot, cancel_epi, cancel_mono]
      exact ⟨ff.map_injective, congrArg SSet.opFunctor.map⟩
    exact ⟨fun sq ↦ ⟨hEq.1 sq.w⟩, fun sq ↦ ⟨hEq.2 sq.w⟩⟩
  constructor
  · intro h a f sq hf
    obtain ⟨lift⟩ := (h ((hSq a f).2 sq) ((hPred f).2 hf)).exists_lift
    obtain ⟨l, hl⟩ := diag.surjective lift.l
    exact CommSq.HasLift.mk' ⟨l, top.injective ((hLeft l).symm.trans
      ((congrArg (j ≫ ·) hl).trans lift.fac_left)), bot.injective ((hRight l).symm.trans
      ((congrArg (· ≫ _) hl).trans lift.fac_right))⟩
  · intro h a f sq hf
    obtain ⟨a, rfl⟩ := top.surjective a
    obtain ⟨f, rfl⟩ := bot.surjective f
    obtain ⟨lift⟩ := (h ((hSq a f).1 sq) ((hPred f).1 hf)).exists_lift
    exact CommSq.HasLift.mk' ⟨diag lift.l, (hLeft lift.l).trans (congrArg top lift.fac_left),
      (hRight lift.l).trans (congrArg bot lift.fac_right)⟩

private theorem initialDegenerate_op {S T : SSet.{u}} (n : ℕ)
    (f : (Δ[n + 1] : SSet.{u}) ⟶ S ⊗ T) :
    IsDegenerateEdge (stdSimplexInitialEdge n ≫ (stdSimplex.opIso ⦋n + 1⦌).inv ≫
      bifibrationOp f ≫ snd T.op S.op) ↔
    IsDegenerateEdge (stdSimplexFinalEdge n ≫ f ≫ fst S T) := by
  rw [bifibrationOp_snd, ← Category.assoc, initialEdge_op, Category.assoc,
    ← Functor.map_comp, ← Category.assoc, isDegenerateEdge_op_iff]

private theorem finalDegenerate_op {S T : SSet.{u}} (n : ℕ)
    (f : (Δ[n + 1] : SSet.{u}) ⟶ S ⊗ T) :
    IsDegenerateEdge (stdSimplexFinalEdge n ≫ (stdSimplex.opIso ⦋n + 1⦌).inv ≫
      bifibrationOp f ≫ fst T.op S.op) ↔
    IsDegenerateEdge (stdSimplexInitialEdge n ≫ f ≫ snd S T) := by
  rw [bifibrationOp_fst, ← Category.assoc, finalEdge_op, Category.assoc,
    ← Functor.map_comp, ← Category.assoc, isDegenerateEdge_op_iff]

private theorem opHornIsoAt (n : ℕ) (i k : Fin (n + 1)) (h : i.rev = k) :
    ∃ e : Arrow.mk (SSet.opFunctor.{u}.map (horn n i).ι) ≅ Arrow.mk (horn n k).ι,
      e.inv.right = (stdSimplex.opIso ⦋n⦌).inv := by
  subst k
  exact ⟨opHornIso n i, opHornIso_inv_right n i⟩

/-- HTT Remark 2.4.7.3. A map is a bifibration exactly when its opposite,
with the base factors swapped, is a bifibration. -/
theorem isBifibration_iff_bifibrationOp {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) :
    IsBifibration p ↔ IsBifibration (bifibrationOp p) := by
  have inner : InnerFibration p ↔ InnerFibration (bifibrationOp p) := by
    rw [innerFibration_iff, innerFibration_iff, innerFibrations_iff_op_innerFibrations p]
    exact innerFibrations.arrow_mk_iso_iff
      (Arrow.isoMk' _ _ (Iso.refl _) (bifibrationOpBaseIso S T) (by simp [bifibrationOp]))
  choose eFirst heFirst using fun n : ℕ ↦
    opHornIsoAt (n + 1) (Fin.last (n + 1)) 0 (Fin.rev_last _)
  choose eLast heLast using fun n : ℕ ↦
    opHornIsoAt (n + 1) 0 (Fin.last (n + 1)) (Fin.rev_zero _)
  have first (n : ℕ) := forall_hasLift_op_iff p (bifibrationOpBaseIso S T) (eFirst n)
    (fun f ↦ IsDegenerateEdge (stdSimplexFinalEdge n ≫ f ≫ fst S T))
    (fun f ↦ IsDegenerateEdge (stdSimplexInitialEdge n ≫ f ≫ snd T.op S.op))
    (fun f ↦ by simpa only [heFirst, Category.assoc, bifibrationOp] using
      initialDegenerate_op n f)
  have last (n : ℕ) := forall_hasLift_op_iff p (bifibrationOpBaseIso S T) (eLast n)
    (fun f ↦ IsDegenerateEdge (stdSimplexInitialEdge n ≫ f ≫ snd S T))
    (fun f ↦ IsDegenerateEdge (stdSimplexFinalEdge n ≫ f ≫ fst T.op S.op))
    (fun f ↦ by simpa only [heLast, Category.assoc, bifibrationOp] using
      finalDegenerate_op n f)
  constructor
  · rintro ⟨hp, hFirst, hLast⟩
    exact ⟨inner.1 hp, fun n _ _ sq hf ↦ (first n).2 (hLast n) sq hf,
      fun n _ _ sq hf ↦ (last n).2 (hFirst n) sq hf⟩
  · rintro ⟨hp, hFirst, hLast⟩
    exact ⟨inner.2 hp, fun n _ _ sq hf ↦ (last n).1 (hLast n) sq hf,
      fun n _ _ sq hf ↦ (first n).1 (hFirst n) sq hf⟩

end

end HigherToposTheory
