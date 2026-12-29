module
public import HigherToposTheory.Chapter7.WallSkeletonAttachment
public import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
import all HigherToposTheory.Chapter1.FiniteCWSimplicialModels
import all HigherToposTheory.Chapter5.ConnectedWallFiniteStageInduction
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Homotopy dimension and CW dimension in dimension at least three

[HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736),
printed p. 718, refers to Wall for the implication (2) to (3). Following
[Yonoha’s argument](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3586#issuecomment-8027980770),
we give the actual stabilized disk attachment its CW filtration and assemble
the models on all connected components. No assertion is made in dimension two.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open TopCat.RelativeCWComplex
open scoped Simplicial

universe u

namespace HigherToposTheory.WallSkeleton

noncomputable section

private def emptyStep (L : TopCat.{u}) (k : ℕ) :
    AttachCells.{u} (basicCell k) (𝟙 L) where
  ι := PEmpty.{u+1}
  π := fun _ ↦ ()
  cofan₁ := Cofan.mk (⊥_ _) (fun j ↦ j.elim)
  cofan₂ := Cofan.mk (⊥_ _) (fun j ↦ j.elim)
  isColimit₁ := (isColimitEquivIsInitialOfIsEmpty _ _).symm initialIsInitial
  isColimit₂ := (isColimitEquivIsInitialOfIsEmpty _ _).symm initialIsInitial
  m := 𝟙 _
  hm j := j.elim
  g₁ := initial.to L
  g₂ := initial.to L
  isPushout := IsPushout.id_vert _


private def colimitOfTailIso {F : ℕ ⥤ TopCat.{u}} (c : Cocone F) (N : ℕ)
    (h : ∀ k ≥ N, IsIso (c.ι.app k)) : IsColimit c := by
  have := h N le_rfl
  refine { desc := fun s ↦ inv (c.ι.app N) ≫ s.ι.app N
           fac := ?_
           uniq := ?_ }
  · intro s j
    rcases le_total j N with hj | hj
    · rw [← c.w (homOfLE hj), Category.assoc, IsIso.hom_inv_id_assoc, s.w]
    · have := h j hj
      have : IsIso (F.map (homOfLE hj) ≫ c.ι.app j) := by rw [c.w]; infer_instance
      have hm : IsIso (F.map (homOfLE hj)) :=
        IsIso.of_isIso_comp_right _ (c.ι.app j)
      apply (cancel_epi (F.map (homOfLE hj))).1
      rw [← Category.assoc, c.w, IsIso.hom_inv_id_assoc, s.w]
  · intro s f hf
    rw [← hf N, IsIso.inv_hom_id_assoc]

/-- Append a simultaneous attachment of `n`-cells to the realization of a
simplicial set with cells strictly below `n`. The filtration stays constant
after the attachment. -/
theorem boundedAttachment {n : ℕ} (A : SSet.{u}) [A.HasDimensionLT n]
    {L : TopCat.{u}} {i : toTop.obj A ⟶ L} (a : AttachCells.{u} (basicCell n) i) :
    ∃ c : TopCat.CWComplex L, ∀ e : c.Cells, e.j ≤ n := by
  let c := realizationCW A
  have hn : IsIso (c.incl.app n) := by
    apply FiniteCWSimplicialModels.isIso_incl_of_eventually_isEmpty
    intro k hk
    refine ⟨fun x ↦ ?_⟩
    let e : c.Cells := ⟨k, not_isMax k, x⟩
    let s := realizationCWCellsEquiv A e
    have hs := A.dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ n
    exact hk.not_gt ((realizationCWCellsEquiv_dim A e) ▸ hs : e.j < n)
  let T (k : ℕ) : Over L :=
    if k ≤ n then Over.mk (c.incl.app k ≫ i) else Over.mk (𝟙 L)
  have step (k : ℕ) : ∃ f : T k ⟶ T (k + 1),
      ∃ b : AttachCells.{u} (basicCell k) f.left, n < k → IsEmpty b.ι := by
    dsimp only [T]
    rcases lt_trichotomy k n with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_left (by omega : k + 1 ≤ n)]
      refine ⟨Over.homMk (c.F.map (homOfLE (Nat.le_succ k))) ?_,
        c.attachCells k (not_isMax k), fun hk ↦ (h.not_gt hk).elim⟩
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ i) ((c.incl.naturality (homOfLE (Nat.le_succ k))).trans
          (Category.comp_id _)))
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ k + 1 ≤ k)]
      refine ⟨Over.homMk (c.incl.app k ≫ i) (Category.comp_id _),
        a.ofArrowIso (Arrow.isoMk (asIso (c.incl.app k)).symm (Iso.refl _) ?_),
        fun hk ↦ (lt_irrefl k hk).elim⟩
      simp
    · rw [ite_eq_right h.not_ge, ite_eq_right (by omega : ¬ k + 1 ≤ n)]
      exact ⟨𝟙 _, emptyStep L k, fun _ ↦ inferInstanceAs (IsEmpty PEmpty.{u+1})⟩
  choose f b hb using step
  let F := Functor.ofSequence (X := fun k ↦ (T k).left) (fun k ↦ (f k).left)
  let t : Cocone F :=
    { pt := L
      ι := NatTrans.ofSequence (fun k ↦ (T k).hom) (fun k ↦ by
        refine Eq.trans ?_ (Category.comp_id (T k).hom).symm
        exact (congrArg (· ≫ (T (k + 1)).hom)
          (Functor.ofSequence_map_homOfLE_succ (X := fun j ↦ (T j).left)
            (fun j ↦ (f j).left) k)).trans (Over.w (f k))) }
  have hT (k : ℕ) (hk : n + 1 ≤ k) : IsIso (t.ι.app k) := by
    change IsIso (T k).hom
    dsimp only [T]
    rw [ite_eq_right (by omega : ¬ k ≤ n)]
    exact inferInstanceAs (IsIso (𝟙 L))
  have hstep (k : ℕ) : ∃ d : AttachCells.{u} (basicCell k)
      (F.map (homOfLE (Nat.le_succ k))), n < k → IsEmpty d.ι := by
    rw [show F.map (homOfLE (Nat.le_succ k)) = (f k).left from
      Functor.ofSequence_map_homOfLE_succ (X := fun j ↦ (T j).left) (fun j ↦ (f j).left) k]
    exact ⟨b k, hb k⟩
  choose d hd using hstep
  have h0 : (T 0).left = c.F.obj 0 := by simp [T]
  let C : TopCat.CWComplex L :=
    { F := F
      isoBot := eqToIso h0 ≪≫ c.isoBot
      incl := t.ι
      isColimit := colimitOfTailIso t (n + 1) hT
      fac := initialIsInitial.hom_ext _ _
      attachCells := fun k _ ↦ d k }
  exact ⟨C, fun e ↦ le_of_not_gt fun hk ↦ (hd e.j hk).false e.k⟩

end

end HigherToposTheory.WallSkeleton

namespace HigherToposTheory

/-- **HTT Example 7.2.1.4, (2) implies (3) for `n ≥ 3`.** A homotopy
retract of a CW complex of dimension at most `n` has the homotopy type of
a CW complex of dimension at most `n`. -/
theorem isHomotopyEquivToCWComplex_of_isHomotopyRetractOfCWComplex_of_three_le
    (X : KanCat.{u}) {n : ℕ} (hn : 3 ≤ n)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n) :
    IsHomotopyEquivToCWComplex (toTop.obj X.obj) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine isHomotopyEquivToCWComplex_toTop_of_forall_component X.obj _ fun c ↦ ?_
  let : (kanComponent X c).obj.IsConnected := ConnectedWallInduction.isConnected_kanComponent X c
  obtain ⟨A, hA, L, i, ⟨a⟩, ⟨e⟩⟩ :=
    WallSkeleton.existsAttachment (kanComponent X c) m (by omega)
      ((isHomotopyRetractOfCWComplex_toTop_iff_forall_component X.obj _).mp h c)
  obtain ⟨cw, hcw⟩ := WallSkeleton.boundedAttachment A a
  exact ⟨L, cw, fun s ↦ WithBot.coe_le_coe.mpr (hcw s), ⟨e.symm⟩⟩

/-- **HTT Example 7.2.1.4, (1) iff (3) for `n ≥ 3`.** The slice of
spaces over `X` has homotopy dimension at most `n` exactly when the
realization of `X` is homotopy equivalent to a CW complex of dimension at most `n`. -/
theorem hasHomotopyDimensionLE_slice_spaces_iff_isHomotopyEquivToCWComplex_of_three_le
    (X : KanCat.{u}) {n : ℕ} (hn : 3 ≤ n) :
    HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id (spaces.ofKan X))) n ↔
    IsHomotopyEquivToCWComplex (toTop.obj X.obj) n :=
  ⟨fun h ↦ isHomotopyEquivToCWComplex_of_isHomotopyRetractOfCWComplex_of_three_le X hn
    ((hasHomotopyDimensionLE_slice_spaces_iff X n).mp h),
   fun h ↦ hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex X (n := (n : WithBot ℕ)) h⟩

end HigherToposTheory
