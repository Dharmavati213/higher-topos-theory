module

public import HigherToposTheory.Chapter1.HomotopyPushout

/-!
# Homotopy pullbacks in model categories

[HTT Remark A.2.4.5, p. 816](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=834)
dualizes the preceding definition and criterion for homotopy pushouts. The
comparison starts at the original cone point and uses the two original legs.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite

namespace HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]
variable {P X B Y : C} {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}

private theorem isCofibrant_op_iff_isFibrant (T : C) : IsCofibrant (op T) ↔ IsFibrant T :=
  (isCofibrant_iff_of_isInitial (terminal.from T).op terminalIsTerminal.op).trans
    (cofibration_op_iff (terminal.from T))

/-- A map of cospans by weak equivalences into a cospan with fibrant base and
two fibration legs. -/
structure FibrantCospanResolution (p : X ⟶ Y) (q : B ⟶ Y) where
  base : C
  left : C
  right : C
  f : left ⟶ base
  g : right ⟶ base
  k : Y ⟶ base
  i : X ⟶ left
  j : B ⟶ right
  i_f : i ≫ f = p ≫ k
  j_g : j ≫ g = q ≫ k
  fibrant_base : IsFibrant base
  fibration_f : Fibration f
  fibration_g : Fibration g
  weakEquivalence_k : WeakEquivalence k
  weakEquivalence_i : WeakEquivalence i
  weakEquivalence_j : WeakEquivalence j

namespace FibrantCospanResolution

private abbrev toOpposite (R : FibrantCospanResolution p q) :
    CofibrantSpanResolution q.op p.op where
  apex := op R.base
  left := op R.right
  right := op R.left
  i := R.g.op
  j := R.f.op
  π := R.k.op
  π₀ := R.j.op
  π₁ := R.i.op
  i_π₀ := by rw [← op_comp, R.j_g, op_comp]
  j_π₁ := by rw [← op_comp, R.i_f, op_comp]
  cofibrant_apex := (isCofibrant_op_iff_isFibrant _).2 R.fibrant_base
  cofibration_i := (cofibration_op_iff _).2 R.fibration_g
  cofibration_j := (cofibration_op_iff _).2 R.fibration_f
  weakEquivalence_π := (weakEquivalences_op_iff _).2 R.weakEquivalence_k
  weakEquivalence_π₀ := (weakEquivalences_op_iff _).2 R.weakEquivalence_j
  weakEquivalence_π₁ := (weakEquivalences_op_iff _).2 R.weakEquivalence_i

/-- Resolve the base and factor the two resulting maps into trivial cofibrations
followed by fibrations. -/
noncomputable def ofCospan (p : X ⟶ Y) (q : B ⟶ Y) : FibrantCospanResolution p q :=
  let R := CofibrantSpanResolution.ofSpan q.op p.op
  { base := unop R.apex
    left := unop R.right
    right := unop R.left
    f := R.j.unop
    g := R.i.unop
    k := R.π.unop
    i := R.π₁.unop
    j := R.π₀.unop
    i_f := congrArg Quiver.Hom.unop R.j_π₁
    j_g := congrArg Quiver.Hom.unop R.i_π₀
    fibrant_base := (isCofibrant_op_iff_isFibrant _).1 R.cofibrant_apex
    fibration_f := (cofibration_op_iff _).1 R.cofibration_j
    fibration_g := (cofibration_op_iff _).1 R.cofibration_i
    weakEquivalence_k := (weakEquivalences_op_iff _).1 R.weakEquivalence_π
    weakEquivalence_i := (weakEquivalences_op_iff _).1 R.weakEquivalence_π₁
    weakEquivalence_j := (weakEquivalences_op_iff _).1 R.weakEquivalence_π₀ }

/-- The gap from the original square to the strict pullback of the resolution. -/
noncomputable def comparison (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    P ⟶ pullback R.f R.g :=
  pullback.lift (a ≫ R.i) (b ≫ R.j) (by
    rw [Category.assoc, Category.assoc, R.i_f, R.j_g, sq.w_assoc])

@[reassoc (attr := simp)]
theorem comparison_fst (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    R.comparison sq ≫ pullback.fst R.f R.g = a ≫ R.i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    R.comparison sq ≫ pullback.snd R.f R.g = b ≫ R.j :=
  pullback.lift_snd _ _ _

private theorem weakEquivalence_comparison_op_iff
    (R : FibrantCospanResolution p q) (sq : CommSq a b p q) :
    WeakEquivalence (R.toOpposite.comparison sq.op) ↔ WeakEquivalence (R.comparison sq) := by
  let s := (IsPullback.of_hasPullback R.f R.g).op
  have h : R.toOpposite.comparison sq.op = s.isoPushout.inv ≫ (R.comparison sq).op := by
    apply pushout.hom_ext
    · rw [CofibrantSpanResolution.inl_comparison, ← Category.assoc, s.inl_isoPushout_inv]
      exact Quiver.Hom.unop_inj (R.comparison_snd sq).symm
    · rw [CofibrantSpanResolution.inr_comparison, ← Category.assoc, s.inr_isoPushout_inv]
      exact Quiver.Hom.unop_inj (R.comparison_fst sq).symm
  rw [h, weakEquivalence_precomp_iff]
  exact weakEquivalences_op_iff _

end FibrantCospanResolution

/-- A homotopy pullback is a homotopy pushout of the opposite square. -/
def IsHomotopyPullback (sq : CommSq a b p q) : Prop :=
  IsHomotopyPushout sq.op

/-- Any one fibrant cospan resolution computes the homotopy pullback condition. -/
theorem isHomotopyPullback_iff (sq : CommSq a b p q) (R : FibrantCospanResolution p q) :
    IsHomotopyPullback sq ↔ WeakEquivalence (R.comparison sq) :=
  (isHomotopyPushout_iff sq.op R.toOpposite).trans (R.weakEquivalence_comparison_op_iff sq)

/-- The homotopy pullback condition holds exactly when every fibrant resolution
gives a weak equivalence from the original cone point. -/
theorem isHomotopyPullback_iff_forall (sq : CommSq a b p q) :
    IsHomotopyPullback sq ↔ ∀ R : FibrantCospanResolution p q, WeakEquivalence (R.comparison sq) :=
  ⟨fun h R ↦ (isHomotopyPullback_iff sq R).1 h,
    fun h ↦ (isHomotopyPullback_iff sq _).2 (h (FibrantCospanResolution.ofCospan p q))⟩

/-- **HTT Remark A.2.4.5.** A pullback along the first leg `p` is a homotopy
pullback if the base and the other endpoint are fibrant or the model category
is right proper. -/
theorem isHomotopyPullback_of_isPullback (sq : IsPullback a b p q) [Fibration p]
    (h : (IsFibrant Y ∧ IsFibrant B) ∨ IsRightProper C) :
    IsHomotopyPullback sq.toCommSq := by
  let : Cofibration p.op := (cofibration_op_iff p).2 inferInstance
  exact isHomotopyPushout_of_isPushout sq.op
    (h.imp (fun ⟨hY, hB⟩ ↦
      ⟨(isCofibrant_op_iff_isFibrant Y).2 hY, (isCofibrant_op_iff_isFibrant B).2 hB⟩)
      ((isLeftProper_op_iff C).2))

end HigherToposTheory
