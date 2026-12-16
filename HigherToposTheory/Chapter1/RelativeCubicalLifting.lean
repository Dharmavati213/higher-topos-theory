module

public import HigherToposTheory.Chapter1.CubicalHomotopyExtension
public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences

/-!
# Relative cubical lifting along weak homotopy equivalences

An ordinary-space prerequisite for the geometric comparison in
[HTT Lemma 2.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).
Extend the bottom and sides, contract the extension and correct the top
by injectivity on homotopy classes. Surjectivity then solves a based
problem. Extension on a cube one dimension higher transports the solution
and its relative homotopy back to the prescribed boundary.

For the map to a point, the same argument only needs the homotopy group in
the boundary dimension to be trivial. This is the topological extension
step in [HTT Proposition 2.3.4.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=131).
-/

public section

open scoped Topology unitInterval

universe u v

namespace HigherToposTheory

variable {n : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

namespace RelativeCube

local notation "D" n:max => (Fin n → I)
local notation "B" n:max => (Cube.boundary (Fin n))

private theorem cons_cont {Z : Type*} [TopologicalSpace Z] {s : Z → I} {p : Z → D n}
    (hs : Continuous s) (hp : Continuous p) :
    Continuous (fun z => (Fin.cons (s z) (p z) : D (n + 1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hs
  | succ i => simp only [Fin.cons_succ]; exact (continuous_apply i).comp hp

private theorem tail_cont : Continuous (fun z : D (n + 1) => (Fin.tail z : D n)) :=
  continuous_pi fun i => continuous_apply i.succ

private theorem side {z : D n} (h : z ∈ B n) (s : I) :
    (Fin.cons s z : D (n + 1)) ∈ B (n + 1) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩

private theorem cases_boundary {z : D (n + 1)} (h : z ∈ B (n + 1)) :
    z 0 = 1 ∨ z 0 = 0 ∨ (Fin.tail z : D n) ∈ B n := by
  obtain ⟨i, hi⟩ := h
  cases i using Fin.cases with
  | zero => exact hi.elim (fun e => .inr (.inl e)) Or.inl
  | succ i => exact .inr (.inr ⟨i, hi⟩)

private theorem boundary_closed : IsClosed (B n) := by
  have e : B n = ⋃ i : Fin n, {t | t i = 0} ∪ {t | t i = 1} := by
    ext t
    simp [Cube.boundary]
  rw [e]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

/-- Replace the top of a moving box. On its rim the two prescriptions agree. -/
private theorem glue (g : C(I × D (n + 1), X)) (k : C(I × D n, X))
    (rim : ∀ s : I, ∀ z ∈ B n, k (s, z) = g (s, Fin.cons 1 z)) :
    ∃ h : C(I × ↥(B (n + 1)), X),
      (∀ s : I, ∀ z : B (n + 1), z.val 0 = 1 → h (s, z) = k (s, Fin.tail z.val)) ∧
      ∀ s : I, ∀ z : B (n + 1), z.val 0 = 0 ∨ Fin.tail z.val ∈ B n →
        h (s, z) = g (s, z.val) := by
  let T := I × ↥(B (n + 1))
  let top : Set T := {p | p.2.val 0 = 1}
  let box : Set T := {p | p.2.val 0 = 0} ∪ {p | Fin.tail p.2.val ∈ B n}
  let h : T → X := fun p => if p.2.val 0 = 1 then k (p.1, Fin.tail p.2.val)
    else g (p.1, p.2.val)
  have ht (p : T) (hp : p ∈ top) : h p = k (p.1, Fin.tail p.2.val) := ite_eq_left hp
  have hb (p : T) (hp : p ∈ box) : h p = g (p.1, p.2.val) := by
    unfold h
    split
    next he =>
      rcases hp with hp | hp
      · exact (zero_ne_one ((show p.2.val 0 = 0 from hp).symm.trans he)).elim
      · rw [rim _ _ hp, ← he, Fin.cons_self_tail]
    next => rfl
  refine ⟨⟨h, ?_⟩, fun s z => ht (s, z), fun s z => hb (s, z)⟩
  have hv : Continuous (fun p : T => p.2.val) := continuous_subtype_val.comp continuous_snd
  have h₀ := (continuous_apply 0).comp hv
  have ht' : IsClosed top := isClosed_eq h₀ continuous_const
  have hb' : IsClosed box := (isClosed_eq h₀ continuous_const).union
    (boundary_closed.preimage (tail_cont.comp hv))
  have cover : top ∪ box = Set.univ := Set.eq_univ_of_forall fun p => cases_boundary p.2.prop
  rw [← continuousOn_univ, ← cover, continuousOn_union_iff_of_isClosed ht' hb']
  exact ⟨(k.continuous.comp (continuous_fst.prodMk (tail_cont.comp hv))).continuousOn.congr ht,
    (g.continuous.comp (continuous_fst.prodMk hv)).continuousOn.congr hb⟩

/-- A relative homotopy persists when the two maps move together on the boundary. -/
private theorem move (p q : C(I × D n, Y))
    (same : ∀ s : I, ∀ z ∈ B n, p (s, z) = q (s, z))
    (h : (p.curry 0).HomotopicRel (q.curry 0) (B n)) :
    (p.curry 1).HomotopicRel (q.curry 1) (B n) := by
  obtain ⟨H⟩ := h
  let g : C(I × D (n + 1), Y) :=
    ⟨fun z => p (z.1, Fin.tail z.2), p.continuous.comp
      (continuous_fst.prodMk (tail_cont.comp continuous_snd))⟩
  obtain ⟨A, At, Ab⟩ := glue g q (by
    intro s z hz
    change q (s, z) = p (s, Fin.tail (Fin.cons 1 z : D (n + 1)))
    rw [Fin.tail_cons, same _ _ hz])
  let F : C(D (n + 1), Y) :=
    ⟨fun z => H (z 0, Fin.tail z), H.continuous.comp ((continuous_apply 0).prodMk tail_cont)⟩
  obtain ⟨G, _, Gi⟩ := cube_boundary_hep F A (by
    intro z
    change A (0, z) = H (z.val 0, Fin.tail z.val)
    rcases cases_boundary z.prop with ht | hb | hs
    · rw [At _ _ ht, ht]
      exact (H.apply_one _).symm
    · rw [Ab _ _ (.inl hb), hb]
      exact (H.apply_zero _).symm
    · rw [Ab _ _ (.inr hs)]
      exact (H.eq_fst _ hs).symm)
  have eq (t : I) (z : D n) (hz : (Fin.cons t z : D (n + 1)) ∈ B (n + 1))
      (hb : t = 0 ∨ z ∈ B n) : G (1, Fin.cons t z) = p (1, z) := by
    let w : B (n + 1) := ⟨Fin.cons t z, hz⟩
    refine (Gi 1 w).trans ((Ab 1 w (by simpa only [w, Fin.cons_zero, Fin.tail_cons]
      using hb)).trans ?_)
    change p (1, Fin.tail (Fin.cons t z : D (n + 1))) = _
    rw [Fin.tail_cons]
  refine ⟨{ toFun := fun x => G (1, Fin.cons x.1 x.2)
            continuous_toFun := G.continuous.comp
              (continuous_const.prodMk (cons_cont continuous_fst continuous_snd))
            map_zero_left := fun z => eq 0 z ⟨0, .inl (Fin.cons_zero ..)⟩ (.inl rfl)
            map_one_left := ?_
            prop' := fun t z hz => eq t z (side hz t) (.inr hz) }⟩
  intro z
  let w : B (n + 1) := ⟨Fin.cons 1 z, 0, .inr (Fin.cons_zero ..)⟩
  refine (Gi 1 w).trans ((At 1 w (by simp only [w, Fin.cons_zero])).trans ?_)
  change q (1, Fin.tail (Fin.cons 1 z : D (n + 1))) = q (1, z)
  rw [Fin.tail_cons]

variable {f : C(X, Y)}

private def Solves (f : C(X, Y)) (a : C(↥(B n), X)) (b : C(D n, Y)) : Prop :=
  ∃ c : C(D n, X), (∀ z : B n, c z = a z) ∧ (f.comp c).HomotopicRel b (B n)

/-- Move a square forward, then transport a solution in the opposite direction.
The two extensions used here take values in different spaces. -/
private theorem deform (a : C(↥(B n), X)) (b : C(D n, Y))
    (comm : ∀ z : B n, b z = f (a z)) (h : C(I × ↥(B n), X))
    (start : ∀ z, h (0, z) = a z)
    (solve : ∀ b' : C(D n, Y), (∀ z : B n, b' z = f (h (1, z))) →
      Solves f (h.curry 1) b') : Solves f a b := by
  obtain ⟨q, q₀, qi⟩ := cube_boundary_hep b (f.comp h) (fun z =>
    (congrArg f (start z)).trans (comm z).symm)
  obtain ⟨c, ci, hc⟩ := solve (q.curry 1) (qi 1)
  let r : C(I × ↥(B n), X) := ⟨fun p => h (σ p.1, p.2), by fun_prop⟩
  obtain ⟨p, p₀, pi⟩ := cube_boundary_hep c r (by
    intro z
    change h (σ 0, z) = c z
    rw [unitInterval.symm_zero]
    exact (ci z).symm)
  let q' : C(I × D n, Y) := ⟨fun x => q (σ x.1, x.2), by fun_prop⟩
  have same (s : I) (z : D n) (hz : z ∈ B n) : (f.comp p) (s, z) = q' (s, z) :=
    (congrArg f (pi s ⟨z, hz⟩)).trans (qi (σ s) ⟨z, hz⟩).symm
  have q'₀ : q'.curry 0 = q.curry 1 := by
    ext z
    change q (σ 0, z) = _
    rw [unitInterval.symm_zero]
    rfl
  have q'₁ : q'.curry 1 = b := by
    ext z
    change q (σ 1, z) = _
    rw [unitInterval.symm_one, q₀]
  have p₀' : (f.comp p).curry 0 = f.comp c := by
    ext z
    exact congrArg f (p₀ z)
  refine ⟨p.curry 1, fun z => (pi 1 z).trans ?_, ?_⟩
  · change h (σ 1, z) = _
    rw [unitInterval.symm_one, start]
  · rw [← q'₁]
    exact move _ _ same (by rw [p₀', q'₀]; exact hc)

private theorem based (hf : IsWeakHomotopyEquivalence f) (x : X) (b : C(D (n + 1), Y))
    (hb : ∀ z ∈ B (n + 1), b z = f x) :
    ∃ c : C(D (n + 1), X), (∀ z ∈ B (n + 1), c z = x) ∧
      (f.comp c).HomotopicRel b (B (n + 1)) := by
  let v : GenLoop (Fin (n + 1)) Y (f x) := ⟨b, hb⟩
  obtain ⟨⟨w⟩, hw⟩ := (hf.2 x n).surjective ⟦v⟧
  change (⟦postcomposeGenLoop f w⟧ : π_ (n + 1) Y (f x)) = ⟦v⟧ at hw
  exact ⟨w.val, w.property, Quotient.exact hw⟩

private theorem reflect (hf : IsWeakHomotopyEquivalence f) (x : X) (a : C(D n, X))
    (ha : ∀ z ∈ B n, a z = x)
    (h : (f.comp a).HomotopicRel (ContinuousMap.const _ (f x)) (B n)) :
    a.HomotopicRel (ContinuousMap.const _ x) (B n) := by
  let v : GenLoop (Fin n) X x := ⟨a, ha⟩
  suffices (⟦v⟧ : π_ n X x) = ⟦GenLoop.const⟧ from Quotient.exact this
  have e : (⟦postcomposeGenLoop f v⟧ : π_ n Y (f x)) = ⟦GenLoop.const⟧ := Quotient.sound h
  cases n with
  | succ n => exact (hf.2 x n).injective e
  | zero =>
    apply HomotopyGroup.pi0EquivZerothHomotopy.injective
    apply hf.1.injective
    exact congrArg HomotopyGroup.pi0EquivZerothHomotopy e

private theorem bottom (z : D n) : (Fin.cons 0 z : D (n + 1)) ∈ B (n + 1) :=
  ⟨0, .inl (Fin.cons_zero ..)⟩

private theorem top (z : D n) : (Fin.cons 1 z : D (n + 1)) ∈ B (n + 1) :=
  ⟨0, .inr (Fin.cons_zero ..)⟩

private theorem normalized (x : X)
    (a : C(↥(B (n + 1)), X)) (b : C(D (n + 1), Y))
    (comm : ∀ z : B (n + 1), b z = f (a z))
    (box : ∀ z : B (n + 1), z.val 0 = 0 ∨ Fin.tail z.val ∈ B n → a z = x)
    (reflectNull : ∀ (v : C(D n, X)), (∀ z ∈ B n, v z = x) →
      (f.comp v).HomotopicRel (ContinuousMap.const _ (f x)) (B n) →
      v.HomotopicRel (ContinuousMap.const _ x) (B n))
    (liftBased : ∀ (b' : C(D (n + 1), Y)), (∀ z ∈ B (n + 1), b' z = f x) →
      ∃ c : C(D (n + 1), X), (∀ z ∈ B (n + 1), c z = x) ∧
        (f.comp c).HomotopicRel b' (B (n + 1))) :
    Solves f a b := by
  let v : C(D n, X) := ⟨fun z => a ⟨Fin.cons 1 z, top z⟩,
    a.continuous.comp ((cons_cont continuous_const continuous_id).subtype_mk _)⟩
  have hv (z : D n) (hz : z ∈ B n) : v z = x :=
    box ⟨_, top z⟩ (.inr (by simpa only [Fin.tail_cons] using hz))
  have hb (z : B (n + 1)) (hz : z.val 0 = 0 ∨ Fin.tail z.val ∈ B n) : b z = f x :=
    (comm z).trans (congrArg f (box z hz))
  have null : (ContinuousMap.const _ (f x)).HomotopicRel (f.comp v) (B n) := by
    refine ⟨{ toFun := fun p => b (Fin.cons p.1 p.2)
              continuous_toFun := b.continuous.comp (cons_cont continuous_fst continuous_snd)
              map_zero_left := fun z => hb ⟨_, bottom z⟩ (.inl (by simp))
              map_one_left := fun z => comm ⟨_, top z⟩
              prop' := fun s z hz => hb ⟨_, side hz s⟩ (.inr (by simpa using hz)) }⟩
  obtain ⟨K⟩ := reflectNull v hv null.symm
  obtain ⟨A, At, Ab⟩ := glue (ContinuousMap.const _ x) K.toContinuousMap
    (fun s z hz => (K.eq_fst s hz).trans (hv z hz))
  have start (z : B (n + 1)) : A (0, z) = a z := by
    rcases cases_boundary z.prop with ht | hb'
    · refine (At 0 z ht).trans ((K.apply_zero _).trans (congrArg a (Subtype.ext ?_)))
      change (Fin.cons 1 (Fin.tail z.val) : D (n + 1)) = z.val
      rw [← ht, Fin.cons_self_tail]
    · exact (Ab 0 z hb').trans (box z hb').symm
  have finish (z : B (n + 1)) : A (1, z) = x := by
    rcases cases_boundary z.prop with ht | hb'
    · exact (At 1 z ht).trans (K.apply_one _)
    · exact Ab 1 z hb'
  refine deform a b comm A start ?_
  intro b' hb'
  obtain ⟨c, ci, hc⟩ := liftBased b' (fun z hz =>
    (hb' ⟨z, hz⟩).trans (congrArg f (finish ⟨z, hz⟩)))
  exact ⟨c, fun z => (ci z z.prop).trans (finish z).symm, hc⟩

/-- Contract an extension of the bottom and sides. HEP on the top disk
makes the resulting deformation continuous on the whole boundary. -/
private theorem normalize (a : C(↥(B (n + 1)), X)) :
    ∃ (A : C(I × ↥(B (n + 1)), X)) (x : X), (∀ z, A (0, z) = a z) ∧
      ∀ z : B (n + 1), z.val 0 = 0 ∨ Fin.tail z.val ∈ B n → A (1, z) = x := by
  let d : C(D n, X) := ⟨fun z => a ⟨Fin.cons 0 z, bottom z⟩,
    a.continuous.comp ((cons_cont continuous_const continuous_id).subtype_mk _)⟩
  let h : C(I × ↥(B n), X) := ⟨fun p => a ⟨Fin.cons p.1 p.2.val, side p.2.prop p.1⟩,
    a.continuous.comp ((cons_cont continuous_fst
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  obtain ⟨E, E₀, Ei⟩ := cube_boundary_hep d h (fun _ => rfl)
  have shrink (i : Fin (n + 1)) : Continuous (fun p : I × D (n + 1) => σ p.1 * p.2 i) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : I × D (n + 1) => (σ p.1 : ℝ) * (p.2 i : ℝ))
    fun_prop
  let g : C(I × D (n + 1), X) :=
    ⟨fun p => E (σ p.1 * p.2 0, fun i => σ p.1 * p.2 i.succ),
      E.continuous.comp ((shrink 0).prodMk (continuous_pi fun i => shrink i.succ))⟩
  have g₀ (z : D (n + 1)) : g (0, z) = E (z 0, Fin.tail z) := by
    change E (σ 0 * z 0, fun i => σ 0 * z i.succ) = _
    simp only [unitInterval.symm_zero, one_mul]
    rfl
  have box (z : B (n + 1)) (hz : z.val 0 = 0 ∨ Fin.tail z.val ∈ B n) :
      g (0, z.val) = a z := by
    rw [g₀]
    rcases hz with hz | hz
    · rw [hz, E₀]
      refine congrArg a (Subtype.ext ?_)
      change (Fin.cons 0 (Fin.tail z.val) : D (n + 1)) = z.val
      rw [← hz, Fin.cons_self_tail]
    · exact (Ei _ ⟨_, hz⟩).trans (congrArg a (Subtype.ext (Fin.cons_self_tail z.val)))
  let v : C(D n, X) := ⟨fun z => a ⟨Fin.cons 1 z, top z⟩,
    a.continuous.comp ((cons_cont continuous_const continuous_id).subtype_mk _)⟩
  let r : C(I × ↥(B n), X) := ⟨fun p => g (p.1, Fin.cons 1 p.2.val),
    g.continuous.comp (continuous_fst.prodMk
      (cons_cont continuous_const (continuous_subtype_val.comp continuous_snd)))⟩
  obtain ⟨k, k₀, ki⟩ := cube_boundary_hep v r (fun z =>
    box ⟨_, top z⟩ (.inr (by simpa only [Fin.tail_cons] using z.prop)))
  obtain ⟨A, At, Ab⟩ := glue g k (fun s z hz => ki s ⟨z, hz⟩)
  refine ⟨A, E (0, fun _ => 0), ?_, ?_⟩
  · intro z
    rcases cases_boundary z.prop with ht | hb
    · refine (At 0 z ht).trans ((k₀ _).trans (congrArg a (Subtype.ext ?_)))
      change (Fin.cons 1 (Fin.tail z.val) : D (n + 1)) = z.val
      rw [← ht, Fin.cons_self_tail]
    · exact (Ab 0 z hb).trans (box z hb)
  · intro z hz
    rw [Ab 1 z hz]
    simp [g]

private theorem point (hf : IsWeakHomotopyEquivalence f) (a : C(↥(B 0), X))
    (b : C(D 0, Y)) : Solves f a b := by
  let z : D 0 := Fin.elim0
  obtain ⟨⟨x⟩, hx⟩ := hf.1.surjective (.mk (b z))
  have joined : Joined (f x) (b z) := Quotient.exact hx
  obtain ⟨p⟩ := joined
  refine ⟨ContinuousMap.const _ x, ?_, ?_⟩
  · rintro ⟨_, i, _⟩
    exact i.elim0
  · refine ⟨{ toFun := fun w => p w.1
              continuous_toFun := p.continuous.comp continuous_fst
              map_zero_left := fun _ => p.source
              map_one_left := fun w => p.target.trans (congrArg b (Subsingleton.elim z w))
              prop' := ?_ }⟩
    rintro _ _ ⟨i, _⟩
    exact i.elim0

end RelativeCube

open RelativeCube in
/-- A weak homotopy equivalence of ordinary spaces lifts every finite cube
up to homotopy relative to the entire prescribed boundary. In dimension
zero there is no boundary and the conclusion gives a path to the given point. -/
theorem IsWeakHomotopyEquivalence.lift_cube {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f)
    (a : C(↥(Cube.boundary (Fin n)), X)) (b : C(Fin n → I, Y))
    (comm : ∀ z : Cube.boundary (Fin n), b z = f (a z)) :
    ∃ c : C(Fin n → I, X), (∀ z : Cube.boundary (Fin n), c z = a z) ∧
      (f.comp c).HomotopicRel b (Cube.boundary (Fin n)) := by
  cases n with
  | zero => exact point hf a b
  | succ n =>
    obtain ⟨A, x, start, finish⟩ := normalize a
    exact deform a b comm A start (fun b' hb' =>
      normalized x (A.curry 1) b' hb' finish (reflect hf x) (based hf x))

open RelativeCube in
/-- When the homotopy group in degree `n` is trivial at every basepoint, every
continuous map from the boundary of the `(n + 1)`-cube extends over the cube.
For `n = 0` the hypothesis is the subsingleton condition on path components. -/
theorem exists_cube_extension_of_subsingleton_homotopyGroup
    (h : ∀ x : X, Subsingleton (π_ n X x))
    (a : C(↥(Cube.boundary (Fin (n + 1))), X)) :
    ∃ c : C(Fin (n + 1) → I, X), ∀ z : Cube.boundary (Fin (n + 1)), c z = a z := by
  let f : C(X, Unit) := ContinuousMap.const _ ()
  let b : C(Fin (n + 1) → I, Unit) := ContinuousMap.const _ ()
  obtain ⟨A, x, start, finish⟩ := normalize a
  obtain ⟨c, hc, -⟩ := deform (f := f) a b (fun _ => rfl) A start (fun b' hb' => by
    refine normalized x (A.curry 1) b' hb' finish ?_ ?_
    · intro v hv _
      let w : GenLoop (Fin n) X x := ⟨v, hv⟩
      exact Quotient.exact ((h x).allEq (⟦w⟧ : π_ n X x) ⟦GenLoop.const⟧)
    · intro b'' _
      let c := ContinuousMap.const (Fin (n + 1) → I) x
      have hcomp : f.comp c = b'' := ContinuousMap.ext fun _ => Subsingleton.elim _ _
      refine ⟨c, fun _ _ => rfl, ?_⟩
      rw [hcomp]
      exact ContinuousMap.HomotopicRel.refl _)
  exact ⟨c, hc⟩

end HigherToposTheory
