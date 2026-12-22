module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.WeakContractibility

import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins

/-!
# The boundary omitting a distinguished point of an alternating join

[HTT Lemma A.2.9.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=857)
(April 2017, printed p. 839).
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.IteratedJoin

universe u

/-- The left-associated alternating join `Δ[0] ⋆ A₁ ⋆ Δ[0] ⋆ ⋯ ⋆ Aₙ ⋆ Δ[0]`. -/
@[expose]
noncomputable def shape (n : ℕ) (A : Fin n → SSet.{u}) : SSet.{u} :=
  match n, A with
  | .zero, _ => Δ[0]
  | .succ n, A => simplicialJoin (simplicialJoin (shape n (Fin.init A)) (A (Fin.last n))) Δ[0]

private noncomputable abbrev emptySSet : SSet.{u} := ⊥_ SSet.{u}

private theorem mono_initial_to (X : SSet.{u}) : Mono (initial.to X) := by
  exact inferInstance

private noncomputable def extendBoundary {X A : SSet.{u}} (K : X.Subcomplex) :
    (simplicialJoin (simplicialJoin X A) (Δ[0] : SSet.{u})).Subcomplex :=
  SSet.Subcomplex.range (simplicialJoinBifunctor.map
    (simplicialJoinBifunctor.map (K.ι ×ₘ 𝟙 A) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ⊔
  SSet.Subcomplex.range (simplicialJoinBifunctor.map
    (𝟙 (simplicialJoin X A) ×ₘ initial.to (Δ[0] : SSet.{u})))

/-- The subcomplex obtained by omitting at least one of the displayed point factors. -/
noncomputable def boundary (n : ℕ) (A : Fin n → SSet.{u}) : (shape n A).Subcomplex :=
  match n, A with
  | .zero, _ => ⊥
  | .succ n, A => extendBoundary (A := A (Fin.last n)) (boundary n (Fin.init A))

/-- The actual joined map from the empty factor is the corresponding coprojection
after the join unit isomorphism. -/
private theorem joinMap_initial_right (X Y : SSet.{u}) :
    (simplicialJoinRightUnitIso (E := emptySSet.{u}) initialIsInitial X).hom ≫
      simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y) = simplicialJoinInl X Y := by
  simp [simplicialJoinInl_naturality]

private theorem innerAnodyneExtensions_extendBoundary_ι {X A : SSet.{u}}
    (K : X.Subcomplex) (hA : IsWeaklyContractible A) :
    SSet.innerAnodyneExtensions (extendBoundary (A := A) K).ι := by
  let k := simplicialJoinBifunctor.map (K.ι ×ₘ 𝟙 A)
  let j := initial.to (Δ[0] : SSet.{u})
  let : Mono k := simplicialJoin_map_mono K.ι (𝟙 A)
  let : Mono j := mono_initial_to _
  have po := simplicialJoin_isPushout k j (Q := extendBoundary (A := A) K) rfl
  exact innerAnodyneExtensions_of_isPushout_rightAnodyne_join k
    (isRightAnodyne_simplicialJoin_map_of_weaklyContractible K.ι hA) j po.flip
    (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)

/-- HTT Lemma A.2.9.18 for any nonempty finite ordered list of weakly contractible middle
factors and the actual subcomplex inclusion in their alternating join. -/
theorem isCategoricalEquivalence_boundary_ι (n : ℕ) (A : Fin (n + 1) → SSet.{u})
    (hA : ∀ i, IsWeaklyContractible (A i)) :
    SimplicialMap.IsCategoricalEquivalence (boundary (n + 1) A).ι :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions_extendBoundary_ι (boundary n (Fin.init A)) (hA (Fin.last n)))

section Vertices

open DiagramDecomposition
open DiagramDecompositionRetraction.Assembly (Shape)
open AugmentedSimplexCategory (inl' inr')

private noncomputable def splice {X Y : SSet.{u}} {p q : ℕ}
    (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y) :
    (Δ[p + q + 1] : SSet.{u}) ⟶ simplicialJoin X Y :=
  (simplicialJoinStdIso p q).inv ≫ simplicialJoinBifunctor.map (x ×ₘ y)

private theorem splice_inl {X Y : SSet.{u}} {p q : ℕ}
    (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y) :
    stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ splice x y = x ≫ simplicialJoinInl X Y := by
  rw [splice, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInl_naturality]

private theorem splice_inr {X Y : SSet.{u}} {p q : ℕ}
    (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y) :
    stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ splice x y = y ≫ simplicialJoinInr X Y := by
  rw [splice, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInr_naturality]

private theorem simplex_join_cases {X Y : SSet.{u}}
    (P : ∀ n, ((Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y) → Prop)
    (hl : ∀ n (x : (Δ[n] : SSet.{u}) ⟶ X), P n (x ≫ simplicialJoinInl X Y))
    (hr : ∀ n (y : (Δ[n] : SSet.{u}) ⟶ Y), P n (y ≫ simplicialJoinInr X Y))
    (hm : ∀ p q (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y),
      P (p + q + 1) (splice x y))
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y) : P n σ := by
  let e := concreteJoinIso X Y
  generalize hx : SSet.yonedaEquiv (σ ≫ e.hom) = z
  obtain ⟨s, hs, z⟩ := z
  cases s with
  | leftOnly p =>
    simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs
    obtain rfl : n = p := by omega
    have eq : σ = SSet.yonedaEquiv.symm z ≫ simplicialJoinInl X Y := by
      apply (cancel_mono e.hom).1
      apply SSet.yonedaEquiv.injective
      rw [hx, Category.assoc]
      change _ = SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm z ≫ simplicialJoinInl X Y ≫ concreteJoinComparison X Y)
      rw [simplicialJoinInl_concreteJoinComparison]
      erw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      rfl
    rw [eq]
    exact hl _ _
  | rightOnly q =>
    simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs
    obtain rfl : n = q := by omega
    have eq : σ = SSet.yonedaEquiv.symm z ≫ simplicialJoinInr X Y := by
      apply (cancel_mono e.hom).1
      apply SSet.yonedaEquiv.injective
      rw [hx, Category.assoc]
      change _ = SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm z ≫ simplicialJoinInr X Y ≫ concreteJoinComparison X Y)
      rw [simplicialJoinInr_concreteJoinComparison]
      erw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      rfl
    rw [eq]
    exact hr _ _
  | mixed p q =>
    simp only [Shape.total, Shape.frontCount, Shape.backCount] at hs
    obtain rfl : n = p + q + 1 := by omega
    let a := SSet.yonedaEquiv.symm z.1
    let b := SSet.yonedaEquiv.symm z.2
    have h := uniqueMixedSimplices_concreteJoin (L := X) (Y := Y) a b
    have eq : σ = splice a b := by
      apply (cancel_mono e.hom).1
      refine h.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, hx, SSet.yonedaEquiv_comp]
        erw [show SSet.yonedaEquiv a = z.1 from Equiv.apply_symm_apply _ _]
        exact app_mixed_restrict_inl (𝟙 (concreteJoin X Y)) z.1 z.2 hs
      · apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, hx, SSet.yonedaEquiv_comp]
        erw [show SSet.yonedaEquiv b = z.2 from Equiv.apply_symm_apply _ _]
        exact app_mixed_restrict_inr (𝟙 (concreteJoin X Y)) z.1 z.2 hs
      · change stdSimplex.map _ ≫ splice a b ≫ concreteJoinComparison X Y = _
        rw [← Category.assoc, splice_inl, Category.assoc,
          simplicialJoinInl_concreteJoinComparison]
      · change stdSimplex.map _ ≫ splice a b ≫ concreteJoinComparison X Y = _
        rw [← Category.assoc, splice_inr, Category.assoc,
          simplicialJoinInr_concreteJoinComparison]
    rw [eq]
    exact hm _ _ _ _

/-- None of the vertex restrictions of the simplex `σ` is the map `v`. -/
@[expose]
def Omits {X : SSet.{u}} {m : ℕ} (σ : (Δ[m] : SSet.{u}) ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ X) : Prop :=
  ∀ i : ⦋0⦌ ⟶ ⦋m⦌, stdSimplex.map i ≫ σ ≠ v

private theorem omits_comp_mono_iff {X Y : SSet.{u}} {m : ℕ}
    (σ : (Δ[m] : SSet.{u}) ⟶ X) (v : (Δ[0] : SSet.{u}) ⟶ X)
    (f : X ⟶ Y) [Mono f] : Omits (σ ≫ f) (v ≫ f) ↔ Omits σ v := by
  simp only [Omits, ← Category.assoc]
  exact forall_congr' fun _ ↦ not_congr (cancel_mono f)

private theorem omits_other_factor {X Y : SSet.{u}} {m : ℕ}
    (σ : (Δ[m] : SSet.{u}) ⟶ X) (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    Omits (σ ≫ simplicialJoinInl X Y) (v ≫ simplicialJoinInr X Y) := by
  intro i eq
  have eq' := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ concreteJoinComparison X Y)) eq
  simp only [Category.assoc, simplicialJoinInl_concreteJoinComparison,
    simplicialJoinInr_concreteJoinComparison, SSet.yonedaEquiv_comp] at eq'
  have h := congrArg CutFamily.Simplex.shape eq'
  cases h

private theorem omits_other_factor' {X Y : SSet.{u}} {m : ℕ}
    (σ : (Δ[m] : SSet.{u}) ⟶ Y) (v : (Δ[0] : SSet.{u}) ⟶ X) :
    Omits (σ ≫ simplicialJoinInr X Y) (v ≫ simplicialJoinInl X Y) := by
  intro i eq
  exact omits_other_factor v (stdSimplex.map i ≫ σ) (𝟙 ⦋0⦌)
    (by
      rw [stdSimplex.{u}.map_id, Category.id_comp, Category.assoc]
      exact eq.symm)

private theorem omits_splice_iff {X Y : SSet.{u}} {p q : ℕ}
    (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialJoin X Y) :
    Omits (splice x y) v ↔
      Omits (x ≫ simplicialJoinInl X Y) v ∧ Omits (y ≫ simplicialJoinInr X Y) v := by
  have hl (i : ⦋0⦌ ⟶ ⦋p⦌) : stdSimplex.map (i ≫ inl' ⦋p⦌ ⦋q⦌) ≫ splice x y =
      stdSimplex.map i ≫ x ≫ simplicialJoinInl X Y := by
    rw [Functor.map_comp, Category.assoc, splice_inl]
  have hr (i : ⦋0⦌ ⟶ ⦋q⦌) : stdSimplex.map (i ≫ inr' ⦋p⦌ ⦋q⦌) ≫ splice x y =
      stdSimplex.map i ≫ y ≫ simplicialJoinInr X Y := by
    rw [Functor.map_comp, Category.assoc, splice_inr]
  refine ⟨fun h ↦ ⟨fun i ↦ hl i ▸ h _, fun i ↦ hr i ▸ h _⟩, ?_⟩
  rintro ⟨hx, hy⟩ i
  generalize hki : (i.toOrderHom 0).cast (Nat.succ_add p (q + 1)).symm = k
  have hk : i.toOrderHom 0 = k.cast (Nat.succ_add p (q + 1)) := by rw [← hki, Fin.cast_cast, Fin.cast_eq_self]
  cases k using Fin.addCases with
  | left j =>
    have hi : i = SimplexCategory.const ⦋0⦌ ⦋p⦌ j ≫ inl' ⦋p⦌ ⦋q⦌ :=
      SimplexCategory.Hom.ext_zero_left _ _ (hk.trans
        (AugmentedSimplexCategory.inl'_eval ⦋p⦌ ⦋q⦌ j).symm)
    rw [hi, hl]
    exact hx _
  | right j =>
    have hi : i = SimplexCategory.const ⦋0⦌ ⦋q⦌ j ≫ inr' ⦋p⦌ ⦋q⦌ :=
      SimplexCategory.Hom.ext_zero_left _ _ (hk.trans
        (AugmentedSimplexCategory.inr'_eval ⦋p⦌ ⦋q⦌ j).symm)
    rw [hi, hr]
    exact hy _

private theorem splice_postcomp {X Y X' Y' : SSet.{u}} {p q : ℕ}
    (x : (Δ[p] : SSet.{u}) ⟶ X) (y : (Δ[q] : SSet.{u}) ⟶ Y)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    splice x y ≫ simplicialJoinBifunctor.map (f ×ₘ g) = splice (x ≫ f) (y ≫ g) := by
  rw [splice, splice, Category.assoc, ← Functor.map_comp, prod_comp]

private theorem mono_inl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) := by
  rw [← concreteJoinInl_comp_inv]
  infer_instance

private theorem simplex_mem_range_iff {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y)
    (σ : (Δ[n] : SSet.{u}) ⟶ Y) :
    SSet.yonedaEquiv σ ∈ (Subcomplex.range f).obj (op ⦋n⦌) ↔
      ∃ τ : (Δ[n] : SSet.{u}) ⟶ X, τ ≫ f = σ := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective
      (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx])⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨SSet.yonedaEquiv τ, (SSet.yonedaEquiv_comp τ f).symm⟩

private theorem omits_new_point_iff {X : SSet.{u}} {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin X Δ[0]) :
    (∃ τ : (Δ[n] : SSet.{u}) ⟶ X, τ ≫ simplicialJoinInl X Δ[0] = σ) ↔
      Omits σ (simplicialJoinInr X Δ[0]) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, rfl⟩
    simpa only [Category.id_comp] using omits_other_factor τ (𝟙 (Δ[0] : SSet.{u}))
  · induction σ using simplex_join_cases with
    | hl n τ => exact fun _ ↦ ⟨τ, rfl⟩
    | hr n τ =>
      intro h
      exact (h (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
        (by rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ τ) (𝟙 _), Category.id_comp])).elim
    | hm p q x y =>
      intro h
      have hy := (omits_splice_iff x y _).1 h |>.2
      exact (hy (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)
        (by rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ y) (𝟙 _), Category.id_comp])).elim

private theorem lifts_joinLeft_iff {V : Type*} [Nonempty V]
    {X' X Y : SSet.{u}} (f : X' ⟶ X) (v : V → ((Δ[0] : SSet.{u}) ⟶ X))
    (h : ∀ {n} (σ : (Δ[n] : SSet.{u}) ⟶ X),
      (∃ τ, τ ≫ f = σ) ↔ ∃ a, Omits σ (v a))
    {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ simplicialJoin X Y) :
    (∃ τ, τ ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) = σ) ↔
      ∃ a, Omits σ (v a ≫ simplicialJoinInl X Y) := by
  let : Mono (simplicialJoinInl X Y) := mono_inl X Y
  constructor
  · rintro ⟨τ, rfl⟩
    induction τ using simplex_join_cases with
    | hl n x =>
      obtain ⟨a, ha⟩ := (h (x ≫ f)).1 ⟨x, rfl⟩
      use a
      rw [Category.assoc, simplicialJoinInl_naturality, ← Category.assoc, omits_comp_mono_iff]
      exact ha
    | hr n y =>
      obtain ⟨a⟩ := ‹Nonempty V›
      exact ⟨a, by
        rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        exact omits_other_factor' y (v a)⟩
    | hm p q x y =>
      obtain ⟨a, ha⟩ := (h (x ≫ f)).1 ⟨x, rfl⟩
      exact ⟨a, by
        rw [splice_postcomp, Category.comp_id, omits_splice_iff, omits_comp_mono_iff]
        exact ⟨ha, omits_other_factor' y (v a)⟩⟩
  · induction σ using simplex_join_cases with
    | hl n x =>
      rintro ⟨a, ha⟩
      obtain ⟨x', hx'⟩ := (h x).2 ⟨a, (omits_comp_mono_iff _ _ _).1 ha⟩
      exact ⟨x' ≫ simplicialJoinInl X' Y, by
        rw [Category.assoc, simplicialJoinInl_naturality, ← Category.assoc, hx']⟩
    | hr n y =>
      exact fun _ ↦ ⟨y ≫ simplicialJoinInr X' Y, by
        rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp]⟩
    | hm p q x y =>
      rintro ⟨a, ha⟩
      have hx := (omits_splice_iff x y _).1 ha |>.1
      obtain ⟨x', hx'⟩ := (h x).2 ⟨a, (omits_comp_mono_iff _ _ _).1 hx⟩
      exact ⟨splice x' y, by rw [splice_postcomp, hx', Category.comp_id]⟩

/-- The point factor in position `i`, included by the actual join coprojections. -/
@[expose]
noncomputable def pointInclusion (n : ℕ) (A : Fin n → SSet.{u}) (i : Fin (n + 1)) :
    (Δ[0] : SSet.{u}) ⟶ shape n A :=
  match n, A, i with
  | .zero, _, _ => 𝟙 _
  | .succ n, A, i => Fin.lastCases
      (simplicialJoinInr (simplicialJoin (shape n (Fin.init A)) (A (Fin.last n))) Δ[0])
      (fun j ↦ pointInclusion n (Fin.init A) j ≫ simplicialJoinInl _ _ ≫ simplicialJoinInl _ _) i

@[simp]
theorem pointInclusion_last (n : ℕ) (A : Fin (n + 1) → SSet.{u}) :
    pointInclusion (n + 1) A (Fin.last (n + 1)) =
      simplicialJoinInr (simplicialJoin (shape n (Fin.init A)) (A (Fin.last n))) Δ[0] := by
  rw [pointInclusion]
  erw [Fin.lastCases_last]

@[simp]
theorem pointInclusion_castSucc (n : ℕ) (A : Fin (n + 1) → SSet.{u}) (i : Fin (n + 1)) :
    pointInclusion (n + 1) A i.castSucc =
      pointInclusion n (Fin.init A) i ≫ simplicialJoinInl _ _ ≫ simplicialJoinInl _ _ := by
  rw [pointInclusion]
  erw [Fin.lastCases_castSucc]
  rfl

/-- A simplex omits the final point exactly when it factors through the specified join
coprojection from the prefix preceding that point. -/
theorem omits_pointInclusion_last_iff {n m : ℕ} (A : Fin (n + 1) → SSet.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ shape (n + 1) A) :
    Omits σ (pointInclusion (n + 1) A (Fin.last (n + 1))) ↔
    ∃ τ : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (shape n (Fin.init A)) (A (Fin.last n)),
      τ ≫ simplicialJoinInl _ Δ[0] = σ := by
  rw [pointInclusion_last]
  exact (omits_new_point_iff σ).symm

private theorem range_joinInl_eq {X Y : SSet.{u}} :
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y)) =
      Subcomplex.range (simplicialJoinInl X Y) := by
  let e := simplicialJoinRightUnitIso (E := emptySSet.{u}) initialIsInitial X
  conv_rhs => rw [← joinMap_initial_right X Y, Subcomplex.range_comp,
    Subcomplex.range_eq_top e.hom, Subcomplex.image_top]

/-- A simplex of the original alternating join lies in the boundary precisely when at least
one displayed point of the join is absent from its vertices. -/
theorem mem_boundary_iff {n m : ℕ} (A : Fin n → SSet.{u})
    (σ : (Δ[m] : SSet.{u}) ⟶ shape n A) :
    SSet.yonedaEquiv σ ∈ (boundary n A).obj (op ⦋m⦌) ↔
      ∃ i, Omits σ (pointInclusion n A i) := by
  induction n generalizing m with
  | zero =>
    constructor
    · exact False.elim
    · rintro ⟨i, hi⟩
      exact (hi (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)).elim
  | succ n ih =>
    let K := boundary n (Fin.init A)
    let B := A (Fin.last n)
    let k := simplicialJoinBifunctor.map (K.ι ×ₘ 𝟙 B)
    let v := pointInclusion n (Fin.init A)
    have h : ∀ {m} (x : (Δ[m] : SSet.{u}) ⟶ shape n (Fin.init A)),
        (∃ y, y ≫ K.ι = x) ↔ ∃ i, Omits x (v i) := by
      intro m x
      rw [← simplex_mem_range_iff]
      have hKr : Subcomplex.range K.ι = K := Subfunctor.range_ι K
      rw [hKr]
      exact ih (Fin.init A) x
    have h₁ {m : ℕ} (x : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (shape n (Fin.init A)) B) :
        (∃ y, y ≫ k = x) ↔ ∃ i, Omits x (v i ≫ simplicialJoinInl _ _) :=
      lifts_joinLeft_iff K.ι v h x
    let σ' : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (simplicialJoin (shape n (Fin.init A)) B) Δ[0] := σ
    have h₂ := lifts_joinLeft_iff k (fun i ↦ v i ≫ simplicialJoinInl _ _) h₁ σ'
    change SSet.yonedaEquiv σ ∈ (extendBoundary (A := B) K).obj (op ⦋m⦌) ↔ _
    rw [extendBoundary, range_joinInl_eq]
    change (SSet.yonedaEquiv σ' ∈ (Subcomplex.range _).obj (op ⦋m⦌) ∨
      SSet.yonedaEquiv σ' ∈ (Subcomplex.range _).obj (op ⦋m⦌)) ↔ _
    rw [simplex_mem_range_iff, simplex_mem_range_iff, h₂, omits_new_point_iff]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · use i.castSucc
        rw [pointInclusion_castSucc, ← Category.assoc]
        exact hi
      · use Fin.last (n + 1)
        rw [pointInclusion_last]
        exact hlast
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last =>
        rw [pointInclusion_last] at hi
        exact Or.inr hi
      | cast i =>
        rw [pointInclusion_castSucc, ← Category.assoc] at hi
        exact Or.inl ⟨i, hi⟩

end Vertices

end HigherToposTheory.IteratedJoin
