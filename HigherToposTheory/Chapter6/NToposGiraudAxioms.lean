module

public import HigherToposTheory.Chapter6.GiraudFromDescent
public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# The n-categorical Giraud axioms from locality (HTT 6.4.4.9 (i)–(iii))

[HTT Proposition 6.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670),
printed p. 652. Let `1 ≤ n ≤ ∞` and let `X` be a presentable `n`-category in
which colimits are universal and the class of `(n − 2)`-truncated morphisms is
local. Then `X` satisfies the `n`-categorical Giraud axioms.

This file proves axioms (i)–(iii). Axiom (iv), effectiveness of `n`-efficient
groupoid objects, is not formalized here.

Locality is [HTT Definition 6.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566):
the class is stable under pullbacks and satisfies the equivalent conditions of
HTT Lemma 6.1.3.7. We use condition (3) of that lemma: stability under small
coproducts in `O_X = Fun(Δ¹, X)`, and the pushout clause. For a pushout square in
`O_X` whose two sides out of the upper-left corner are Cartesian
transformations and whose three corners `f, f', g` lie in the class, the other
two sides are Cartesian and the last corner `g'` lies in the class.

The printed proof of (iii) applies HTT Theorem 6.4.4.5 to the pushout in
`O_X` of `id_∅ → id_Y` along `id_∅ → (∅ → X)`. Its three corners are
identities and the monomorphism `∅ → X` (HTT Lemma 6.4.4.8), so they are
`(n − 2)`-truncated when `n ≥ 1`. Condition (3) of HTT Lemma 6.1.3.7 is then
the clause invoked. The pushout and the two Cartesian sides are the ones
built for HTT Proposition 6.1.3.19 (iii) in `GiraudDisjointnessFromDescent`.
The pushout in `O_X` is detected pointwise by HTT Corollary 5.1.2.3.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint)
open scoped Simplicial

universe u w

namespace HigherToposTheory.NToposGiraud

open HigherToposTheory.DisjointCoproductPullback HigherToposTheory.GiraudDisjointness

variable {X : SSet.{u}}

/-! ### Locality (HTT Definition 6.1.3.8) -/

/-- The left vertical side `j ↦ (0, j)` of a square. -/
abbrev squareLeftSide : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

/-- The coproduct clause of condition (3) of HTT Lemma 6.1.3.7. The arrow at the
cone point of a `w`-small coproduct diagram in `O_X = Fun(Δ¹, X)` lies in `S`
whenever every summand does. -/
@[expose] def StableUnderSmallCoproducts.{w'} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ (I : Type u) [Small.{w'} I]
    (a : simplicialRightCone (nerve (Discrete I)) ⟶ (ihom (Δ[1] : SSet.{u})).obj X),
    IsColimitDiagram a →
    (∀ i : I, arrowVertexEquiv X (SSet.yonedaEquiv
      (discreteNerveVertex I i ≫ simplicialRightConeDiagram.app _ ≫ a)) ∈ S) →
    arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ a)) ∈ S

/-- The pushout clause of condition (3) of HTT Lemma 6.1.3.7, stated on the four
sides of a pushout square `b` in `O_X = Fun(Δ¹, X)`. A side is a Cartesian
transformation when it is a Cartesian edge of target evaluation, that is, a
pullback square (`isCartesianEdge_arrowTarget_iff_isPullbackSquare`). The
corners are `f` (upper left), `g` (upper right), `f'` (lower left) and `g'`
(lower right). -/
@[expose] def StableUnderPushoutSquares (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ b : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X, IsPushoutSquare b →
    IsCartesianEdge (arrowEndpoint X 1) (upperSide ≫ b) →
    IsCartesianEdge (arrowEndpoint X 1) (squareLeftSide ≫ b) →
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ upperSide ≫ b)) ∈ S →
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ upperSide ≫ b)) ∈ S →
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ squareLeftSide ≫ b)) ∈ S →
    IsCartesianEdge (arrowEndpoint X 1) (rightSide ≫ b) ∧
      IsCartesianEdge (arrowEndpoint X 1) (bottomSide ≫ b) ∧
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rightSide ≫ b)) ∈ S

/-- **HTT Definition 6.1.3.8**, at smallness universe `w'`. A class `S` of
morphisms of `X` is *local* if it is stable under pullbacks and satisfies
condition (3) of HTT Lemma 6.1.3.7: stability under `w'`-small coproducts and
the pushout clause `StableUnderPushoutSquares`. The ambient hypotheses of the
definition (presentability and universal colimits) are kept separate. -/
@[expose] def IsLocalArrowClass.{w'} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  IsPullbackStableArrowClass S ∧ StableUnderSmallCoproducts.{u, w'} S ∧
    StableUnderPushoutSquares S

/-- The class of `(n − 2)`-truncated morphisms of `X`, for `0 ≤ n ≤ ∞`. For
`n = ∞` every morphism belongs to it. -/
@[expose] def efficiencyTruncatedEdges (X : SSet.{u}) [X.Quasicategory] (n : WithTop ℕ) :
    Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  WithTop.recTopCoe Set.univ (fun j : ℕ ↦ truncatedEdges X ((j : ℤ) - 2)) n

/-- `X` is an `n`-category, for `0 ≤ n ≤ ∞`. Every quasicategory is an
`∞`-category. -/
@[expose] def IsExtendedNCategory (n : WithTop ℕ) (X : SSet.{u}) : Prop :=
  WithTop.recTopCoe True (fun j : ℕ ↦ IsNCategory (j : ℤ) X) n

/-! ### Membership of the three corners -/

/-- A `k`-truncated morphism lies in the class `efficiencyTruncatedEdges` once
`k ≤ n − 2`. -/
theorem mem_efficiencyTruncatedEdges_of [X.Quasicategory] {n : WithTop ℕ} {k : ℤ}
    (hk : ∀ j : ℕ, n = j → k ≤ (j : ℤ) - 2) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : f ∈ truncatedEdges X k) : f ∈ efficiencyTruncatedEdges X n := by
  cases n using WithTop.recTopCoe with
  | top => trivial
  | coe j => exact IsTruncatedMorphism.mono (hk j rfl) hf

/-- A constant arrow is `(-2)`-truncated. -/
theorem const_mem_truncatedEdges [X.Quasicategory] (x : X _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ truncatedEdges X (-2) := by
  have hx : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = SSet.yonedaEquiv.symm (Edge.id x).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change X.map (SimplexCategory.const _ _ 0).op x = X.map (SimplexCategory.σ (0 : Fin 1)).op x
    have e : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [e]
  rw [hx, yonedaEquiv_symm_edge_mem_truncatedEdges_iff, isTruncatedMorphism_neg_two_iff_isIso,
    SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- The arrow underlying a vertex `v ≫ curry h` of `O_X`. -/
theorem arrowVertexEquiv_comp_curry {Y : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ Y)
    (h : (Δ[1] : SSet.{u}) ⊗ Y ⟶ X) :
    arrowVertexEquiv X (SSet.yonedaEquiv (v ≫ curry h)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ v) ≫ h := by
  rw [← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc, lift_whiskerLeft]


private theorem δ_yonedaEquiv {n : ℕ} (f : (Δ[n + 1] : SSet.{u}) ⟶ X) (i : Fin (n + 2)) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  have hNat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  exact hNat.symm

/-! ### The arrow-category square of the printed proof -/

/-- The square in `O_X` of the printed proof of HTT 6.4.4.9 (iii): its vertex
`(i, j)` is the arrow `t ↦ σ(min(t, i), j)`. Its upper-left corner is `id_∅`,
its upper side is `id_∅ → (∅ → X)`, its left side is `id_∅ → id_Y`, and its
right side is the square `σ` itself. -/
noncomputable def arrowSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  curry (cube ≫ σ)

theorem uncurry_side_arrowSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
    uncurry (e ≫ arrowSquare σ) = ((Δ[1] : SSet.{u}) ◁ e) ≫ cube ≫ σ := by
  rw [arrowSquare, ← curry_natural_left, uncurry_curry]

/-- The arrow at a vertex `v` of the square in `O_X`. -/
theorem arrowVertexEquiv_comp_arrowSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    arrowVertexEquiv X (SSet.yonedaEquiv (v ≫ arrowSquare σ)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ v) ≫ cube ≫ σ :=
  arrowVertexEquiv_comp_curry v (cube ≫ σ)

/-- The second coordinate of `(t, i, j) ↦ (min(t, i), j)` is `j`. -/
theorem cube_snd : cube ≫ snd (Δ[1] : SSet.{u}) Δ[1] = snd _ _ ≫ snd _ _ := by
  simp [cube]

/-- The square in `O_X` is a pushout square when `σ` is, by HTT Corollary 5.1.2.3:
both endpoint evaluations are pushouts. -/
theorem isPushoutSquare_arrowSquare [X.Quasicategory] (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hσ : IsPushoutSquare σ) : IsPushoutSquare (arrowSquare σ) := by
  change IsColimitDiagram (descentTransformation σ)
  have h1 : IsColimitDiagram (descentTransformation σ ≫ arrowEndpoint X 1) := by
    have e : descentTransformation σ ≫ arrowEndpoint X 1 = horn20RightConeIsoSquare.hom ≫ σ := by
      change (horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)) ≫ arrowEndpoint X 1 = _
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint 1 _),
        leftCylinderEndpoint_one_cube, Category.id_comp]
    exact (congrArg IsColimitDiagram e).mpr hσ
  have h0 : IsColimitDiagram (descentTransformation σ ≫ arrowEndpoint X 0) := by
    have e : descentTransformation σ ≫ arrowEndpoint X 0 =
        horn20RightConeIsoSquare.hom ≫ snd _ _ ≫ leftEdge ≫ σ := by
      change (horn20RightConeIsoSquare.hom ≫ curry (cube ≫ σ)) ≫ arrowEndpoint X 0 = _
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint 0 _),
        leftCylinderEndpoint_zero_cube, Category.assoc]
    exact (congrArg IsColimitDiagram e).mpr (isPushoutSquare_snd_comp (leftEdge ≫ σ))
  have hAll : ∀ s : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsColimitDiagram (descentTransformation σ ≫ evalAtVertex s X) := by
    refine stdSimplex.obj₀Equiv.symm.surjective.forall.2 fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  refine (isColimitDiagram_functorSimplicialSet_iff (K := (Λ[2, 0] : SSet.{u}))
    (descentTransformation σ) fun s ↦ ?_).2 hAll
  exact ⟨descentTransformation σ ≫ evalAtVertex s X, (Category.assoc _ _ _).symm, hAll s⟩

/-! ### Axiom (iii) -/

set_option linter.unusedSimpArgs false in
/-- **HTT Proposition 6.4.4.9 (iii)**, following the printed argument. Suppose
`X` admits pullbacks and empty colimits in `X` are universal. Let `S` be a class
of arrows satisfying the pushout clause of condition (3) of HTT Lemma 6.1.3.7,
containing the identities and the monomorphisms. Then coproducts in `X` are
disjoint. -/
theorem hasDisjointCoproducts_of_stableUnderPushoutSquares [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : StableUnderPushoutSquares S)
    (hConst : ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ S)
    (hMono : ∀ f : (Δ[1] : SSet.{u}) ⟶ X, f ∈ truncatedEdges X (-1) → f ∈ S) :
    HasDisjointCoproducts X := by
  intro σ hσ0 hσ
  let b := arrowSquare σ
  have hb : IsPushoutSquare b := isPushoutSquare_arrowSquare σ hσ
  have hUpper : IsCartesianEdge (arrowEndpoint X 1) (upperSide ≫ b) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_side_arrowSquare]
    have key := isPullbackSquare_base_edge hp hUniv σ hσ0 horn₂₀.ι₀₁
    have e : horn₂₀.ι₀₁.{u} ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
      upperSide := squareBase_first
    rwa [e] at key
  have hLeft : IsCartesianEdge (arrowEndpoint X 1) (squareLeftSide ≫ b) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_side_arrowSquare]
    have key := isPullbackSquare_base_edge hp hUniv σ hσ0 horn₂₀.ι₀₂
    have e : horn₂₀.ι₀₂.{u} ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
      squareLeftSide := squareBase_second
    rwa [e] at key
  have hCorner (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
      arrowVertexEquiv X (SSet.yonedaEquiv (v ≫ b)) =
        lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ v) ≫ cube ≫ σ :=
    arrowVertexEquiv_comp_curry v (cube ≫ σ)
  have hPoint (v : (Δ[0] : SSet.{u}) ⟶ X) :
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ v = SSet.const (SSet.yonedaEquiv v) := by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply v, SSet.yonedaEquiv_symm_zero]
    exact SSet.comp_const _ _
  have hf : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ upperSide ≫ b)) ∈ S := by
    rw [← Category.assoc, hCorner]
    have e : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        stdSimplex.δ (1 : Fin 2) ≫ upperSide) ≫ cube =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ 1) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [cube, Category.assoc, lift_fst]
        rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc (lift _ _) (snd _ _), lift_snd]
        simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const,
          stdSimplex.δ_zero_eq_const, SSet.comp_const, comp_lift]
        exact lift_minMap_const_zero _
      · simp [cube, comp_lift, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
          SSet.comp_const]
    rw [← Category.assoc, e, Category.assoc, hPoint]
    exact hConst _
  have hg : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ upperSide ≫ b)) ∈ S := by
    rw [← Category.assoc, hCorner]
    have e : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        stdSimplex.δ (0 : Fin 2) ≫ upperSide) ≫ cube = upperSide := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [cube, Category.assoc, lift_fst]
        rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc (lift _ _) (snd _ _), lift_snd]
        simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const,
          stdSimplex.δ_zero_eq_const, SSet.comp_const, comp_lift]
        exact lift_minMap_const_one _
      · simp [cube, comp_lift, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
          SSet.comp_const]
    rw [← Category.assoc, e]
    refine hMono (upperSide ≫ σ) ?_
    have h0 : LeanFormalizations.Quasicategories.IsInitial X
        (X.δ 1 (SSet.yonedaEquiv (upperSide ≫ σ))) := by
      rw [δ_yonedaEquiv, ← Category.assoc, upperSide_source]
      exact hσ0
    exact isMonomorphism_of_isInitialSource hUniv (Edge.mk' (SSet.yonedaEquiv (upperSide ≫ σ))) h0
  have hf' : arrowVertexEquiv X
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ squareLeftSide ≫ b)) ∈ S := by
    rw [← Category.assoc, hCorner]
    have e : lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
        stdSimplex.δ (0 : Fin 2) ≫ squareLeftSide) ≫ cube =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ 0) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [cube, Category.assoc, lift_fst]
        rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc (lift _ _) (snd _ _), lift_snd]
        simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const,
          stdSimplex.δ_zero_eq_const, SSet.comp_const, comp_lift]
        exact lift_minMap_const_zero _
      · simp [cube, comp_lift, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
          SSet.comp_const]
    rw [← Category.assoc, e, Category.assoc, hPoint]
    exact hConst _
  have hRight := (hS b hb hUpper hLeft hf hg hf').1
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_side_arrowSquare] at hRight
  have h4 : ((Δ[1] : SSet.{u}) ◁ rightSide) ≫ cube ≫ σ = σ := by
    rw [← Category.assoc, whiskerLeft_cube]
    simp only [rightSide, lift_fst, lift_snd, SSet.comp_const, Category.comp_id,
      lift_minMap_const_one, lift_fst_snd, Category.id_comp]
  exact h4 ▸ hRight


end HigherToposTheory.NToposGiraud

namespace HigherToposTheory

open NToposGiraud

/-- **HTT Proposition 6.4.4.9 (i)–(iii)**, at smallness universe `w`. Let
`1 ≤ n ≤ ∞` and let `X` be a presentable `n`-category in which small colimits
are universal and the class of `(n − 2)`-truncated morphisms is local
(HTT Definition 6.1.3.8). Then (i) `X` is a presentable `n`-category, (ii) small
colimits in `X` are universal and (iii) coproducts in `X` are disjoint.

The printed proof uses that a presentable ∞-category admits pullbacks
(HTT Corollary 5.5.2.4). That corollary is the explicit hypothesis
`PresentableHasPullbacks`, as in `htt61319`. Axiom (iv) is not proved here. -/
theorem htt6449_giraud_i_ii_iii (h5524 : PresentableHasPullbacks.{w, u}) {n : WithTop ℕ}
    (hn : 1 ≤ n) {X : SSet.{u}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{w, u} X)
    (hN : IsExtendedNCategory n X) (hU : HasSmallUniversalColimits.{u, w} X)
    (hLoc : IsLocalArrowClass.{u, w} (efficiencyTruncatedEdges X n)) :
    (IsPresentableQuasicategory.{w, u} X ∧ IsExtendedNCategory n X) ∧
      HasSmallUniversalColimits.{u, w} X ∧ DisjointCoproductPullback.HasDisjointCoproducts X := by
  let : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := fun d ↦
    small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1}))
      (fun x _ _ ↦ PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type u))).app d x))
  refine ⟨⟨hX, hN⟩, hU, ?_⟩
  refine hasDisjointCoproducts_of_stableUnderPushoutSquares (h5524 X hX) (hU (⊥_ SSet.{u}))
    hLoc.2.2 (fun x ↦ ?_) (fun f hf ↦ ?_)
  · refine mem_efficiencyTruncatedEdges_of (fun j _ ↦ ?_) (const_mem_truncatedEdges x)
    omega
  · refine mem_efficiencyTruncatedEdges_of (fun j hj ↦ ?_) hf
    subst hj
    have : 1 ≤ j := by exact_mod_cast hn
    omega

end HigherToposTheory
