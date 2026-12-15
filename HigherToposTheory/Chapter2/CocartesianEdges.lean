module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.LeftAnodynePrism
public import LeanFormalizations.Quasicategories.CocartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# CoCartesian edges

HTT, the definition before Proposition 2.4.1.8, Proposition 2.4.1.8 (April 9, 2017, printed
p. 118, [PDF p. 136](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=136)).

## The definition

HTT defines coCartesian edges by duality. For an inner fibration `p : X ⟶ S`, the
`p`-coCartesian edges of `X` are those that become `pᵒᵖ`-Cartesian in `Xᵒᵖ`, where
`pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`. The Book predicate `IsCocartesianEdge p e` is exactly this:
the Book Cartesian edge predicate `IsCartesianEdge` of HTT Definition 2.4.1.1 for
`opFunctor.map p`, at the edge `opEdgeMap e` of `Xᵒᵖ`. The edge `opEdgeMap e` is the 1-simplex
`e` read in `Xᵒᵖ`, so its source is the target of `e` and its target is the source of `e`
(`LeanFormalizations.Quasicategories.opEdgeMap_endpoint`). So a `p`-coCartesian edge `x ⟶ y` is
tested by the overcategory comparison of `Xᵒᵖ` at its source `x`.

The predicate agrees with the shared `LeanFormalizations.Quasicategories.IsCocartesianEdge`,
defined by the relative undercategory comparison at the source of the edge, by
`isCocartesianEdge_iff_shared`. The source-form statement of HTT Proposition 2.4.3.2 (2),
`IsCocartesianFibration.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff`, is the same
statement for this predicate, since `IsCocartesianEdge p e` unfolds to
`IsCartesianEdge (opFunctor.map p) (opEdgeMap e)`.

As with `IsCartesianEdge` and its lemmas, the short names `IsCocartesianEdge`,
`isCocartesianEdge_iff_hasLift_firstOuterHorn` and `isCartesianEdge_iff_isCocartesianEdge_op` are
also declared in `LeanFormalizations.Quasicategories`. Inside `namespace HigherToposTheory` the
Book declaration silently overrides an explicit
`open LeanFormalizations.Quasicategories (IsCocartesianEdge)`. The Proposition 2.4.3.2 section of
`Chapter2/CartesianOvercategories.lean` opens the shared names this way, so it should switch to
fully qualified names if it ever imports this module.

## Proposition 2.4.1.8

The proposition characterizes the coCartesian edges `e` of an inner fibration `p : Y ⟶ S` by
lifting against prisms. In each dimension `n ≥ 1`, a map to `Y` from
`(Δⁿ × {0}) ⊔_{∂Δⁿ × {0}} (∂Δⁿ × Δ¹)` whose edge `{0} × Δ¹` is `e` must extend to all of
`Δⁿ × Δ¹`, compatibly with any prescribed map `Δⁿ × Δ¹ ⟶ S` below it. The domain is the
Book subcomplex `initialPrism n = ∂Δⁿ × Δ¹ ∪ Δⁿ × {0}` of HTT Proposition 2.1.2.6, which is
this pushout by `Subcomplex.unionProd.isPushout`. The edge `{0} × Δ¹` is
`initialPrismVerticalEdge`.

We follow the source proof. For the "only if" direction we extend over the filtration
`X(n + 1) ⊆ ⋯ ⊆ X(0)` of the proof of Proposition 2.1.2.6 (`prismStage`). The steps with
`m > 0` attach inner horns, and the last step attaches a first outer horn whose initial edge is
`e`. For the "if" direction, a first outer horn `Λⁿ₀ ⟶ Y` with initial edge `e` is a retract of
the corresponding map on `(Λⁿ₀ × Δ¹) ∪ (Δⁿ × {0})`, by the maps `j` and `r` of Proposition
2.1.2.6. The hypothesis for the face `K = Δ^{1,…,n}` extends it to
`(∂Δⁿ × Δ¹) ∪ (Δⁿ × {0})`. The new map carries `{0} × Δ¹` to a degenerate edge. After base
change to `Δⁿ` that edge is coCartesian by the dual of Corollary 2.4.1.6, and the "only if"
direction extends the map to `Δⁿ × Δ¹`. The source replaces `S` by `Δⁿ` at the start. Here the
hypothesis is applied to `p` itself, and only the last extension is made after base change, so the
prism condition need not be transferred to the base change.

The printed proof writes `Λⁿ⁺¹ₘ ⊆ Δᵐ⁺¹` for the horn `Λⁿ⁺¹ₘ ⊆ Δⁿ⁺¹` attached at the step `m`,
and `(∂K × Δ¹) ⊔_{∂K × {0}} (K × Δ¹)` for `(∂K × Δ¹) ⊔_{∂K × {0}} (K × {0})`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "SharedCocartesianEdge" => LeanFormalizations.Quasicategories.IsCocartesianEdge

/-! ### The definition -/

/-- An edge `e` of `X` is coCartesian for `p : X ⟶ S` if it is Cartesian for
`pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`, as an edge of `Xᵒᵖ`. The opposite edge `opEdgeMap e` runs from the target of
`e` to its source. This predicate is stated for every simplicial map `p`. HTT uses it only for an
inner fibration, as in `IsPCocartesianEdge`. -/
def IsCocartesianEdge {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsCartesianEdge (opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e)

/-- HTT, the definition before Proposition 2.4.1.8: `IsCocartesianEdge` restricted to an inner
fibration `p : X ⟶ S`, which is taken as an instance argument. An edge `e` of `X` satisfies it
when its opposite is a `pᵒᵖ`-Cartesian edge of `Xᵒᵖ`, for `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`. -/
abbrev IsPCocartesianEdge {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsCocartesianEdge p e

/-- The Book coCartesian edge predicate agrees with the shared one for every simplicial map. The
shared predicate is lifting of the relative undercategory comparison at the source of the edge
against monomorphisms. -/
theorem isCocartesianEdge_iff_shared {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ SharedCocartesianEdge p e :=
  (isCartesianEdge_iff_shared _ _).trans
    (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op p e).symm

/-- The definition before HTT Proposition 2.4.1.8 for an inner fibration agrees with the shared
predicate. -/
theorem isPCocartesianEdge_iff_shared {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPCocartesianEdge p e ↔ SharedCocartesianEdge p e :=
  isCocartesianEdge_iff_shared p e

/-- Dually, an edge is Cartesian for `p` exactly when it is coCartesian for `pᵒᵖ`, as an edge of
`Xᵒᵖ`. -/
theorem isCartesianEdge_iff_isCocartesianEdge_op {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p e ↔
      IsCocartesianEdge (opFunctor.map p) (LeanFormalizations.Quasicategories.opEdgeMap e) := by
  rw [isCartesianEdge_iff_shared, isCocartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCartesianEdge_iff_isCocartesianEdge_op p e

/-- The dual of HTT Remark 2.4.1.4, valid for every map `p`. Being `p`-coCartesian is a filling
condition on first outer horns: each `Λⁿ₀ ⟶ X` with `n ≥ 2` that restricts to `e` on `Δ^{0,1}`
has a filler `Δⁿ ⟶ X` compatible with any given `n`-simplex of `S`. In Lean the dimension is
`0 + n + 2` for `n : ℕ`. -/
theorem isCocartesianEdge_iff_hasLift_firstOuterHorn {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {c : Δ[0 + n + 2] ⟶ S}
        (sq : CommSq d (horn (0 + n + 2) 0).ι p c),
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d = e → sq.HasLift :=
  (isCocartesianEdge_iff_shared p e).trans
    (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn p e)

/-- HTT Definition 2.4.2.1 with the Book coCartesian edges. A map `p` is a coCartesian fibration
if and only if it is an inner fibration and, for every edge `g : x ⟶ y` of `S` and every vertex
`x̃` of `X` over `x`, there is a `p`-coCartesian edge `x̃ ⟶ ỹ` over `g`. The source of an edge is
its restriction along `δ 1 : Δ[0] ⟶ Δ[1]`. -/
theorem isCocartesianFibration_iff_exists_isCocartesianEdge {X S : SSet.{u}} (p : X ⟶ S) :
    IsCocartesianFibration p ↔
      InnerFibration p ∧
        ∀ (g : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X),
          x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ g →
          ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
            stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ e ≫ p = g ∧ IsCocartesianEdge p e := by
  rw [isCocartesianFibration_iff_shared, innerFibration_iff]
  simp only [isCocartesianEdge_iff_shared]
  exact and_congr_right fun _ ↦ forall_comm

/-! ### The edge `{0} × Δ¹` of a prism -/

/-- The edge `{0} × Δ¹` of `Δᵐ × Δ¹`, over the initial vertex `0` of `Δᵐ`. -/
def prismVerticalEdge (m : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)

/-- On vertices the edge `{0} × Δ¹` is `t ↦ (0, t)`. -/
theorem prismVerticalEdge_app {m d : ℕ} (x : (Δ[1] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    prodStdSimplex.objEquiv ((prismVerticalEdge m).app _ x) j = (0, x j) := rfl

/-- For `n ≥ 1` the edge `{0} × Δ¹` lies in `∂Δⁿ × Δ¹`, so in the initial prism. -/
theorem range_prismVerticalEdge_le_initialPrism (n : ℕ) :
    Subcomplex.range (prismVerticalEdge.{u} (n + 1)) ≤ initialPrism (n + 1) := by
  rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
  apply (Subcomplex.mem_unionProd_iff _ _ _).2
  right
  refine (mem_boundary_iff_notMem_range _).2 ⟨1, ?_⟩
  rintro ⟨j, hj⟩
  have h0 := congrArg Prod.fst (prismVerticalEdge_app (m := n + 1) x j)
  exact Fin.zero_ne_one (h0.symm.trans hj)

/-- The edge `{0} × Δ¹` of the initial prism `∂Δⁿ⁺¹ × Δ¹ ∪ Δⁿ⁺¹ × {0}`. -/
def initialPrismVerticalEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ initialPrism (n + 1) :=
  Subcomplex.lift (prismVerticalEdge (n + 1)) (range_prismVerticalEdge_le_initialPrism n)

@[reassoc (attr := simp)]
theorem initialPrismVerticalEdge_ι (n : ℕ) :
    initialPrismVerticalEdge.{u} n ≫ (initialPrism (n + 1)).ι = prismVerticalEdge (n + 1) :=
  Subcomplex.lift_ι _ _

/-! ### Proposition 2.4.1.8, the "only if" direction -/

private theorem hom_ext_prism {k m : ℕ} {f g : (Δ[k] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]}
    (h : ∀ j : Fin (k + 1), prodStdSimplex.objEquiv (yonedaEquiv f) j =
      prodStdSimplex.objEquiv (yonedaEquiv g) j) : f = g := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  exact OrderHom.ext _ _ (funext h)

private theorem hom_ext_stdSimplex {k m : ℕ} {f g : (Δ[k] : SSet.{u}) ⟶ Δ[m]}
    (h : ∀ j : Fin (k + 1), yonedaEquiv f j = yonedaEquiv g j) : f = g :=
  yonedaEquiv.injective (stdSimplex.ext _ _ h)

/-- The initial edge `Δ^{0,1}` of the simplex `σ₀` attached last in the filtration is `{0} × Δ¹`. -/
private theorem map_mkOfLe_comp_prismSimplex_zero (m : ℕ) :
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (m + 2)) 1 (Fin.zero_le _)) ≫
      prismSimplex (0 : Fin (m + 1)) = prismVerticalEdge.{u} m := by
  apply hom_ext_prism
  intro j
  rw [SSet.yonedaEquiv_comp, prismSimplex_app]
  change prismWalk 0 (SimplexCategory.mkOfLe (0 : Fin (m + 2)) 1 (Fin.zero_le _) j) = (0, j)
  fin_cases j <;> rfl

/-- A first outer horn of dimension `N ≥ 2` whose initial edge `Δ^{0,1}` is `e` lifts against
`p` if `e` is `p`-coCartesian. The initial edge is described through the inclusion of the horn. -/
private theorem hasLift_firstOuterHorn_of_isCocartesianEdge {X S : SSet.{u}} {p : X ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : SharedCocartesianEdge p e) {N : ℕ} (hN : 2 ≤ N)
    (i : Fin (N + 1)) (hi : i = 0) {d : (Λ[N, i] : SSet.{u}) ⟶ X} {c : Δ[N] ⟶ S}
    (sq : CommSq d (horn N i).ι p c)
    (hd : ∀ ε : (Δ[1] : SSet.{u}) ⟶ Λ[N, i],
      ε ≫ (horn N i).ι = stdSimplex.map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)) →
        ε ≫ d = e) :
    sq.HasLift := by
  subst hi
  obtain ⟨n, rfl⟩ : ∃ n, N = 0 + n + 2 := ⟨N - 2, by omega⟩
  exact (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1
    he n sq (hd _ (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n))

/-- The initial prism is the first stage `X(m + 1)` of the filtration and lies in every stage. -/
private theorem initialPrism_le_prismStage (m k : ℕ) :
    initialPrism.{u} m ≤ prismStage m k :=
  le_sup_left

private theorem hasLiftingProperty_homOfLE_of_eq {X Y Z : SSet.{u}} (p : Y ⟶ Z)
    {A B B' : X.Subcomplex} (hB : B = B') (h : A ≤ B) (h' : A ≤ B')
    (H : HasLiftingProperty (Subcomplex.homOfLE h') p) :
    HasLiftingProperty (Subcomplex.homOfLE h) p := by
  subst hB
  exact H

/-- The inclusion of the initial prism into the stage `X(m + 1 - k)` of the filtration, for
`k ≤ m`, is a composite of pushouts of inner horn inclusions. So it lifts against every inner
fibration. -/
private theorem hasLiftingProperty_initialPrism_le_prismStage {X Y : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (m : ℕ) :
    ∀ k : ℕ, k ≤ m →
      HasLiftingProperty (Subcomplex.homOfLE (initialPrism_le_prismStage.{u} m (m + 1 - k))) p := by
  intro k
  induction k with
  | zero =>
    intro _
    refine hasLiftingProperty_homOfLE_of_eq p (prismStage_start m) _ le_rfl ?_
    rw [Subcomplex.homOfLE_refl]
    infer_instance
  | succ k ih =>
    intro hk
    obtain ⟨j, hjk⟩ : ∃ j : Fin (m + 1), j.val = m - k := ⟨⟨m - k, by omega⟩, rfl⟩
    have h₁ : HasLiftingProperty
        (Subcomplex.homOfLE (initialPrism_le_prismStage.{u} m (j.val + 1))) p :=
      hasLiftingProperty_homOfLE_of_eq p (congrArg (prismStage m) (by omega)) _
        (initialPrism_le_prismStage m _) (ih (by omega))
    have h₂ : HasLiftingProperty (Subcomplex.homOfLE (prismStage_step_le.{u} j)) p := by
      have hj : 0 < j.castSucc := by
        rw [Fin.lt_def]
        change 0 < j.val
        omega
      have : HasLiftingProperty (horn (m + 1) j.castSucc).ι p :=
        (mem_innerFibrations p) _ (horn_ι_mem_innerHornInclusions hj (Fin.castSucc_lt_last j))
      exact (prismStage_isPushout j).flip.hasLiftingProperty p
    refine hasLiftingProperty_homOfLE_of_eq p (congrArg (prismStage m) (by omega : _ = j.val)) _
      ((initialPrism_le_prismStage m (j.val + 1)).trans (prismStage_step_le j)) ?_
    rw [← Subcomplex.homOfLE_comp (initialPrism_le_prismStage.{u} m (j.val + 1))
      (prismStage_step_le.{u} j)]
    exact @HasLiftingProperty.of_comp_left _ _ _ _ _ _ _ _ _ p h₁ h₂

/-- The "only if" direction of HTT Proposition 2.4.1.8, following the source. The map extends
over the inner horns attached in the filtration of Proposition 2.1.2.6, and then over the first
outer horn `Λⁿ⁺²₀` attached last, whose initial edge is `{0} × Δ¹`. -/
private theorem hasLift_initialPrism_of_isCocartesianEdge {Y S : SSet.{u}} (p : Y ⟶ S)
    [InnerFibration p] {e : (Δ[1] : SSet.{u}) ⟶ Y} (he : SharedCocartesianEdge p e) (n : ℕ)
    {f : (initialPrism (n + 1) : SSet.{u}) ⟶ Y} {g : Δ[n + 1] ⊗ Δ[1] ⟶ S}
    (sq : CommSq f (initialPrism (n + 1)).ι p g) (hf : initialPrismVerticalEdge n ≫ f = e) :
    sq.HasLift := by
  -- The stages `X(1)` and `X(0)` around the last attached simplex `σ₀`.
  let B₁ := prismStage.{u} (n + 1) ((0 : Fin (n + 2)).val + 1)
  let B₀ := prismStage.{u} (n + 1) (0 : Fin (n + 2)).val
  let i₁ : (initialPrism (n + 1) : SSet.{u}) ⟶ B₁ :=
    Subcomplex.homOfLE (initialPrism_le_prismStage _ _)
  -- Extend over the inner horns, up to the stage `X(1)`.
  have hA : HasLiftingProperty i₁ p :=
    hasLiftingProperty_homOfLE_of_eq p (congrArg (prismStage (n + 1)) (by simp)) _
      (initialPrism_le_prismStage _ _)
      (hasLiftingProperty_initialPrism_le_prismStage p (n + 1) (n + 1) le_rfl)
  have sqA : CommSq f i₁ p (B₁.ι ≫ g) :=
    ⟨by rw [sq.w, ← Category.assoc, Subcomplex.homOfLE_ι]⟩
  obtain ⟨⟨h₁, hh₁f, hh₁p⟩⟩ := hA.sq_hasLift sqA
  -- The last step attaches the first outer horn `Λⁿ⁺²₀` along `σ₀`.
  have po := prismStage_isPushout.{u} (0 : Fin (n + 2))
  have ha : prismAttachingMap (0 : Fin (n + 2)) ≫ B₁.ι =
      (horn (n + 1 + 1) (0 : Fin (n + 2)).castSucc).ι ≫ prismSimplex 0 := by
    have h := congrArg (· ≫ B₀.ι) po.w
    simp only [Category.assoc] at h
    exact h.symm
  have sqH : CommSq (prismAttachingMap (0 : Fin (n + 2)) ≫ h₁)
      (horn (n + 1 + 1) (0 : Fin (n + 2)).castSucc).ι p (prismSimplex 0 ≫ g) :=
    ⟨by rw [Category.assoc, hh₁p, reassoc_of% ha]⟩
  obtain ⟨⟨l, hl, hlp⟩⟩ := hasLift_firstOuterHorn_of_isCocartesianEdge he (by omega)
    ((0 : Fin (n + 2)).castSucc) rfl sqH
    (fun ε hε ↦ by
      have hε' : ε ≫ prismAttachingMap (0 : Fin (n + 2)) = initialPrismVerticalEdge n ≫ i₁ := by
        rw [← cancel_mono B₁.ι, Category.assoc, ha, reassoc_of% hε,
          map_mkOfLe_comp_prismSimplex_zero, Category.assoc, Subcomplex.homOfLE_ι,
          initialPrismVerticalEdge_ι]
      rw [← Category.assoc, hε', Category.assoc, hh₁f, hf])
  let h₀ := po.desc l h₁ hl
  have hh₀p : h₀ ≫ p = B₀.ι ≫ g := by
    apply po.hom_ext
    · rw [po.inl_desc_assoc, hlp, ← Category.assoc, Subcomplex.lift_ι]
    · rw [po.inr_desc_assoc, hh₁p, ← Category.assoc, Subcomplex.homOfLE_ι]
  have : IsIso B₀.ι := by
    change IsIso (prismStage (n + 1) 0).ι
    rw [prismStage_end]
    infer_instance
  refine CommSq.HasLift.mk' ⟨inv B₀.ι ≫ h₀, ?_, ?_⟩
  · have hi : (initialPrism (n + 1)).ι = (i₁ ≫ Subcomplex.homOfLE (prismStage_step_le.{u} 0)) ≫
        B₀.ι := by
      rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι]
    rw [hi, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, po.inr_desc, hh₁f]
  · rw [Category.assoc, hh₀p, IsIso.inv_hom_id_assoc]

/-! ### Proposition 2.4.1.8, the "if" direction -/

/- The declarations from `hornZeroFold` to `range_horn_ι₁_le` copy `hornFold 0`,
`hornPrismRetraction 0` and their lemmas from `Chapter2/LeftAnodynePrism.lean`, with `SSet.ι₁` in
place of `hornPrismSection`. The originals are private, and the body of `leftHornPrismRetract`
is not exposed, so the maps `j` and `r` cannot be read off that retract here. To merge, make
`hornFoldAtZero`, `hornFold`, `hornPrismRetraction` and `hornPrismSection` public in
`LeftAnodynePrism`, with `hornFold_apply` and their `_app` and `_mem` lemmas, then delete this
copy. -/

/-- The map `r` of the proof of HTT Proposition 2.1.2.6 for the horn `Λⁿ₀`, on vertices:
`r(m, 0) = m` for `m ≠ 1`, `r(1, 0) = 0` and `r(m, 1) = m`. -/
private def hornZeroFold (N : ℕ) : Fin (N + 3) × Fin 2 →o Fin (N + 3) where
  toFun a := if a.2 = 0 ∧ a.1 = 1 then 0 else a.1
  monotone' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Fin.zero_le _
    · obtain ⟨hb₂, hb₁⟩ := hb
      have ha₂ : a.2 = 0 := le_antisymm (hb₂ ▸ hab.2) (Fin.zero_le _)
      have ha₁ : a.1 ≠ 1 := fun h ↦ ha ⟨ha₂, h⟩
      have hle : a.1 ≤ 1 := hb₁ ▸ hab.1
      rw [Fin.le_def] at hle ⊢
      rw [Ne, Fin.ext_iff] at ha₁
      simp only [Fin.val_one, Fin.val_zero] at hle ha₁ ⊢
      omega
    · exact hab.1

private theorem hornZeroFold_apply (N : ℕ) (a : Fin (N + 3) × Fin 2) :
    hornZeroFold N a = if a.2 = 0 ∧ a.1 = 1 then 0 else a.1 := rfl

/-- The retraction `r : Δⁿ × Δ¹ ⟶ Δⁿ` of HTT Proposition 2.1.2.6 for the horn `Λⁿ₀`. -/
private def hornZeroRetraction (N : ℕ) : (Δ[N + 2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[N + 2] where
  app d := ↾fun x ↦
    stdSimplex.objMk ((hornZeroFold N).comp (prodStdSimplex.objEquiv (n := d.unop.len) x))
  naturality := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    ext x j
    rfl

private theorem hornZeroRetraction_app {N d : ℕ} (x : (Δ[N + 2] ⊗ Δ[1] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    ((hornZeroRetraction N).app _ x) j = hornZeroFold N (x.1 j, x.2 j) := rfl

/-- The section `j : Δⁿ ≅ Δⁿ × {1} ⊆ Δⁿ × Δ¹` is a section of `r`. -/
private theorem ι₁_hornZeroRetraction (N : ℕ) :
    SSet.ι₁ ≫ hornZeroRetraction.{u} N = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change hornZeroFold N (x j, 1) = x j
  rw [hornZeroFold_apply]
  exact ite_eq_right (by simp)

/-- The map `r` carries `(Λⁿ₀ × Δ¹) ∪ (Δⁿ × {0})` into `Λⁿ₀`. -/
private theorem range_hornZeroRetraction_le (N : ℕ) :
    Subcomplex.range (((horn (N + 2) 0).unionProd initialEndpoint).ι ≫
      hornZeroRetraction.{u} N) ≤ horn (N + 2) 0 := by
  rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
  change (hornZeroRetraction N).app _ x ∈ (horn (N + 2) 0).obj _
  rw [mem_horn_iff_notMem_range]
  rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with h₀ | hh
  · refine ⟨1, by simp, ?_⟩
    rintro ⟨j, hj⟩
    rw [hornZeroRetraction_app] at hj
    have hx₂ : x.2 j = 0 := by
      have := (stdSimplex.mem_face_iff _ x.2).1 h₀ j
      simpa using this
    rw [hornZeroFold_apply] at hj
    dsimp only at hj
    split_ifs at hj with h
    · exact absurd hj (by simp)
    · exact h ⟨hx₂, hj⟩
  · obtain ⟨k, hk, hmiss⟩ := (mem_horn_iff_notMem_range x.1 _).1 hh
    refine ⟨k, hk, ?_⟩
    rintro ⟨j, hj⟩
    rw [hornZeroRetraction_app] at hj
    rw [hornZeroFold_apply] at hj
    dsimp only at hj
    split_ifs at hj
    · exact hk hj.symm
    · exact hmiss ⟨j, hj⟩

/-- The section `j` carries `Λⁿ₀` into `Λⁿ₀ × Δ¹`. -/
private theorem range_horn_ι₁_le (N : ℕ) :
    Subcomplex.range ((horn (N + 2) 0).ι ≫ SSet.ι₁) ≤
      (horn.{u} (N + 2) 0).unionProd initialEndpoint := by
  rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
  exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)

/-- The face `K = Δ^{1,…,n}` of the prism: `δ 0 × Δ¹ : Δⁿ⁻¹ × Δ¹ ⟶ Δⁿ × Δ¹`. -/
private abbrev prismFace (N : ℕ) : (Δ[N + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[N + 2] ⊗ Δ[1] :=
  stdSimplex.δ (0 : Fin (N + 3)) ▷ (Δ[1] : SSet.{u})

private instance (N : ℕ) : Mono (prismFace.{u} N) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (stdSimplex.δ 0).app d a = (stdSimplex.δ 0).app d a' at h₁
  change b = b' at h₂
  have hi := (NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (stdSimplex.δ (0 : Fin (N + 3)) : (Δ[N + 1] : SSet.{u}) ⟶ _)) d
  rw [mono_iff_injective] at hi
  rw [hi h₁, h₂]

private theorem mem_range_prismFace_iff {N d : ℕ} (y : (Δ[N + 2] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) :
    y ∈ (Subcomplex.range (prismFace N)).obj (op ⦋d⦌) ↔ ∀ j, y.1 j ≠ 0 := by
  constructor
  · rintro ⟨x, rfl⟩ j
    exact Fin.succ_ne_zero _
  · intro h
    have hy : y.1 ∈ (Subcomplex.range (stdSimplex.δ (0 : Fin (N + 3)))).obj (op ⦋d⦌) := by
      rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
      intro j
      simpa using h j
    obtain ⟨x, hx⟩ := hy
    exact ⟨(x, y.2), Prod.ext hx rfl⟩

private theorem prismFace_app_fst {N d : ℕ} (x : (Δ[N + 1] ⊗ Δ[1] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) : ((prismFace N).app _ x).1 j = (x.1 j).succ := rfl

private theorem prismFace_app_snd {N d : ℕ} (x : (Δ[N + 1] ⊗ Δ[1] : SSet.{u}) _⦋d⦌) :
    ((prismFace N).app _ x).2 = x.2 := rfl

/-- `(Λⁿ₀ × Δ¹ ∪ Δⁿ × {0}) ∪ (K × Δ¹) = ∂Δⁿ × Δ¹ ∪ Δⁿ × {0}`. -/
private theorem range_prismFace_sup (N : ℕ) :
    Subcomplex.range (prismFace.{u} N) ⊔ (horn (N + 2) 0).unionProd initialEndpoint =
      initialPrism (N + 2) := by
  ext ⟨⟨d⟩⟩ y
  change y ∈ (Subcomplex.range (prismFace N)).obj _ ∨
      y ∈ ((horn (N + 2) 0).unionProd initialEndpoint).obj _ ↔
    y ∈ ((boundary (N + 2)).unionProd initialEndpoint).obj _
  rw [mem_range_prismFace_iff]
  constructor
  · rintro (h | h)
    · exact (Subcomplex.mem_unionProd_iff _ _ y).2
        (Or.inr ((mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨j, hj⟩ ↦ h j hj⟩))
    · rcases (Subcomplex.mem_unionProd_iff _ _ y).1 h with h | h
      · exact (Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl h)
      · obtain ⟨k, -, hk⟩ := (mem_horn_iff_notMem_range _ _).1 h
        exact (Subcomplex.mem_unionProd_iff _ _ y).2
          (Or.inr ((mem_boundary_iff_notMem_range _).2 ⟨k, hk⟩))
  · intro h
    rcases (Subcomplex.mem_unionProd_iff _ _ y).1 h with h | h
    · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl h))
    · obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range _).1 h
      by_cases hk₀ : k = 0
      · subst hk₀
        exact Or.inl fun j hj ↦ hk ⟨j, hj⟩
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ y).2
          (Or.inr ((mem_horn_iff_notMem_range _ _).2 ⟨k, hk₀, hk⟩)))

/-- `(K × Δ¹) ∩ (Λⁿ₀ × Δ¹ ∪ Δⁿ × {0}) = ∂K × Δ¹ ∪ K × {0}`. -/
private theorem range_prismFace_inf (N : ℕ) :
    Subcomplex.range (prismFace.{u} N) ⊓ (horn (N + 2) 0).unionProd initialEndpoint =
      Subcomplex.range ((initialPrism (N + 1)).ι ≫ prismFace N) := by
  ext ⟨⟨d⟩⟩ y
  change y ∈ (Subcomplex.range (prismFace N)).obj _ ∧
      y ∈ ((horn (N + 2) 0).unionProd initialEndpoint).obj _ ↔
    y ∈ (Subcomplex.range ((initialPrism (N + 1)).ι ≫ prismFace N)).obj _
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    change x ∈ ((boundary (N + 1)).unionProd initialEndpoint).obj _
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with hy | hy
    · exact (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inl hy)
    · obtain ⟨k, hk, hmiss⟩ := (mem_horn_iff_notMem_range _ _).1 hy
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
      exact (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inr ((mem_boundary_iff_notMem_range _).2
        ⟨k', fun ⟨j, hj⟩ ↦ hmiss ⟨j, by rw [prismFace_app_fst, hj]⟩⟩))
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    change x ∈ ((boundary (N + 1)).unionProd initialEndpoint).obj _ at hx
    rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with hx | hx
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hx)
    · obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range _).1 hx
      refine (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr ((mem_horn_iff_notMem_range _ _).2 ⟨k.succ, Fin.succ_ne_zero _, ?_⟩))
      rintro ⟨j, hj⟩
      exact hk ⟨j, Fin.succ_injective _ hj⟩

/-- Attaching `K × Δ¹` along `∂K × Δ¹ ∪ K × {0}` to `(Λⁿ₀ × Δ¹) ∪ (Δⁿ × {0})` gives
`(∂Δⁿ × Δ¹) ∪ (Δⁿ × {0})`. -/
private theorem isPushout_prismFace (N : ℕ) :
    IsPushout (initialPrism (N + 1)).ι
      (Subcomplex.lift ((initialPrism (N + 1)).ι ≫ prismFace N)
        ((range_prismFace_inf.{u} N).symm.trans_le inf_le_right))
      (Subcomplex.lift (prismFace N) ((le_sup_left).trans_eq (range_prismFace_sup.{u} N)))
      (Subcomplex.homOfLE ((le_sup_right).trans_eq (range_prismFace_sup.{u} N))) := by
  let sq : Subcomplex.BicartSq (Subcomplex.range ((initialPrism (N + 1)).ι ≫ prismFace.{u} N))
      (Subcomplex.range (prismFace N)) ((horn (N + 2) 0).unionProd initialEndpoint)
      (initialPrism (N + 2)) := ⟨range_prismFace_sup N, range_prismFace_inf N⟩
  refine sq.isPushout.of_iso' (asIso (Subcomplex.toRange ((initialPrism (N + 1)).ι ≫
    prismFace N))) (asIso (Subcomplex.toRange (prismFace N))) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals
    first
    | apply (cancel_mono (Subcomplex.range (prismFace.{u} N)).ι).1
    | apply (cancel_mono ((horn (N + 2) 0).unionProd initialEndpoint).ι).1
    | apply (cancel_mono (initialPrism.{u} (N + 2)).ι).1
    rfl

/-- The edge `{1} × Δ¹ ⊆ K × Δ¹` goes to the initial edge `Δ^{0,1}` of `Λⁿ₀` under `r`. -/
private theorem prismVerticalEdge_prismFace_hornZeroRetraction (N : ℕ) :
    prismVerticalEdge (N + 1) ≫ prismFace N ≫ hornZeroRetraction.{u} N =
      stdSimplex.map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)) := by
  apply hom_ext_stdSimplex
  intro j
  fin_cases j <;> rfl

/-- The edge `{0} × Δ¹` goes to the degenerate edge at `0` under `r`. -/
private theorem prismVerticalEdge_hornZeroRetraction (N : ℕ) :
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ prismVerticalEdge (N + 2) ≫
        hornZeroRetraction.{u} N =
      prismVerticalEdge (N + 2) ≫ hornZeroRetraction N := by
  apply hom_ext_stdSimplex
  intro j
  fin_cases j <;> rfl

/-- For `n ≥ 2` the edge `{0} × Δ¹` lies in `Λⁿ₀ × Δ¹`. -/
private theorem range_prismVerticalEdge_le_hornZero (N : ℕ) :
    Subcomplex.range (prismVerticalEdge.{u} (N + 2)) ≤
      (horn (N + 2) 0).unionProd initialEndpoint := by
  rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
  refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
  refine (mem_horn_iff_notMem_range _ _).2 ⟨1, by simp, ?_⟩
  rintro ⟨j, hj⟩
  have h0 := congrArg Prod.fst (prismVerticalEdge_app (m := N + 2) x j)
  exact Fin.zero_ne_one (h0.symm.trans hj)

/-- The "if" direction of HTT Proposition 2.4.1.8, following the source. A first outer horn
`Λⁿ₀ ⟶ Y` with initial edge `e` and `n ≥ 2` is a retract of `F = f ∘ r` on
`(Λⁿ₀ × Δ¹) ∪ (Δⁿ × {0})`. The prism condition for the face `K = Δ^{1,…,n}` extends `F` to
`(∂Δⁿ × Δ¹) ∪ (Δⁿ × {0})`. The extension carries `{0} × Δ¹` to a degenerate edge. After base
change along `g : Δⁿ ⟶ S`, that edge is coCartesian since `Δⁿ` is an ∞-category, and the "only
if" direction extends the map to `Δⁿ × Δ¹`. -/
private theorem hasLift_firstOuterHorn_of_hasLift_initialPrism {Y S : SSet.{u}} (p : Y ⟶ S)
    [InnerFibration p] {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (H : ∀ (n : ℕ) {f : (initialPrism (n + 1) : SSet.{u}) ⟶ Y} {g : Δ[n + 1] ⊗ Δ[1] ⟶ S}
      (sq : CommSq f (initialPrism (n + 1)).ι p g), initialPrismVerticalEdge n ≫ f = e →
        sq.HasLift)
    (N : ℕ) {d : (Λ[N + 2, 0] : SSet.{u}) ⟶ Y} {c : Δ[N + 2] ⟶ S}
    (sq : CommSq d (horn (N + 2) 0).ι p c) (ε : (Δ[1] : SSet.{u}) ⟶ Λ[N + 2, 0])
    (hε : ε ≫ (horn (N + 2) 0).ι = stdSimplex.map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)))
    (hd : ε ≫ d = e) : sq.HasLift := by
  let Λ₀ := horn.{u} (N + 2) 0
  let P := Λ₀.unionProd initialEndpoint
  let r := hornZeroRetraction.{u} N
  let rP : (P : SSet.{u}) ⟶ Λ₀ := Subcomplex.lift (P.ι ≫ r) (range_hornZeroRetraction_le N)
  let sH : (Λ₀ : SSet.{u}) ⟶ P := Subcomplex.lift (Λ₀.ι ≫ SSet.ι₁) (range_horn_ι₁_le N)
  have hsr : sH ≫ rP = 𝟙 _ := by
    rw [← cancel_mono Λ₀.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, ι₁_hornZeroRetraction, Category.comp_id,
      Category.id_comp]
  -- `F = f ∘ r` on `(Λⁿ₀ × Δ¹) ∪ (Δⁿ × {0})`, over `G = g ∘ r`.
  let F : (P : SSet.{u}) ⟶ Y := rP ≫ d
  have hF : F ≫ p = P.ι ≫ r ≫ c := by
    change rP ≫ d ≫ p = _
    rw [sq.w, ← Category.assoc rP, Subcomplex.lift_ι, Category.assoc]
  -- Extend over `K × Δ¹` by the hypothesis for `K = Δ^{1,…,n}`.
  have po := isPushout_prismFace.{u} N
  let φ : (initialPrism (N + 1) : SSet.{u}) ⟶ P :=
    Subcomplex.lift ((initialPrism (N + 1)).ι ≫ prismFace N)
      ((range_prismFace_inf.{u} N).symm.trans_le inf_le_right)
  have sqK : CommSq (φ ≫ F) (initialPrism (N + 1)).ι p (prismFace N ≫ r ≫ c) :=
    ⟨by rw [Category.assoc, hF, ← Category.assoc φ, Subcomplex.lift_ι, Category.assoc]⟩
  have hK : initialPrismVerticalEdge N ≫ φ ≫ F = e := by
    have h : initialPrismVerticalEdge N ≫ φ ≫ rP = ε := by
      rw [← cancel_mono Λ₀.ι, hε, Category.assoc, Category.assoc, Subcomplex.lift_ι,
        ← Category.assoc φ, Subcomplex.lift_ι, Category.assoc, initialPrismVerticalEdge_ι_assoc,
        prismVerticalEdge_prismFace_hornZeroRetraction]
    rw [← hd, ← h]
    simp only [F, Category.assoc]
  obtain ⟨⟨k, hkf, hkp⟩⟩ := H N sqK hK
  let F' := po.desc k F hkf
  have hF'F : Subcomplex.homOfLE ((le_sup_right).trans_eq (range_prismFace_sup.{u} N)) ≫ F' = F :=
    po.inr_desc _ _ _
  have hF'p : F' ≫ p = ((initialPrism (N + 2)).ι ≫ r) ≫ c := by
    apply po.hom_ext
    · rw [po.inl_desc_assoc, hkp]
      simp only [Category.assoc, Subcomplex.lift_ι_assoc]
    · rw [reassoc_of% hF'F, hF]
      simp only [Category.assoc, Subcomplex.homOfLE_ι_assoc]
      rfl
  -- The edge `{0} × Δ¹` lies in `(Λⁿ₀ × Δ¹) ∪ (Δⁿ × {0})`.
  let eP : (Δ[1] : SSet.{u}) ⟶ P :=
    Subcomplex.lift (prismVerticalEdge (N + 2)) (range_prismVerticalEdge_le_hornZero N)
  have heP : initialPrismVerticalEdge (N + 1) =
      eP ≫ Subcomplex.homOfLE ((le_sup_right).trans_eq (range_prismFace_sup.{u} N)) := by
    rw [← cancel_mono (initialPrism (N + 2)).ι, initialPrismVerticalEdge_ι, Category.assoc,
      Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
  -- Base change along `g`.
  let F'' : (initialPrism (N + 2) : SSet.{u}) ⟶ pullback p c :=
    pullback.lift F' ((initialPrism (N + 2)).ι ≫ r) hF'p
  have hF''F' : F'' ≫ pullback.fst p c = F' := pullback.lift_fst _ _ _
  have sq'' : CommSq F'' (initialPrism (N + 2)).ι (pullback.snd p c) r :=
    ⟨pullback.lift_snd _ _ _⟩
  -- The edge `{0} × Δ¹` of the new map is degenerate.
  have hκ : stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫
      initialPrismVerticalEdge (N + 1) ≫ F'' = initialPrismVerticalEdge (N + 1) ≫ F'' := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hF''F']
      rw [heP, Category.assoc, hF'F]
      have h : stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ eP ≫ rP = eP ≫ rP := by
        rw [← cancel_mono Λ₀.ι]
        simp only [eP, rP, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
        exact prismVerticalEdge_hornZeroRetraction N
      change stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ eP ≫ rP ≫ d = eP ≫ rP ≫ d
      rw [reassoc_of% h]
    · simp only [F'', Category.assoc, pullback.lift_snd, initialPrismVerticalEdge_ι_assoc]
      exact prismVerticalEdge_hornZeroRetraction N
  have hv : stdSimplex.δ (1 : Fin 2) ≫ initialPrismVerticalEdge (N + 1) ≫ F'' =
      SSet.const
        (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ initialPrismVerticalEdge (N + 1) ≫ F'')) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hcoc :
      SharedCocartesianEdge (pullback.snd p c) (initialPrismVerticalEdge (N + 1) ≫ F'') := by
    rw [← hκ, hv, SSet.comp_const]
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _
  obtain ⟨⟨h', hh'F, hh'p⟩⟩ :=
    hasLift_initialPrism_of_isCocartesianEdge (pullback.snd p c) hcoc (N + 1) sq'' rfl
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ h' ≫ pullback.fst p c, ?_, ?_⟩
  · have h₁ : (horn (N + 2) 0).ι ≫ SSet.ι₁ = sH ≫ Subcomplex.homOfLE
        ((le_sup_right).trans_eq (range_prismFace_sup.{u} N)) ≫ (initialPrism (N + 2)).ι := by
      rw [Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    rw [reassoc_of% h₁, reassoc_of% hh'F, hF''F', hF'F]
    change sH ≫ rP ≫ d = d
    rw [reassoc_of% hsr]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hh'p,
      reassoc_of% (ι₁_hornZeroRetraction.{u} N)]

/-- HTT Proposition 2.4.1.8, the prism criterion for coCartesian edges. For an inner fibration
`p : Y ⟶ S`, the predicate `IsPCocartesianEdge p e` on an edge `e : Δ¹ ⟶ Y` is equivalent to a
lifting condition. In every dimension `n ≥ 1`, a commutative square from the inclusion
`(Δⁿ × {0}) ⊔_{∂Δⁿ × {0}} (∂Δⁿ × Δ¹) ⟶ Δⁿ × Δ¹` to `p` must admit a diagonal filler as soon as
its top map sends `{0} × Δ¹` to `e`. In Lean the dimension is `n + 1` for `n : ℕ`, the domain is
the subcomplex `initialPrism (n + 1) = ∂Δⁿ⁺¹ × Δ¹ ∪ Δⁿ⁺¹ × {0}`, and `{0} × Δ¹` is
`initialPrismVerticalEdge n`. -/
theorem isPCocartesianEdge_iff_hasLift_initialPrism {Y S : SSet.{u}} (p : Y ⟶ S)
    [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ Y) :
    IsPCocartesianEdge p e ↔
      ∀ (n : ℕ) {f : (initialPrism (n + 1) : SSet.{u}) ⟶ Y} {g : Δ[n + 1] ⊗ Δ[1] ⟶ S}
        (sq : CommSq f (initialPrism (n + 1)).ι p g),
        initialPrismVerticalEdge n ≫ f = e → sq.HasLift := by
  rw [isPCocartesianEdge_iff_shared]
  refine ⟨fun he n _ _ sq hf ↦ hasLift_initialPrism_of_isCocartesianEdge p he n sq hf,
    fun H ↦ ?_⟩
  rw [LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn]
  intro n d c sq hd
  exact hasLift_firstOuterHorn_of_hasLift_initialPrism p H (0 + n) sq _
    (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n) hd

end

end HigherToposTheory
