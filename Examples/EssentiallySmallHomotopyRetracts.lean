module

import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter5.EssentiallySmallHomotopyRetracts

/-!
# Witnesses for essential `κ`-smallness of homotopy retracts

Examples for `HigherToposTheory.Chapter5.EssentiallySmallHomotopyRetracts`.

* **Positive.** For a nonempty type `α` with `¬ HasCardinalLT α κ`, the codiscrete nerve
  `nerve (Codiscrete α)` is not `κ`-small. Choose a vertex `a`. The collapse
  `nerve (Codiscrete α) ⟶ Δ[0]` followed by the vertex `a` is homotopic to the identity, so the
  new theorem shows that `nerve (Codiscrete α)` is essentially `κ`-small, through `Δ[0]`.
* **Negative.** The collapse `Δ[1] ⟶ Δ[0]` followed by the vertex `0` is related to
  `𝟙 Δ[1]` by an ordinary simplicial homotopy `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` (pointwise minimum).
  However `Δ[0]` is `2`-small while `Δ[1]`, a minimal quasicategory with two vertices, is not
  essentially `2`-small. So the new theorem shows that the composite is not homotopic to
  `𝟙 Δ[1]` by an invertible homotopy, and the hypothesis cannot be weakened to an ordinary
  homotopy.
-/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory
open HigherToposTheory.EssentiallySmallInfinityCategories
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace EssentiallySmallHomotopyRetractsExamples

/-! ### Positive witness: codiscrete nerves retract onto a point -/

/-- Any two maps into the codiscrete nerve on a nonempty type are homotopic: the copairing
`f ∐ g` extends over the coherent cylinder `K ⊗ coherentIso` because the terminal map of
`nerve (Codiscrete α)` lifts against every monomorphism. -/
theorem areHomotopic_of_nerve_codiscrete {K : SSet.{u}} {α : Type u} [Nonempty α]
    (f g : K ⟶ nerve (Codiscrete α)) : AreHomotopic f g := by
  rw [areHomotopic_iff_areLeftHomotopic, areLeftHomotopic_iff_coprod_desc]
  let I := coherentIsoCylinder K
  have : HasLiftingProperty (coprod.desc I.i₀ I.i₁) (terminal.from (nerve (Codiscrete α))) :=
    rlp_monomorphisms_terminal_nerve_codiscrete α _ I.mono_desc
  let sq : CommSq (coprod.desc f g) (coprod.desc I.i₀ I.i₁)
      (terminal.from (nerve (Codiscrete α))) (terminal.from I.obj) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨I, sq.lift, sq.fac_left⟩

/-- The collapse of a codiscrete nerve onto the point. -/
noncomputable abbrev codiscreteCollapse (α : Type u) : nerve (Codiscrete α) ⟶ (Δ[0] : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.from _

/-- The section of the collapse picking the vertex `a`. -/
abbrev codiscreteVertex {α : Type u} (a : α) : (Δ[0] : SSet.{u}) ⟶ nerve (Codiscrete α) :=
  SSet.const (ComposableArrows.mk₀ (Codiscrete.mk a))

/-- The codiscrete nerve on a type of cardinality at least `κ` is essentially `κ`-small,
through the homotopy retract onto `Δ[0]`, without being `κ`-small. -/
theorem isEssentiallyKappaSmall_nerve_codiscrete_of_retract {α : Type u} (a : α)
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) (hα : ¬ HasCardinalLT α κ) :
    IsEssentiallyKappaSmall (nerve (Codiscrete α)) κ ∧
      ¬ IsKappaSmall (nerve (Codiscrete α)) κ := by
  have : Nonempty α := ⟨a⟩
  exact ⟨isEssentiallyKappaSmall_of_homotopyRetract (codiscreteCollapse α) (codiscreteVertex a)
      (areHomotopic_of_nerve_codiscrete _ _) (isEssentiallyKappaSmall_of_finite hκ),
    not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT hα⟩

/-- The same witness through the composite-equivalence form: the composite of the collapse
and the vertex is a categorical equivalence. -/
theorem isEssentiallyKappaSmall_nerve_codiscrete_of_compositeEquivalence {α : Type u} (a : α)
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ) :
    IsEssentiallyKappaSmall (nerve (Codiscrete α)) κ := by
  have : Nonempty α := ⟨a⟩
  have hterm : SimplicialMap.IsCategoricalEquivalence (terminal.from (nerve (Codiscrete α))) :=
    .of_rlp_monomorphisms (rlp_monomorphisms_terminal_nerve_codiscrete α)
  have hcomp : SimplicialMap.IsCategoricalEquivalence
      (codiscreteCollapse α ≫ codiscreteVertex a) := by
    refine hterm.of_postcomp ?_
    rw [show (codiscreteCollapse α ≫ codiscreteVertex a) ≫ terminal.from _ =
      terminal.from _ from terminal.hom_ext _ _]
    exact hterm
  exact isEssentiallyKappaSmall_of_retractCompositeEquivalence _ _ hcomp
    (isEssentiallyKappaSmall_of_finite hκ)

/-- `nerve (Codiscrete ℕ)` is essentially `ℵ₀`-small but not `ℵ₀`-small. -/
example : IsEssentiallyKappaSmall (nerve (Codiscrete ℕ)) Cardinal.aleph0.{0} ∧
    ¬ IsKappaSmall (nerve (Codiscrete ℕ)) Cardinal.aleph0.{0} :=
  isEssentiallyKappaSmall_nerve_codiscrete_of_retract 0 le_rfl (by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
    exact lt_irrefl _)

/-- For every infinite `κ`, `nerve (Codiscrete κ.out)` is essentially `κ`-small but not
`κ`-small. -/
example (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    IsEssentiallyKappaSmall (nerve (Codiscrete κ.out)) κ ∧
      ¬ IsKappaSmall (nerve (Codiscrete κ.out)) κ := by
  have : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans_le hκ)
  refine isEssentiallyKappaSmall_nerve_codiscrete_of_retract (Classical.arbitrary _) hκ ?_
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  exact lt_irrefl κ

/-! ### Negative test: `Δ[1]` and the point -/

/-- The collapse `Δ[1] ⟶ Δ[0]`. -/
abbrev collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The minimum-vertex section `Δ[0] ⟶ Δ[1]`. -/
abbrev vertexZero : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The pointwise minimum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def minHomotopy : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1] where
  app _ := ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j ↦ min ((stdSimplex.objEquiv z.1).toOrderHom j) ((stdSimplex.objEquiv z.2).toOrderHom j),
      fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv z.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- `minHomotopy` is an ordinary simplicial homotopy from `collapse ≫ vertexZero` to `𝟙 Δ[1]`. -/
theorem minHomotopy_endpoints :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ minHomotopy =
        collapse ≫ vertexZero ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ minHomotopy = 𝟙 _ := by
  constructor
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro j
    exact min_eq_right (Fin.zero_le _)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro j
    exact min_eq_left (Fin.le_last _)

/-- `Δ[0]` is `2`-small: it has a single nondegenerate simplex. -/
theorem isKappaSmall_stdSimplex_zero_two : IsKappaSmall (Δ[0] : SSet.{0}) (2 : Cardinal.{0}) := by
  have hdim : ∀ {k : ℕ} (z : (Δ[0] : SSet.{0}) _⦋k⦌), z ∈ Δ[0].nonDegenerate k → k = 0 := by
    intro k z hz
    rw [stdSimplex.mem_nonDegenerate_iff_strictMono] at hz
    by_contra hk
    have hlt := hz (show (0 : Fin (k + 1)) < Fin.last k by
      rw [Fin.lt_def]
      simp only [Fin.val_zero, Fin.val_last]
      omega)
    have h₀ := (z 0).isLt
    have h₁ := (z (Fin.last k)).isLt
    rw [Fin.lt_def] at hlt
    omega
  have hsub : Subsingleton (Δ[0] : SSet.{0}).N := by
    constructor
    intro x y
    obtain ⟨n, ⟨s, hs⟩, rfl⟩ := x.mk_surjective
    obtain ⟨m, ⟨t, ht⟩, rfl⟩ := y.mk_surjective
    obtain rfl := hdim s hs
    obtain rfl := hdim t ht
    have hst : s = t := stdSimplex.ext _ _ fun i ↦ Fin.ext (by
      have := (s i).isLt
      have := (t i).isLt
      omega)
    subst hst
    rfl
  rw [IsKappaSmall, hasCardinalLT_iff_cardinal_mk_lt]
  exact (Cardinal.le_one_iff_subsingleton.2 hsub).trans_lt Cardinal.one_lt_two

/-- `Δ[1]` is minimal with two vertices, so it is not essentially `2`-small. -/
theorem not_isEssentiallyKappaSmall_stdSimplex_one_two :
    ¬ IsEssentiallyKappaSmall (Δ[1] : SSet.{0}) (2 : Cardinal.{0}) := by
  intro h
  have hs := (isKappaSmall_of_isMinimalQuasicategory h (isMinimalQuasicategory_stdSimplex 1)
    (.id _)).vertices
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_congr stdSimplex.obj₀Equiv,
    Cardinal.mk_fin] at hs
  exact lt_irrefl _ (by exact_mod_cast hs)

/-- The ordinary homotopy `minHomotopy` is not invertible: `collapse ≫ vertexZero` is not
homotopic to `𝟙 Δ[1]`, since otherwise `Δ[1]` would be essentially `2`-small. -/
theorem not_areHomotopic_collapse_vertexZero :
    ¬ AreHomotopic (collapse ≫ vertexZero) (𝟙 (Δ[1] : SSet.{0})) := fun h ↦
  not_isEssentiallyKappaSmall_stdSimplex_one_two
    (isEssentiallyKappaSmall_of_homotopyRetract collapse vertexZero h
      (isEssentiallyKappaSmall_of_isKappaSmall isKappaSmall_stdSimplex_zero_two))

/-- For the same reason, `collapse ≫ vertexZero` is not a categorical equivalence. -/
example : ¬ SimplicialMap.IsCategoricalEquivalence (collapse ≫ vertexZero) := fun h ↦
  not_isEssentiallyKappaSmall_stdSimplex_one_two
    (isEssentiallyKappaSmall_of_retractCompositeEquivalence collapse vertexZero h
      (isEssentiallyKappaSmall_of_isKappaSmall isKappaSmall_stdSimplex_zero_two))

end EssentiallySmallHomotopyRetractsExamples
