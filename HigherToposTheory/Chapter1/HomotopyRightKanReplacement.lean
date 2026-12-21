module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.PUnit
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The original homotopy right Kan comparison and injective replacement

[HTT Remark A.2.8.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=851)
explains the need to replace the diagram before forming the ordinary right
Kan extension. The original two endpoint inclusions in the cospan below
exhibit the obstruction. The second assertion uses the identity comparison
on the ordinary right Kan extension of an injectively fibrant replacement.
-/

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HomotopyRightKanReplacement

universe u v w

noncomputable section

/-- An injectively fibrant replacement has an actual right Kan extension with
its identity comparison against the identity weak replacement. -/
theorem exists_injectiveFibrantReplacement_ran_identity
    {C D : Type u} [SmallCategory C] [SmallCategory D] {A : Type v} [Category.{w} A]
    [ModelCategory A] [IsLocallyPresentable.{u} A]
    (f : C ⥤ D) {I J : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) (F : C ⥤ A) :
    letI : HasLimitsOfSize.{u, u} A := hasLimitsOfSize_of_isLocallyPresentable
    ∃ (R : InjectiveFibrantReplacement F) (T : InjectiveFibrantReplacement R.diagram),
      diagramWeakEquivalences D A
        (𝟙 (f.ran.obj R.diagram) ≫ f.ran.map T.hom) := by
  let : HasLimitsOfSize.{u, u} A := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement hI hJ F
  let T : InjectiveFibrantReplacement R.diagram :=
    ⟨R.diagram, 𝟙 _, (fun d ↦ by
      change (weakEquivalences A) (𝟙 (R.diagram.obj d))
      exact (weakEquivalences A).of_isIso _), R.fibrant⟩
  refine ⟨R, T, ?_⟩
  change diagramWeakEquivalences D A (𝟙 (f.ran.obj R.diagram) ≫ f.ran.map (𝟙 R.diagram))
  have hId : (𝟙 (f.ran.obj R.diagram) ≫ f.ran.map (𝟙 R.diagram)) = 𝟙 (f.ran.obj R.diagram) := by
    simp only [Category.id_comp, CategoryTheory.Functor.map_id]
  exact hId.symm ▸ (fun d ↦ (weakEquivalences A).of_isIso _)

/-- An endpoint inclusion in the nerve of the indiscrete category. -/
@[expose]
def endpoint (b : Bool) : (Δ[0] : SSet.{0}) ⟶ nerve (Codiscrete Bool) :=
  SSet.const (nerveEquiv.symm (Codiscrete.mk b))

/-- An endpoint leg has the specified value on the unique source vertex. -/
@[simp]
theorem endpoint_vertex (b : Bool) (x : (Δ[0] : SSet.{0}) _⦋0⦌) :
    nerveEquiv ((endpoint b).app (op ⦋0⦌) x) = Codiscrete.mk b := by
  let v : (nerve (Codiscrete Bool)) _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk b)
  have h : (endpoint b).app (op ⦋0⦌) x = v := by
    have hc := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm x) v)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at hc
    exact hc
  exact (congrArg nerveEquiv h).trans (Equiv.apply_symm_apply _ _)

/-- The cospan with distinct endpoints over the contractible Kan nerve. -/
@[expose]
def endpointCospan : WalkingCospan ⥤ SSet.{0} := cospan (endpoint false) (endpoint true)

/-- The ordinary right Kan extension in the counterexample uses the unique
functor to the category with one object and one arrow. -/
abbrev toPoint : WalkingCospan ⥤ Discrete (PUnit : Type) := Functor.star _

private theorem cone_vertex_false (c : Cone endpointCospan) (x : c.pt _⦋0⦌) : False := by
  have h : (endpoint false).app (op ⦋0⦌) ((c.π.app WalkingCospan.left).app (op ⦋0⦌) x) =
      (endpoint true).app (op ⦋0⦌) ((c.π.app WalkingCospan.right).app (op ⦋0⦌) x) := by
    have hl := c.w WalkingCospan.Hom.inl
    have hr := c.w WalkingCospan.Hom.inr
    change c.π.app WalkingCospan.left ≫ (cospan (endpoint false) (endpoint true)).map
      WalkingCospan.Hom.inl = c.π.app WalkingCospan.one at hl
    change c.π.app WalkingCospan.right ≫ (cospan (endpoint false) (endpoint true)).map
      WalkingCospan.Hom.inr = c.π.app WalkingCospan.one at hr
    rw [cospan_map_inl] at hl
    rw [cospan_map_inr] at hr
    exact ConcreteCategory.congr_hom (congr_app (hl.trans hr.symm) (op ⦋0⦌)) x
  have hh : (Codiscrete.mk false : Codiscrete Bool) = Codiscrete.mk true :=
    (endpoint_vertex false _).symm.trans ((congrArg nerveEquiv h).trans (endpoint_vertex true _))
  exact Bool.false_ne_true (congrArg Codiscrete.as hh)

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private def terminalCospan : WalkingCospan ⥤ SSet.{0} := (Functor.const _).obj Δ[0]

private def terminalCospanIsTerminal : IsTerminal terminalCospan :=
  Functor.isTerminalConst _ SSet.stdSimplex.isTerminalObj₀

private theorem terminalCospan_isInjectivelyFibrant : IsInjectivelyFibrant terminalCospan := by
  intro U V f _
  constructor
  intro a b sq
  refine CommSq.HasLift.mk' ⟨terminalCospanIsTerminal.from _, ?_, ?_⟩
  · exact terminalCospanIsTerminal.hom_ext _ _
  · exact (Functor.isTerminalConst WalkingCospan (terminalIsTerminal (C := SSet.{0}))).hom_ext _ _

/-- The simultaneous collapse to the terminal cospan is an actual injective
fibrant replacement. Its two endpoint maps remain the original legs. -/
def endpointCospanReplacement : InjectiveFibrantReplacement endpointCospan where
  diagram := terminalCospan
  hom := terminalCospanIsTerminal.from endpointCospan
  weakEquivalence := by
    intro j
    change simplicialGeometricWeakEquivalences ((terminalCospanIsTerminal.from endpointCospan).app j)
    have hEq : (terminalCospanIsTerminal.from endpointCospan).app j =
        SSet.stdSimplex.isTerminalObj₀.from (endpointCospan.obj j) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    change IsWeaklyContractible (endpointCospan.obj j)
    have hΔ : IsWeaklyContractible (Δ[0] : SSet.{0}) := by
      change simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from Δ[0])
      rw [show SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact (weakEquivalences SSet.{0}).of_isIso _
    cases j with
    | none =>
      exact isWeaklyContractible_nerve_of_isTerminal
        (IsTerminal.ofUniqueHom (fun _ ↦ ⟨⟩) (fun _ _ ↦ Subsingleton.elim _ _)
          (X := (Codiscrete.mk false : Codiscrete Bool)))
    | some k => cases k <;> exact hΔ
  fibrant := terminalCospan_isInjectivelyFibrant

/-- The original replacement sends the two endpoint legs to the same map. -/
theorem endpointCospanReplacement_collapses :
    endpoint false ≫ endpointCospanReplacement.hom.app WalkingCospan.one =
      endpoint true ≫ endpointCospanReplacement.hom.app WalkingCospan.one :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem no_homotopyLimit_endpointCospan (c : Cone endpointCospan) : ¬ IsHomotopyLimit c := by
  let : Fact Cardinal.aleph0.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{0} SSet.modelCategoryQuillen.I := isSmall_ofHoms _
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  have hJ : SSet.modelCategoryQuillen.J.rlp = fibrations SSet.{0} :=
    SSet.modelCategoryQuillen.fibrations_eq.symm
  intro hc
  have h := (isHomotopyLimit_iff_of_injectiveReplacement hI hJ c endpointCospanReplacement).1 hc
  let j := WalkingCospan.one
  let hj : IsTerminal j := IsTerminal.ofUniqueHom (fun i ↦ by
    rcases i with _ | i
    · exact 𝟙 j
    · exact WidePullbackShape.Hom.term i) (fun _ _ ↦ Subsingleton.elim _ _)
  have hmap (i k : WalkingCospan) (f : i ⟶ k) : IsIso (terminalCospan.map f) := by
    change IsIso (𝟙 (Δ[0] : SSet.{0}))
    infer_instance
  have hlim : IsIso (limit.π terminalCospan j) := isIso_π_of_isTerminal hj terminalCospan
  have hc' : IsWeaklyContractible c.pt := by
    have hcomp : (weakEquivalences SSet.{0}) (endpointCospanReplacement.comparison c ≫
        limit.π terminalCospan j) := (weakEquivalences SSet.{0}).comp_mem _ _
          ((weakEquivalence_iff _).1 h)
          ((weakEquivalences SSet.{0}).of_isIso (limit.π terminalCospan j))
    have hEq : endpointCospanReplacement.comparison c ≫ limit.π terminalCospan j =
        SSet.stdSimplex.isTerminalObj₀.from c.pt := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq] at hcomp
    exact hcomp
  obtain ⟨x⟩ := hc'.nonempty
  exact cone_vertex_false c x

/-- No morphism into the actual right Kan extension of the endpoint cospan
exhibits its source as a homotopy right Kan extension, for any injectively
fibrant replacement of the original cospan. -/
theorem no_weak_ran_comparison_endpointCospan (G : Discrete (PUnit : Type) ⥤ SSet.{0})
    (η : G ⟶ toPoint.ran.obj endpointCospan) (R : InjectiveFibrantReplacement endpointCospan) :
    ¬ diagramWeakEquivalences _ SSet.{0} (η ≫ toPoint.ran.map R.hom) := by
  intro h
  let e := toPoint.ranCompLimIso (H := SSet.{0})
  let g : limit G ⟶ limit endpointCospan := limMap η ≫ e.hom.app endpointCospan
  let c := (limit.cone endpointCospan).extend g
  apply no_homotopyLimit_endpointCospan c
  refine ⟨R, ?_⟩
  have hc : R.comparison c = limMap (η ≫ toPoint.ran.map R.hom) ≫ e.hom.app R.diagram := by
    have hcomp : R.comparison c = g ≫ limMap R.hom := by
      apply limit.hom_ext
      intro j
      simp [InjectiveFibrantReplacement.comparison, c]
    rw [hcomp]
    dsimp only [g]
    change limMap η ≫ e.hom.app endpointCospan ≫ limMap R.hom = _
    have he : e.hom.app endpointCospan ≫ limMap R.hom =
        limMap (toPoint.ran.map R.hom) ≫ e.hom.app R.diagram :=
      (e.hom.naturality R.hom).symm
    rw [he, ← Category.assoc]
    exact congrArg (· ≫ e.hom.app R.diagram) (lim.map_comp η (toPoint.ran.map R.hom)).symm
  rw [hc]
  let t : Discrete (PUnit : Type) := ⟨PUnit.unit⟩
  let initial : IsInitial t := IsInitial.ofUniqueHom (fun j ↦ eqToHom (Subsingleton.elim t j))
    (fun _ _ ↦ Subsingleton.elim _ _)
  have hG := isIso_π_of_isInitial initial G
  have hR := isIso_π_of_isInitial initial (toPoint.ran.obj R.diagram)
  let k := η ≫ toPoint.ran.map R.hom
  have hk : WeakEquivalence (k.app t) := (weakEquivalence_iff _).2 (h t)
  have he : WeakEquivalence (limMap k ≫ limit.π (toPoint.ran.obj R.diagram) t) := by
    rw [limMap_π]
    infer_instance
  have : WeakEquivalence (limMap k) := weakEquivalence_of_postcomp (limMap k)
    (limit.π (toPoint.ran.obj R.diagram) t)
  infer_instance

end

end HigherToposTheory.HomotopyRightKanReplacement
