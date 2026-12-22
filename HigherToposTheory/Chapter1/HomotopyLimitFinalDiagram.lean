module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Homotopy limits of diagrams with a final object

[HTT Lemma A.3.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=919),
April 9, 2017, printed pp. 901–902.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

universe u v w z

noncomputable section

variable {J : Type u} [Category.{v} J] {A : Type w} [Category.{z} A]
  {j₀ : J} {F : J ⥤ A}

/-- Extend a map out of the value at the final object to a map of diagrams. -/
@[expose] def toConstOfIsTerminal (h : IsTerminal j₀) {Y : A} (f : F.obj j₀ ⟶ Y) :
    F ⟶ (Functor.const J).obj Y :=
  ((coconeOfDiagramTerminal h F).extend f).ι

private def evaluationAtTerminalAdjunction (h : IsTerminal j₀) :
    (evaluation J A).obj j₀ ⊣ Functor.const J :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G Y ↦
        { toFun := toConstOfIsTerminal h
          invFun := fun τ ↦ τ.app j₀
          left_inv := fun f ↦ by
            change G.map (h.from j₀) ≫ f = f
            simp
          right_inv := fun τ ↦ by
            ext j
            change G.map (h.from j) ≫ τ.app j₀ = τ.app j
            simp }
      homEquiv_naturality_left_symm := by
        intros
        rfl
      homEquiv_naturality_right := by
        intro G Y Y' f g
        ext j
        exact (Category.assoc (G.map (h.from j)) f g).symm }

variable [ModelCategory A]

/-- Over an index category with a final object, a constant diagram at a
fibrant value is injectively fibrant. -/
theorem isInjectivelyFibrant_const_of_isTerminal (h : IsTerminal j₀) (Y : A) [IsFibrant Y] :
    IsInjectivelyFibrant ((Functor.const J).obj Y) := by
  let terminalDiagram := Functor.isTerminalConst J (terminalIsTerminal (C := A))
  change injectiveFibrations J A (terminalDiagram.from _)
  rw [terminalDiagram.hom_ext (terminalDiagram.from _)
    ((Functor.const J).map (terminal.from Y))]
  apply (injectiveFibrations_iff _).2
  intro G H i hi hw
  apply ((evaluationAtTerminalAdjunction h).hasLiftingProperty_iff i (terminal.from Y)).1
  have hi' : trivialCofibrations A (i.app j₀) := ⟨hi j₀, hw j₀⟩
  exact hasLiftingProperty_of_wfs _ _ hi' (mem_fibrations _)

/-- A fibrant replacement of the value at the final object gives a constant
injectively fibrant replacement of the original diagram. -/
@[expose] def injectiveFibrantReplacementOfIsTerminal (h : IsTerminal j₀) (c : Cone F)
    (hc : ∀ j, WeakEquivalence (c.π.app j)) {Y : A} (f : F.obj j₀ ⟶ Y)
    [WeakEquivalence f] [IsFibrant Y] : InjectiveFibrantReplacement F where
  diagram := (Functor.const J).obj Y
  hom := toConstOfIsTerminal h f
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun j ↦ by
    have := hc j
    have := hc j₀
    have step : WeakEquivalence (F.map (h.from j)) :=
      weakEquivalence_of_precomp_of_fac (c.w (h.from j))
    change WeakEquivalence (F.map (h.from j) ≫ f)
    infer_instance
  fibrant := isInjectivelyFibrant_const_of_isTerminal h Y

/-- Projecting the actual replacement comparison to the final object gives
the supplied cone's final leg followed by its fibrant replacement map. -/
theorem injectiveFibrantReplacementOfIsTerminal_comparison_π [HasLimitsOfShape J A]
    (h : IsTerminal j₀) (c : Cone F) (hc : ∀ j, WeakEquivalence (c.π.app j))
    {Y : A} (f : F.obj j₀ ⟶ Y) [WeakEquivalence f] [IsFibrant Y] :
    let R := injectiveFibrantReplacementOfIsTerminal h c hc f
    R.comparison c ≫ limit.π R.diagram j₀ = c.π.app j₀ ≫ f := by
  change limit.lift ((Functor.const J).obj Y) ((Cone.postcompose (toConstOfIsTerminal h f)).obj c) ≫
    limit.π ((Functor.const J).obj Y) j₀ = c.π.app j₀ ≫ f
  rw [limit.lift_π]
  change c.π.app j₀ ≫ (F.map (h.from j₀) ≫ f) = c.π.app j₀ ≫ f
  simp

/-- A supplied cone of weak equivalences over a category with a final object
is a homotopy-limit cone. -/
theorem isHomotopyLimit_of_isTerminal [HasLimitsOfShape J A] (h : IsTerminal j₀) (c : Cone F)
    (hc : ∀ j, WeakEquivalence (c.π.app j)) : IsHomotopyLimit c := by
  let d := factorizationData (trivialCofibrations A) (fibrations A) (terminal.from (F.obj j₀))
  have : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  have : IsFibrant d.Z := (fibration_iff _).2 (by
    rw [Subsingleton.elim (terminal.from d.Z) d.p]
    exact d.hp)
  let R := injectiveFibrantReplacementOfIsTerminal h c hc d.i
  have (j k : J) (g : j ⟶ k) : IsIso (((Functor.const J).obj d.Z).map g) := by
    rw [Functor.const_obj_map]
    exact IsIso.id d.Z
  have : IsIso (limit.π R.diagram j₀) :=
    isIso_π_of_isTerminal h ((Functor.const J).obj d.Z)
  refine ⟨R, (weakEquivalence_postcomp_iff (R.comparison c) (limit.π R.diagram j₀)).1 ?_⟩
  rw [injectiveFibrantReplacementOfIsTerminal_comparison_π h c hc d.i]
  change WeakEquivalence (c.π.app j₀ ≫ d.i)
  have : WeakEquivalence (c.π.app j₀) := hc j₀
  infer_instance

/-- **HTT Lemma A.3.6.13** for the supplied map into the original limit.
Local presentability supplies the ordinary limits in the statement. -/
theorem isHomotopyLimit_limitMap_of_isTerminal {C : Type u} [SmallCategory C]
    [IsLocallyPresentable.{u} A] {C₀ : C} (h : IsTerminal C₀) {G : C ⥤ A} {X : A} :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := A)
    ∀ α : X ⟶ limit G, (∀ j, WeakEquivalence (α ≫ limit.π G j)) →
      IsHomotopyLimit ((limit.cone G).extend α) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  exact fun α hα ↦ isHomotopyLimit_of_isTerminal h ((limit.cone G).extend α) hα

end

end HigherToposTheory
