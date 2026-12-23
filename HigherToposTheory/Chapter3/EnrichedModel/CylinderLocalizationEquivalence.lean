module

public import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.TrivialFibrationArrows
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.EnrichedDiagramModels
import HigherToposTheory.Chapter1.EnrichedDiagramQuillenPostcomposition

/-!
# The localized mapping cylinder
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory MonoidalClosed.enrichedOrdinaryCategorySelf

section HomotopicMonomorphisms

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]

/-- The functor is a monomorphism in the homotopy category of `V` on the mapping object
from `x` to `y`. -/
private def HoMono {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (x y : C) : Prop :=
  Mono ((weakEquivalences V).Q.map (F.map x y))

private theorem HoMono.of_comp {C D E : EnrichedCat.{w, u, w} V} {F : C ⟶ D} {G : D ⟶ E}
    {x y : C} (h : HoMono (F ≫ G) x y) : HoMono F x y := by
  have h' : Mono ((weakEquivalences V).Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y))) := h
  rw [Functor.map_comp] at h'
  exact mono_of_mono _ ((weakEquivalences V).Q.map (G.map (F.obj x) (F.obj y)))

private theorem HoMono.comp {C D E : EnrichedCat.{w, u, w} V} {F : C ⟶ D} {G : D ⟶ E}
    {x y : C} (h : HoMono F x y) (h' : HoMono G (F.obj x) (F.obj y)) : HoMono (F ≫ G) x y := by
  have : Mono ((weakEquivalences V).Q.map (F.map x y)) := h
  have : Mono ((weakEquivalences V).Q.map (G.map (F.obj x) (F.obj y))) := h'
  change Mono ((weakEquivalences V).Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y)))
  rw [Functor.map_comp]
  infer_instance

private theorem hoMono_of_weakEquivalence {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (x y : C)
    [WeakEquivalence (F.map x y)] : HoMono F x y := by
  have : IsIso ((weakEquivalences V).Q.map (F.map x y)) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  exact inferInstanceAs (Mono ((weakEquivalences V).Q.map (F.map x y)))

private theorem HoMono.of_comp_left {C D E : EnrichedCat.{w, u, w} V} {F : C ⟶ D} {G : D ⟶ E}
    {x y : C} [WeakEquivalence (F.map x y)] (h : HoMono (F ≫ G) x y) :
    HoMono G (F.obj x) (F.obj y) := by
  have : IsIso ((weakEquivalences V).Q.map (F.map x y)) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  have h' : Mono ((weakEquivalences V).Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y))) := h
  rw [Functor.map_comp] at h'
  exact (mono_isIso_comp_iff _ _).1 h'

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w, u, w} V)]
  (hC : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V)
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)

include hW in
private theorem weakEquivalence_map {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D)
    [WeakEquivalence F] (x y : C) : WeakEquivalence (F.map x y) :=
  (show enrichedWeakEquivalences V F from hW ▸ (weakEquivalence_iff F).1 inferInstance).1 x y

include hC hW in
private theorem HoMono.of_map_eq {C D : EnrichedCat.{w, u, w} V} {F G : C ⟶ D}
    (h : (toHoEnrichedCat V).map F = (toHoEnrichedCat V).map G) {x y : C} (hF : HoMono F x y) :
    HoMono G x y := by
  let L := toHoEnrichedCat V
  let R := factorizationData (cofibrations _) (trivialFibrations _) (initial.to C)
  have : Cofibration R.i := (cofibration_iff _).2 R.hi
  have : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
  have : IsCofibrant R.Z := (isCofibrant_iff_of_isInitial R.i initialIsInitial).2 inferInstance
  let S := factorizationData (trivialCofibrations _) (fibrations _) (terminal.from D)
  have : Fibration S.p := (fibration_iff _).2 S.hp
  have : WeakEquivalence S.i := (weakEquivalence_iff _).2 S.hi.2
  have : IsFibrant S.Z := (isFibrant_iff_of_isTerminal S.p terminalIsTerminal).2 inferInstance
  have hs : Function.Surjective R.p.obj := by
    refine ((enrichedCells_rlp_iff R.p).1 ?_).1
    have hp := R.hp
    rw [← cofibrations_rlp, hC] at hp
    exact antitone_rlp (le_llp_rlp _) _ hp
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  have h' : L.map (R.p ≫ F ≫ S.i) = L.map (R.p ≫ G ≫ S.i) := by
    simp only [L.map_comp]
    rw [show L.map F = L.map G from h]
  obtain ⟨P, ⟨H⟩⟩ := (RightHomotopyRel.iff_map_eq L).2 h'
  have := weakEquivalence_map hW R.p x y
  have h₀ : HoMono (H.h ≫ P.p₀) x y := by
    rw [H.h₀]
    have := weakEquivalence_map hW S.i (F.obj (R.p.obj x)) (F.obj (R.p.obj y))
    exact (hoMono_of_weakEquivalence R.p x y).comp (hF.comp (hoMono_of_weakEquivalence S.i _ _))
  have h₁ : HoMono (H.h ≫ P.p₁) x y := by
    have := weakEquivalence_map hW P.p₁ (H.h.obj x) (H.h.obj y)
    exact h₀.of_comp.comp (hoMono_of_weakEquivalence P.p₁ _ _)
  rw [H.h₁] at h₁
  exact h₁.of_comp_left.of_comp

end HomotopicMonomorphisms

end

end HigherToposTheory.EnrichedModel
