import HigherToposTheory.Chapter4.CoherentDiagramStrictification
import HigherToposTheory.Chapter2.OrdinaryCoherentBase

/-! Rectify the nonmonomorphic diagram that collapses the first edge of the
walking composable pair and retains the second. -/

open CategoryTheory HomotopicalAlgebra Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.CoherentDiagramStrictification

universe u

noncomputable section

private abbrev index : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 3)))

private instance (a b : index.{u}) : (a ⟶[SSet.{u}] b).KanComplex := by
  let A : Type u := (show ULift.{u} (Fin 3) from a) ⟶ (show ULift.{u} (Fin 3) from b)
  let e : (a ⟶[SSet.{u}] b) ≅ (SimplicialObject.const (Type u)).obj A :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro d d' f
      simp only [Iso.refl_hom]
      apply ConcreteCategory.hom_ext
      exact discreteSimplicialHom_restrict f)
  have : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact isFibrant_of_fibration e.hom

private def nerveIso : simplicialNerveFunctor.obj index.{u} ≅ (Δ[2] : SSet.{u}) :=
  (discreteSimplicialNerveIso _).symm ≪≫ (stdSimplex.isoNerve 2).symm

private def collapse : simplicialNerveFunctor.obj index.{u} ⟶ (Δ[1] : SSet.{u}) :=
  nerveIso.hom ≫ stdSimplex.σ (0 : Fin 2)

private def vertex (i : Fin 3) : (simplicialNerveFunctor.obj index.{u}) _⦋0⦌ :=
  nerveIso.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private theorem collapse_vertex (i : Fin 3) :
    collapse.{u}.app (op ⦋0⦌) (vertex i) =
      (stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  have h : nerveIso.{u}.inv ≫ collapse = stdSimplex.σ (0 : Fin 2) := by
    simp [collapse]
  exact congrArg (fun f : (Δ[2] : SSet.{u}) ⟶ Δ[1] ↦
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) h

private theorem vertex_zero_ne_one : vertex.{u} 0 ≠ vertex 1 := by
  intro h
  have : IsIso (nerveIso.{u}.inv.app (op ⦋0⦌)) := (NatTrans.isIso_iff_isIso_app _).1
    (show IsIso nerveIso.{u}.inv from inferInstance) (op ⦋0⦌)
  exact (by decide : (0 : Fin 3) ≠ 1)
    (stdSimplex.obj₀Equiv.symm.injective ((mono_iff_injective _).1 inferInstance h))

private theorem collapse_zero_eq_one :
    collapse.{u}.app (op ⦋0⦌) (vertex 0) = collapse.app (op ⦋0⦌) (vertex 1) := by
  rw [collapse_vertex, collapse_vertex]
  rfl

private theorem collapse_one_ne_two :
    collapse.{u}.app (op ⦋0⦌) (vertex 1) ≠ collapse.app (op ⦋0⦌) (vertex 2) := by
  rw [collapse_vertex, collapse_vertex]
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv h)

example : ¬ Mono collapse.{u} := by
  intro h
  have hmono := (NatTrans.mono_iff_mono_app collapse.{u}).1 h (op ⦋0⦌)
  exact vertex_zero_ne_one ((mono_iff_injective _).1 hmono collapse_zero_eq_one)

example :
    collapse.{u}.app (op ⦋0⦌) (vertex 1) ≠ collapse.app (op ⦋0⦌) (vertex 2) ∧
    ∃ (C : SmallSimplicialCategory.{u}) (_ : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
      (P : index.{u} ⟶ C) (j : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C)
      (e : (functorSimplicialSet (simplicialNerveFunctor.obj index.{u})
        (simplicialNerveFunctor.obj C)) _⦋1⦌),
      SimplicialMap.IsCategoricalEquivalence j ∧
      (functorSimplicialSet _ _).δ 1 e = (functorSimplicialSetVertexEquiv _ _).symm (collapse ≫ j) ∧
      (functorSimplicialSet _ _).δ 0 e = (functorSimplicialSetVertexEquiv _ _).symm (simplicialNerveFunctor.map P) ∧
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' e)) := by
  refine ⟨collapse_one_ne_two, ?_⟩
  obtain ⟨C, hC, P, j, hj, he⟩ := exists_strictCoherentDiagram index.{u} collapse
  have : (simplicialNerveFunctor.obj C).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} C) _ _ hC
  obtain ⟨e, h₀, h₁, hIso⟩ := (areHomotopic_iff_exists_equivalenceEdge _ _).1 he
  exact ⟨C, hC, P, j, e, hj, h₀, h₁, hIso⟩

end

end HigherToposTheory.Examples.CoherentDiagramStrictification
