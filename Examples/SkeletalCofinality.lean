import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.LastVertexMap
import HigherToposTheory.Chapter4.SkeletalCofinality

/-!
Examples for cofinality of a natural transformation from its values on simplices
(unit G-U2 of hub tracker #1940).

* The identity transformation of the identity functor.
* The projections `K ⊗ Δ[1] ⟶ K`. They form a natural transformation from `- ⊗ Δ[1]`, which
  preserves colimits and monomorphisms. On a standard simplex, the terminal vertex `{1} ⊆ Δ[1]`
  gives a cofinal map `Δ[n] ⊗ Δ[0] ⟶ Δ[n] ⊗ Δ[1]` whose composite with the projection is an
  isomorphism. So the projection is cofinal at `Δ[n]`, and the theorem makes it cofinal at every
  simplicial set.
* The last-vertex maps `nerve (CategoryOfSimplices K) ⟶ K`, from the hypothesis that they are
  cofinal at every standard simplex.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace SkeletalCofinalityTests
noncomputable section

-- The identity transformation of the identity functor.
example (K : SSet.{u}) : IsCofinal (NatTrans.app (𝟙 (𝟭 SSet.{u})) K) :=
  isCofinal_app_of_isCofinal_app_stdSimplex (fun _ ↦ inferInstance) (𝟙 (𝟭 SSet.{u}))
    (fun _ ↦ isCofinal_of_isIso _) K

/-- The projections `K ⊗ Δ[1] ⟶ K`. -/
abbrev projection : tensorRight (Δ[1] : SSet.{u}) ⟶ 𝟭 SSet.{u} where
  app K := fst K Δ[1]
  naturality _ _ f := whiskerRight_fst f Δ[1]

/-- The projection `X ⊗ Δ[0] ⟶ X` is an isomorphism, since `Δ[0]` is terminal. -/
theorem isIso_fst_stdSimplex_zero (X : SSet.{u}) : IsIso (fst X (Δ[0] : SSet.{u})) :=
  ⟨⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X),
    hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩⟩

theorem isCofinal_projection_stdSimplex (n : ℕ) :
    IsCofinal (projection.app (Δ[n] : SSet.{u})) := by
  have h := isCofinal_terminalEndpoint.{u}.whiskerLeft Δ[n]
  have e : (Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ projection.app (Δ[n] : SSet.{u}) =
      fst (Δ[n] : SSet.{u}) Δ[0] :=
    whiskerLeft_fst _ _
  refine (isCofinal_comp_iff h _).1 ?_
  rw [e]
  -- Instance search misses `IsIso (fst X Δ[0])`: Mathlib indexing quirk, two monoidal structures.
  have := isIso_fst_stdSimplex_zero (Δ[n] : SSet.{u})
  exact isCofinal_of_isIso _

example (K : SSet.{u}) : IsCofinal (fst K (Δ[1] : SSet.{u})) :=
  isCofinal_app_of_isCofinal_app_stdSimplex (fun _ ↦ inferInstance) projection
    isCofinal_projection_stdSimplex K

-- The last-vertex maps are cofinal at every simplicial set if they are at every standard simplex.
example (hbase : ∀ n : ℕ, IsCofinal (categoryOfSimplicesLastVertexNatTrans.{u}.app Δ[n]))
    (K : SSet.{u}) : IsCofinal (categoryOfSimplicesLastVertex K) :=
  isCofinal_app_of_isCofinal_app_stdSimplex (F := categoryOfSimplicesNerve) (fun _ ↦ inferInstance)
    categoryOfSimplicesLastVertexNatTrans hbase K

end

end SkeletalCofinalityTests
