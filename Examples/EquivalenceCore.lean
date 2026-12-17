import HigherToposTheory.Chapter1.EquivalenceCore

/-! Witnesses for the equivalence core of HTT 1.2.5.3. -/

open CategoryTheory Opposite HigherToposTheory SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace EquivalenceCoreTests

-- The walking arrow's core keeps both vertices but not the nondegenerate edge.
example (v : nerve (Fin 2) _⦋0⦌) : v ∈ (equivalenceCore (nerve (Fin 2))).obj (op ⦋0⦌) := by
  intro θ
  have hθ : θ = SimplexCategory.σ 0 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Subsingleton.elim (α := Fin 1) _ _
  subst hθ
  exact ⟨(Edge.InvStruct.invStructId v).ofEq rfl⟩

example : (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge ∉
    (equivalenceCore (nerve (Fin 2))).obj (op ⦋1⦌) := by
  intro hcore
  obtain ⟨I⟩ := hcore (𝟙 ⦋1⦌)
  let inverse : (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).InvStruct :=
    I.ofEq rfl
  exact absurd (leOfHom (nerve.homEquiv inverse.inv)) (by decide)

-- A Kan complex is its own equivalence core.
example (K : SSet.{u}) [K.KanComplex] : equivalenceCore K = ⊤ := by
  refine top_le_iff.mp ?_
  have := range_le_equivalenceCore_of_kanComplex (𝟙 K)
  rwa [Subcomplex.range_eq_top] at this

-- The three parts of the statement.
example (C : SSet.{u}) [C.Quasicategory] := isGreatest_equivalences_equivalenceCore C
example (C : SSet.{u}) [C.Quasicategory] := equivalenceCore_kanComplex C
example (C K : SSet.{u}) [K.KanComplex] := bijective_comp_equivalenceCore_ι C K

end EquivalenceCoreTests
