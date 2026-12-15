import HigherToposTheory.Chapter2.NerveSimplices

/-!
Narrow-import regressions for the low-dimensional simplices of ordinary nerves, which serve
HTT Proposition 2.1.1.3 and Remark 2.4.2.2. The 3-simplices are those of the nerve of the poset
`Fin 4`. Run with `lake env lean -DwarningAsError=true tests/NerveSimplicesImports.lean`
after building the Book.
-/

open CategoryTheory HigherToposTheory NerveSimplices
open scoped Simplicial

namespace NerveSimplicesImportTests

/-- The arrow `i ⟶ j` of the poset `Fin 4`. -/
abbrev arr (i j : Fin 4) (h : i ≤ j := by decide) : i ⟶ j :=
  homOfLE h

/-- The 3-simplex `0 ⟶ 1 ⟶ 2 ⟶ 3` of `N(Fin 4)`. -/
abbrev spine : (Δ[3] : SSet.{0}) ⟶ nerve (Fin 4) :=
  tetrahedron (arr 0 1) (arr 1 2) (arr 2 3)

-- A 3-simplex is determined by the three edges of its spine.
example (f : (0 : Fin 4) ⟶ 1) (g : (1 : Fin 4) ⟶ 2) (h : (2 : Fin 4) ⟶ 3) :
    tetrahedron f g h = spine :=
  tetrahedron_eq_of_edge_eq (congrArg edge (Subsingleton.elim _ _))
    (congrArg edge (Subsingleton.elim _ _)) (congrArg edge (Subsingleton.elim _ _))

-- The faces opposite `1` and `3`, both in the first 3-horn, determine a 3-simplex.
example (t : (Δ[3] : SSet.{0}) ⟶ nerve (Fin 4))
    (h₁ : SSet.stdSimplex.δ (1 : Fin 4) ≫ t = triangle (arr 0 2) (arr 2 3))
    (h₃ : SSet.stdSimplex.δ (3 : Fin 4) ≫ t = triangle (arr 0 1) (arr 1 2)) :
    t = spine :=
  tetrahedron_ext_face023_face012 (h₁.trans (tetrahedron_face023 _ _ _).symm)
    (h₃.trans (tetrahedron_face012 _ _ _).symm)

-- The faces opposite `0` and `2`, both in the last 3-horn, determine a 3-simplex.
example (t : (Δ[3] : SSet.{0}) ⟶ nerve (Fin 4))
    (h₀ : SSet.stdSimplex.δ (0 : Fin 4) ≫ t = triangle (arr 1 2) (arr 2 3))
    (h₂ : SSet.stdSimplex.δ (2 : Fin 4) ≫ t = triangle (arr 0 1) (arr 1 3)) :
    t = spine :=
  tetrahedron_ext_face123_face013 (h₀.trans (tetrahedron_face123 _ _ _).symm)
    (h₂.trans (tetrahedron_face013 _ _ _).symm)

end NerveSimplicesImportTests
