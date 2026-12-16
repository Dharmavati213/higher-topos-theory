import HigherToposTheory

/-!
Root-import regressions for the identification of the necklace simplicial category with the
coherent realization (Dugger–Spivak Proposition 4.3 and Corollary 4.4; hub issue #1923, unit D2
of tracker #1871). Run with `lake env lean -DwarningAsError=true tests/NecklaceColimit.lean` after
building the Book.

* Over `Δ[0]`, the comparison of homs at the unique vertex is an isomorphism and the canonical
  cocone is a colimit.
* Between the endpoints of `Δ[1]`, the interval face is the whole edge, a necklace with one bead,
  and it is terminal.
* The controls in `Δ[2]` (a design note by ochachacha on hub issue #1903): from `1` to `2` the
  terminal necklace is the face `[1, 2]`; from `2` to `1` there are no necklaces and the coherent
  hom is initial and empty; from `1` to `1` the terminal necklace is the point `[1, 1]`. Each
  case goes through `isIso_necklaceHomToRealized_stdSimplex`.
* The comparison is a natural isomorphism `𝓗 ≅ C`, and its inverse is adjunct to `K ⟶ N(𝓗_K)`.
-/

open CategoryTheory Limits SSet Opposite EnrichedCategory
open HigherToposTheory HigherToposTheory.NecklaceShape
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap vertex)
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceColimitTests
noncomputable section

/-! ### The hom over `Δ[0]` -/

/-- The unique vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

-- The comparison of homs at `pt` is an isomorphism.
example : IsIso (necklaceHomToRealized (Δ[0] : SSet.{u}) pt pt) :=
  inferInstance

-- The coherent hom of `Δ[0]` is the colimit over the necklaces in `Δ[0]`.
example : IsColimit (necklaceHomCocone (Δ[0] : SSet.{u}) pt pt) :=
  isColimitNecklaceHomCocone _ pt pt

-- The point necklace `[0, 0]` is terminal.
example : IsTerminal (intervalNecklace.{u} (0 : Fin 1) 0 le_rfl) :=
  isTerminalIntervalNecklace 0 0 le_rfl

example : (intervalNecklace.{u} (0 : Fin 1) 0 le_rfl).shape = nil :=
  rfl

/-! ### The hom between the endpoints of `Δ[1]` -/

/-- The vertex `i` of `Δ[1]`. -/
abbrev w (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

-- The interval face from `0` to `1` is the edge, a necklace with one bead.
example : (intervalNecklace.{u} (0 : Fin 2) 1 (by decide)).shape = bead 1 one_pos :=
  rfl

-- It is terminal among the necklaces in `Δ[1]` from `0` to `1`.
example : IsTerminal (intervalNecklace.{u} (0 : Fin 2) 1 (by decide)) :=
  isTerminalIntervalNecklace 0 1 (by decide)

-- So the comparison of homs is an isomorphism.
example : IsIso (necklaceHomToRealized (Δ[1] : SSet.{u}) (w 0) (w 1)) :=
  isIso_necklaceHomToRealized_of_isTerminal (isTerminalIntervalNecklace 0 1 (by decide))

-- There are no necklaces from `1` to `0`.
example : IsEmpty (ShapedOver necklaceShape (⟨Δ[1], w 1, w 0⟩ : DoublyPointedSSet.{u})) :=
  isEmpty_necklace_stdSimplex (by decide)

/-! ### The controls in `Δ[2]` -/

/-- The vertex `i` of `Δ[2]`. -/
abbrev v (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

-- From `1` to `2`, the terminal necklace is the face `[1, 2]`: the edge with one bead, included
-- by the segment `i ↦ i + 1`.
example : (intervalNecklace.{u} (1 : Fin 3) 2 (by decide)).shape = bead 1 one_pos :=
  rfl

example : (intervalNecklace.{u} (1 : Fin 3) 2 (by decide)).arrow.hom =
    (necklaceSubcomplex (simplexShape.{u} 1).beads).ι ≫
      stdSimplex.map (subinterval 1 1 (by decide)) :=
  rfl

example : IsTerminal (intervalNecklace.{u} (1 : Fin 3) 2 (by decide)) :=
  isTerminalIntervalNecklace 1 2 (by decide)

-- The face `[0, 2]` is all of `Δ[2]`.
example : (intervalNecklace.{u} (0 : Fin 3) 2 (by decide)).shape = bead 2 two_pos :=
  rfl

-- From `2` to `1`, the category of necklaces is empty and the coherent hom is empty.
example : IsEmpty (ShapedOver necklaceShape (⟨Δ[2], v 2, v 1⟩ : DoublyPointedSSet.{u})) :=
  isEmpty_necklace_stdSimplex (by decide)

example :
    IsInitial (realizedHom coherentRealization coherentRealizationVerticesIso (v.{u} 2) (v 1)) :=
  isInitialRealizedHomStdSimplex (by decide)

example (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((realizedHom coherentRealization coherentRealizationVerticesIso (v.{u} 2) (v 1)).obj
      d) :=
  isEmpty_realizedHom_stdSimplex (by decide) d

-- From `1` to `1`, the terminal necklace is the point `[1, 1]`.
example : (intervalNecklace.{u} (1 : Fin 3) 1 le_rfl).shape = nil :=
  rfl

example : IsTerminal (intervalNecklace.{u} (1 : Fin 3) 1 le_rfl) :=
  isTerminalIntervalNecklace 1 1 le_rfl

-- In all three cases the comparison of homs is an isomorphism.
example : IsIso (necklaceHomToRealized (Δ[2] : SSet.{u}) (v 1) (v 2)) :=
  isIso_necklaceHomToRealized_stdSimplex (v 1) (v 2)

example : IsIso (necklaceHomToRealized (Δ[2] : SSet.{u}) (v 2) (v 1)) :=
  isIso_necklaceHomToRealized_stdSimplex (v 2) (v 1)

example : IsIso (necklaceHomToRealized (Δ[2] : SSet.{u}) (v 1) (v 1)) :=
  isIso_necklaceHomToRealized_stdSimplex (v 1) (v 1)

example : IsIso (necklaceHomToRealized (Δ[2] : SSet.{u}) (v 1) (v 1)) :=
  isIso_necklaceHomToRealized_of_isTerminal (isTerminalIntervalNecklace 1 1 le_rfl)

-- `φ_{Δ[2]}` is an isomorphism of simplicial categories.
example : IsIso (necklaceHomToCoherent (Δ[2] : SSet.{u})) :=
  isIso_necklaceHomToCoherent_stdSimplex ⦋2⦌

/-! ### The natural isomorphism -/

example : necklaceHomCategoryIso.{u}.hom = necklaceHomCategoryToCoherent :=
  rfl

example (K : SSet.{u}) : necklaceHomCategoryIso.hom.app K = necklaceHomToCoherent K :=
  rfl

example (K : SSet.{u}) : necklaceHomCategory K ≅ coherentRealization.obj K :=
  necklaceHomCategoryIso.app K

-- `φ_K` is the map of a vertex to its object, and `necklaceHomToRealized` on homs.
example (K : SSet.{u}) (a : K _⦋0⦌) :
    (necklaceHomToCoherent K).obj a = vertex coherentRealization coherentRealizationVerticesIso a :=
  rfl

example (K : SSet.{u}) (a b : K _⦋0⦌) :
    (necklaceHomToCoherent K).map a b = necklaceHomToRealized K a b :=
  rfl

-- The generators map by the canonical legs.
example (K : SSet.{u}) (a b : K _⦋0⦌) (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    colimit.ι (necklaceHomDiagram K a b) x ≫ necklaceHomToRealized K a b =
      realizedHomMap coherentRealization coherentRealizationVerticesIso x.arrow.hom
        x.arrow.map_src x.arrow.map_tgt :=
  ι_necklaceHomToRealized x

-- The inverse on homs, in both orders.
example (K : SSet.{u}) (a b : K _⦋0⦌) :
    necklaceHomToRealized K a b ≫ realizedToNecklaceHom K a b = 𝟙 _ :=
  necklaceHomToRealized_comp_realizedToNecklaceHom a b

example (K : SSet.{u}) (a b : K _⦋0⦌) :
    realizedToNecklaceHom K a b ≫ necklaceHomToRealized K a b = 𝟙 _ :=
  realizedToNecklaceHom_comp_necklaceHomToRealized a b

-- The adjunct `h_K : K ⟶ N(𝓗_K)` of `ψ_K`, followed by `N(φ_K)`, is the unit of `C ⊣ N`.
example (K : SSet.{u}) :
    necklaceNerveMap K ≫ simplicialNerveFunctor.map (necklaceHomToCoherent K) =
      coherentRealizationAdjunction.unit.app K :=
  necklaceNerveMap_comp_map_necklaceHomToCoherent K

/-! ### Coherent homs are colimits over necklaces -/

example (K : SSet.{u}) (a b : K _⦋0⦌) : IsColimit (necklaceHomCocone K a b) :=
  isColimitNecklaceHomCocone K a b

example (K : SSet.{u}) (a b : K _⦋0⦌) :
    (necklaceHomCocone K a b).pt =
      realizedHom coherentRealization coherentRealizationVerticesIso a b :=
  rfl

end

#print axioms isIso_of_bijective_obj
#print axioms ShapedOver.isTerminalMkOfMono
#print axioms isTerminalIntervalNecklace
#print axioms isEmpty_necklace_stdSimplex
#print axioms isInitialRealizedHomStdSimplex
#print axioms isEmpty_realizedHom_stdSimplex
#print axioms isIso_necklaceHomToRealized_stdSimplex
#print axioms isIso_necklaceHomToCoherent_stdSimplex
#print axioms coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent
#print axioms necklaceHomToRealized_comp_realizedToNecklaceHom
#print axioms necklaceHomCategoryIso
#print axioms isIso_necklaceHomToRealized
#print axioms isColimitNecklaceHomCocone
#print axioms necklaceNerveMap_comp_map_necklaceHomToCoherent

end NecklaceColimitTests
