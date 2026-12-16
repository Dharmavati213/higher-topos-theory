module
import HigherToposTheory.Chapter4.NecklaceColimit

/-!
Narrow-import witnesses for the identification of the necklace simplicial category with the
coherent realization. Run with
`lake env lean -DwarningAsError=true tests/NecklaceColimitImports.lean` after building the Book.

The module alone supplies the comparison `φ : 𝓗 ⟶ C`, its inverse `ψ`, the natural isomorphism
and the colimit form of the coherent homs. This file is itself a module, so it sees only what the
module exports. The examples are the uses planned downstream (units F2, G and H2 of tracker
#1871): the canonical cocone (F2 and H2), its colimit property (G), and the exposed definitions.
-/

open CategoryTheory Limits Opposite SSet EnrichedCategory
open HigherToposTheory HigherToposTheory.NecklaceShape
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap vertex)
open scoped Simplicial

universe u

namespace NecklaceColimitImportTests
noncomputable section

variable (K : SSet.{u})

/-! ### The canonical cocone -/

example (a b : K _⦋0⦌) :
    (necklaceHomCocone K a b).pt =
      realizedHom coherentRealization coherentRealizationVerticesIso a b :=
  rfl

example (a b : K _⦋0⦌) (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    (necklaceHomCocone K a b).ι.app x =
      realizedHomMap coherentRealization coherentRealizationVerticesIso x.arrow.hom
        x.arrow.map_src x.arrow.map_tgt :=
  rfl

example (a b : K _⦋0⦌) :
    necklaceHomToRealized K a b = colimit.desc _ (necklaceHomCocone K a b) :=
  rfl

example (a b : K _⦋0⦌) : IsColimit (necklaceHomCocone K a b) :=
  isColimitNecklaceHomCocone K a b

example (a b : K _⦋0⦌) : IsIso (necklaceHomToRealized K a b) :=
  inferInstance

/-! ### The comparison and its inverse -/

example (a : K _⦋0⦌) :
    (necklaceHomToCoherent K).obj a = vertex coherentRealization coherentRealizationVerticesIso a :=
  rfl

example : necklaceHomCategoryToCoherent.{u}.app K = necklaceHomToCoherent K :=
  rfl

example : necklaceHomCategoryIso.{u}.hom = necklaceHomCategoryToCoherent :=
  rfl

example : necklaceHomCategoryIso.{u}.inv = coherentToNecklaceHomCategory :=
  rfl

example : coherentToNecklaceHomCategory.{u} ≫ necklaceHomCategoryToCoherent = 𝟙 _ :=
  coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent

example : necklaceHomToCoherent K ≫ coherentToNecklaceHomCategory.app K = 𝟙 _ :=
  necklaceHomToCoherent_comp_coherentToNecklaceHomCategory_app

example (a : K _⦋0⦌) :
    (coherentToNecklaceHomCategory.app K).obj
      (vertex coherentRealization coherentRealizationVerticesIso a) = a :=
  coherentToNecklaceHomCategory_app_obj a

/-! ### Standard simplices -/

example (n : ℕ) (i j : Fin (n + 1)) (h : i ≤ j) :
    (intervalNecklace.{u} i j h).shape = simplexShape ((j : ℕ) - i) :=
  rfl

example (n : ℕ) (i j : Fin (n + 1)) (h : i ≤ j) : IsTerminal (intervalNecklace.{u} i j h) :=
  isTerminalIntervalNecklace i j h

example (m : ℕ) : (simplexShape.{u} m).dim = m :=
  dim_simplexShape m

example (n : SimplexCategory) : IsIso (necklaceHomToCoherent (stdSimplex.{u}.obj n)) :=
  inferInstance

end

end NecklaceColimitImportTests
