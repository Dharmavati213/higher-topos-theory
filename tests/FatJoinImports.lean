module

import HigherToposTheory.Chapter4.FatJoin

/-!
Narrow-import witnesses for HTT Definition 4.2.1.1. Run with
`lake env lean -DwarningAsError=true tests/FatJoinImports.lean` after building the Book.

The module alone supplies the fat join with its three-piece universal property, functoriality,
the comparison with the join and its naturality, the identification with the shared point fat
join, and invariance under categorical equivalences. This file is itself a module, so it sees
only what the module exports.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinImportTests

noncomputable section

example (X Y : SSet.{u}) : fatJoin X Y = fatJoinBifunctor.obj (X, Y) := rfl

example (X Y : SSet.{u}) : SSet.ι₀ ≫ fatJoinCylinder X Y = fst X Y ≫ fatJoinInl X Y :=
  ι₀_fatJoinCylinder X Y

example (X Y : SSet.{u}) : SSet.ι₁ ≫ fatJoinCylinder X Y = snd X Y ≫ fatJoinInr X Y :=
  ι₁_fatJoinCylinder X Y

example {X Y Z : SSet.{u}} {φ ψ : fatJoin X Y ⟶ Z}
    (hl : fatJoinInl X Y ≫ φ = fatJoinInl X Y ≫ ψ)
    (hc : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ)
    (hr : fatJoinInr X Y ≫ φ = fatJoinInr X Y ≫ ψ) : φ = ψ :=
  fatJoin.hom_ext hl hc hr

example {X Y X' Y' X'' Y'' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y'') :
    fatJoin.map (f ≫ f') (g ≫ g') = fatJoin.map f g ≫ fatJoin.map f' g' :=
  fatJoin.map_comp f g f' g'

example (X Y : SSet.{u}) : fatJoinInl X Y ≫ fatJoinComparison X Y = simplicialJoinInl X Y :=
  fatJoinInl_comparison X Y

example (X Y : SSet.{u}) : fatJoinInr X Y ≫ fatJoinComparison X Y = simplicialJoinInr X Y :=
  fatJoinInr_comparison X Y

example {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f g ≫ fatJoinComparison X' Y' =
      fatJoinComparison X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) :=
  fatJoinComparison_naturality f g

example (T : SSet.{u}) : categoricalEquivalences (fatJoinComparison Δ[0] T) :=
  categoricalEquivalences_fatJoinComparison_point T

example (X Y : SSet.{u}) : Mono (fatJoinUpperEnd X Y) := inferInstance

example {X Y X' Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : categoricalEquivalences f)
    (hg : categoricalEquivalences g) : categoricalEquivalences (fatJoin.map f g) :=
  categoricalEquivalences_fatJoin_map hf hg

end

end FatJoinImportTests

#print axioms HigherToposTheory.fatJoin.hom_ext
#print axioms HigherToposTheory.fatJoin.map_comp
#print axioms HigherToposTheory.fatJoinComparison_naturality
#print axioms HigherToposTheory.fatJoinPointIso_hom_comp_pointFatJoinComparison
#print axioms HigherToposTheory.categoricalEquivalences_fatJoinComparison_point
#print axioms HigherToposTheory.categoricalEquivalences_fatJoin_map
#print axioms HigherToposTheory.isCategoricalEquivalence_fatJoin_map
