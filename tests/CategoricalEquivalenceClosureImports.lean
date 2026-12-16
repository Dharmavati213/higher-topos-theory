import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

/-!
Narrow-import API checks for the closure properties of the categorical equivalences of HTT
Definition 1.1.5.14 and for HTT Lemma 2.2.5.2. Run with
`lake env lean -DwarningAsError=true tests/CategoricalEquivalenceClosureImports.lean`
after building the Book.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace CategoricalEquivalenceClosureImportTests

variable {X Y Z : SSet.{u}}

/-! Isomorphisms and two-out-of-three. -/

example (f : X ⟶ Y) [IsIso f] : SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.IsCategoricalEquivalence.of_isIso f

example (X : SSet.{u}) : SimplicialMap.IsCategoricalEquivalence (𝟙 X) :=
  SimplicialMap.IsCategoricalEquivalence.id X

example {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (f ≫ g) :=
  hf.comp hg

example {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hfg : SimplicialMap.IsCategoricalEquivalence (f ≫ g)) :
    SimplicialMap.IsCategoricalEquivalence g :=
  hf.of_precomp hfg

example {f : X ⟶ Y} {g : Y ⟶ Z} (hg : SimplicialMap.IsCategoricalEquivalence g)
    (hfg : SimplicialMap.IsCategoricalEquivalence (f ≫ g)) :
    SimplicialMap.IsCategoricalEquivalence f :=
  hg.of_postcomp hfg

example {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalEquivalence f) :
    (SSet.mapHomotopyCategory f).IsEquivalence :=
  hf.isEquivalence_mapHomotopyCategory

/-! Lemma 2.2.5.2. -/

example {A B : SSet.{u}} {i : A ⟶ B} (hi : SSet.innerAnodyneExtensions i) :
    SimplicialMap.IsCategoricalEquivalence i :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hi

/-! Quasicategory replacement. -/

example (X : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (SSet.quasicategoryReplacementUnit.app X) :=
  SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit X

example (f : X ⟶ Y) : SimplicialMap.IsCategoricalEquivalence f ↔
    SimplicialMap.IsCategoricalEquivalence (SSet.quasicategoryReplacement.map f) :=
  SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map f

end CategoricalEquivalenceClosureImportTests
