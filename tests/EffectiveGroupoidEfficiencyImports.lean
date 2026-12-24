module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

universe u

#check effectiveGroupoidCospanCone_apex
#check effectiveGroupoidCospanCone_baseVertex
#check effectiveGroupoidMatchingMap
#check exists_effectiveGroupoidMatchingMap_into_product
#check effectiveGroupoidsAreEfficient_iff

example {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (h : EffectiveGroupoidsAreNEfficient C n) :
    ∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f :=
  (categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient n).2 h

open scoped Simplicial
open LeanFormalizations.Quasicategories in
example {C : SSet.{u}} [C.Quasicategory] (V : AugmentedSimplicialObjectIn C)
    (x : C _⦋0⦌) (Q : simplicialLeftCone endpointPair.{u} ⟶ C)
    (hQ : simplicialLeftConeDiagram.app endpointPair ≫ Q =
      SSet.const (V.app (Opposite.op ⦋0⦌) (augmentedSimplexVertex 0))) (hLim : IsLimitDiagram Q) :
    let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    ∃ m : sectionSpace p (effectiveGroupoidCospanCone V) ⟶ sectionSpace p Q,
      m ≫ effectiveGroupoidProductSectionCoordinates V x Q hQ =
        effectiveGroupoidMatchingMapAtDegreeZero V x := by
  obtain ⟨m, hm, _⟩ := exists_effectiveGroupoidMatchingMap_into_product V x Q hQ hLim
  exact ⟨m, hm⟩
