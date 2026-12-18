import HigherToposTheory.Chapter3.MarkedSmallObject

/-!
Import checks for the small object argument for marked anodyne maps (HTT Remark
3.1.1.3, last clause) and Corollary 3.1.1.7.
See `Examples/MarkedSmallObject.lean` for witnesses.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe w u

namespace MarkedSmallObjectImportTests

noncomputable section

example (X : SSet.{u}) [X.Finite] : Countable X.S := inferInstance

example {ι : Type u} (K : ι → SSet.{u}) :
    markedAnodyneGeneratorsOf K = innerHornGenerators ⊔ lastHornGenerators ⊔
      compositionGenerators ⊔ ofHoms fun i ↦ flatToSharp.app (K i) :=
  rfl

example {ι : Type u} (K : ι → SSet.{u}) : IsSmall.{u} (markedAnodyneGeneratorsOf K) :=
  inferInstance

example {ι : Type u} (K : ι → SSet.{u}) [∀ i, Countable (K i).S] :
    HasSmallObjectArgument.{u} (markedAnodyneGeneratorsOf K) :=
  inferInstance

example : HasFunctorialFactorization markedAnodyne.{u} markedAnodyne.{u}.rlp := inferInstance

end

end MarkedSmallObjectImportTests

example : List Lean.Name := [
  ``HigherToposTheory.weakSaturation_eq_llp_rlp,
  ``HigherToposTheory.MarkedSSet.exists_marked_of_isColimit,
  ``HigherToposTheory.MarkedSSet.isCardinalPresentable_of_hasCardinalLT_marked,
  ``HigherToposTheory.MarkedSSet.isCardinalPresentable_of_hasCardinalLT,
  ``HigherToposTheory.MarkedSSet.isCardinalPresentable_of_countable,
  ``HigherToposTheory.MarkedSSet.isCardinalPresentable_of_markedAnodyneGeneratorsOf,
  ``HigherToposTheory.MarkedSSet.isCardinalForSmallObjectArgument_markedAnodyneGeneratorsOf,
  ``HigherToposTheory.MarkedSSet.llp_rlp_markedAnodyneGeneratorsOf,
  ``HigherToposTheory.MarkedSSet.exists_hasSmallObjectArgument_weakSaturation_eq_markedAnodyne,
  ``HigherToposTheory.MarkedSSet.llp_rlp_markedAnodyne,
  ``HigherToposTheory.MarkedSSet.llp_rlp_markedAnodyneGenerators,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_iff_forall_cartesianConditions]
