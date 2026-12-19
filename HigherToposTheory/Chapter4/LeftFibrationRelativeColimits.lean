module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter4.RelativeColimits
public import LeanFormalizations.Quasicategories.LeftRightFibrations

import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
# Relative colimits over left fibrations

[HTT Lemma 4.4.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=315)
(April 9, 2017, printed pp. 297–298, PDF pp. 315–316). If `K` is weakly
contractible, its inclusion into its right cone is a monomorphism between
weakly contractible simplicial sets, hence Kan anodyne. The shared relative
undercategory lifting theorem applies to this inclusion and the given left
fibration. It makes the relative comparison for every original cone a
trivial Kan fibration.
-/

public section

open CategoryTheory
open LeanFormalizations.Quasicategories (leftFibrations mono_rightConeInclusion
  anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map
  rlp_monomorphisms_joinExtensionsRelativeComparison_of_anodyne)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- HTT Lemma 4.4.2.8. Every cone on a weakly contractible simplicial set is an
`f`-colimit diagram when `f` is a left fibration. The assertion holds for
arbitrary simplicial sets `C` and `D`. -/
theorem isRelativeColimitDiagram_of_leftFibrations {K C D : SSet.{u}} (f : C ⟶ D)
    (hf : leftFibrations f) (hK : IsWeaklyContractible K)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : IsRelativeColimitDiagram f p := by
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  have : Mono i := mono_rightConeInclusion K
  have hi : SSet.anodyneExtensions i :=
    anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map i
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences i
        (simplicialGeometricWeakEquivalences_of_isWeaklyContractible i hK
          (isWeaklyContractible_simplicialRightCone K)))
  exact (isRelativeColimitDiagram_iff_shared f p).2
    (rlp_monomorphisms_joinExtensionsRelativeComparison_of_anodyne i hi p f hf)

/-- HTT Lemma 4.4.2.8 with the Book left-fibration predicate. -/
theorem isRelativeColimitDiagram_of_isLeftFibration {K C D : SSet.{u}} (f : C ⟶ D)
    (hf : IsLeftFibration f) (hK : IsWeaklyContractible K)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : IsRelativeColimitDiagram f p :=
  isRelativeColimitDiagram_of_leftFibrations f ((isLeftFibration_iff_leftFibrations f).1 hf) hK p

end HigherToposTheory
