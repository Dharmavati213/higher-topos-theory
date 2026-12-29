module

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

private abbrev Interval : SSet.{0} := Δ[1]
private abbrev B : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private abbrev L := simplicialGeometricWeakEquivalences.{0}.Q

private def constantMap (b : Bool) : Interval ⟶ B := SSet.const b

private def componentValue : B.π₀ → Bool :=
  π₀.lift (fun x ↦ x) (fun _ _ e ↦ by
    have h₀ := e.src_eq
    have h₁ := e.tgt_eq
    change e.edge = _ at h₀ h₁
    exact h₀.symm.trans h₁)

-- The test source is the walking arrow, which has no inverse for its nonidentity edge.
example : ¬ Interval.KanComplex := not_kanComplex_stdSimplex_one

-- The two constant maps are distinguished even after localization.
private theorem localized_constants_ne : L.map (constantMap false) ≠ L.map (constantMap true) := by
  intro h
  let F := Localization.lift π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components L
  let e := Localization.fac π₀Functor simplicialGeometricWeakEquivalences_invertedBy_components L
  have hf : (L ⋙ F).map (constantMap false) = (L ⋙ F).map (constantMap true) :=
    congrArg F.map h
  have hπ : π₀Functor.map (constantMap false) = π₀Functor.map (constantMap true) := by
    apply (cancel_epi (e.hom.app Interval)).1
    simpa only [← e.hom.naturality] using congrArg (· ≫ e.hom.app B) hf
  let v : Interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hBool : false = true :=
    congrArg (fun k : Interval.π₀ ⟶ B.π₀ ↦ componentValue (k (π₀.mk v))) hπ
  cases hBool

example :
    (simplicialHomotopyClassesEquivLocalizedHom L Interval B).symm (L.map (constantMap false)) ≠
      (simplicialHomotopyClassesEquivLocalizedHom L Interval B).symm (L.map (constantMap true)) :=
  fun h ↦ localized_constants_ne
    ((simplicialHomotopyClassesEquivLocalizedHom L Interval B).symm.injective h)

example :
    ¬ Nonempty (SSet.Homotopy (constantMap false) (constantMap true)) :=
  fun h ↦ localized_constants_ne
    ((map_into_kan_eq_iff_homotopy_of_geometric_localization L _ _).2 h)
