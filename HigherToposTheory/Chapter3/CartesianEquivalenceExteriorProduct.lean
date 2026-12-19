module

public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import HigherToposTheory.Chapter3.CartesianStrongInverse
public import HigherToposTheory.Chapter3.MarkedExteriorProductHomotopy
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

/-!
# Exterior products of Cartesian equivalences

The reduction in [HTT Proposition 3.1.4.2, printed p. 161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=179)
uses strong inverses between naturally marked Cartesian fibrations and
cancels the products of the marked-anodyne comparison maps.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MorphismProperty

universe u

namespace HigherToposTheory.MarkedSSet

variable {S T : SSet.{u}} {A B : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}

/-- Exterior product preserves Cartesian equivalences between naturally marked
Cartesian fibrations. The fixed marked factor over the second base is arbitrary. -/
theorem isCartesianEquivalence_exteriorProduct_of_natural (Z : MarkedSSetOver T)
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q}
    (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence ((exteriorProduct Z).map f) := by
  obtain ⟨r, hA, hB⟩ := exists_strongInverse_of_isCartesianEquivalence hp hq hf
  let F := exteriorProduct (S := S) Z
  apply isCartesianEquivalence_of_strongInverse (F.map f) (F.map r)
  · rw [← F.map_comp, ← F.map_id]
    exact stronglyHomotopic_exteriorProduct Z hA
  · rw [← F.map_comp, ← F.map_id]
    exact stronglyHomotopic_exteriorProduct Z hB

/-- Given a comparison square with marked-anodyne maps into naturally marked
Cartesian fibrations, exterior product preserves the original Cartesian equivalence. -/
theorem isCartesianEquivalence_exteriorProduct_of_markedAnodyne_square (Z : MarkedSSetOver T)
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {X Y : MarkedSSetOver S} {f : X ⟶ Y}
    {iX : X ⟶ MarkedSSetOver.mk (natural p hp) p}
    {iY : Y ⟶ MarkedSSetOver.mk (natural q hq) q}
    {g : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q}
    (sq : CommSq iX f g iY) (hiX : markedAnodyne iX.left) (hiY : markedAnodyne iY.left)
    (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence ((exteriorProduct Z).map f) := by
  let W := cartesianEquivalences S
  have hg : W g := W.of_precomp iX g (isCartesianEquivalence_of_markedAnodyne iX hiX)
    (sq.w.symm ▸ W.comp_mem f iY hf (isCartesianEquivalence_of_markedAnodyne iY hiY))
  let F := exteriorProduct (S := S) Z
  let V := cartesianEquivalences (S ⊗ T)
  have hFiX : V (F.map iX) :=
    isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_whiskerRight hiX Z.left)
  have hFiY : V (F.map iY) :=
    isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_whiskerRight hiY Z.left)
  have hFg : V (F.map g) := isCartesianEquivalence_exteriorProduct_of_natural Z hp hq hg
  have mappedSquare : F.map iX ≫ F.map g = F.map f ≫ F.map iY := by
    simpa only [Functor.map_comp] using congrArg (fun k ↦ F.map k) sq.w
  exact V.of_postcomp (F.map f) (F.map iY) hFiY
    (mappedSquare ▸ V.comp_mem (F.map iX) (F.map g) hFiX hFg)

end HigherToposTheory.MarkedSSet
