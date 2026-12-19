module

public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import HigherToposTheory.Chapter3.CartesianStrongInverse
public import HigherToposTheory.Chapter3.MarkedExteriorProductHomotopy
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter3.MarkedAnodyneReplacement

/-!
# Exterior products of Cartesian equivalences

The reduction in [HTT Proposition 3.1.4.2, printed p. 161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=179)
uses strong inverses between naturally marked Cartesian fibrations and
cancels the products of the marked-anodyne comparison maps. The full statement
uses the naturality of the marked-anodyne replacement unit to obtain the
comparison square for an arbitrary map in the marked slice. This application
follows windshower's [checked proof on Hub #2302](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2302#issuecomment-7854184406).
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

private theorem replacementIsoNaturallyMarked (X : MarkedSSetOver S) :
    let Y := (markedAnodyneReplacement S).obj X
    ∃ hp : IsCartesianFibration Y.hom.hom,
      Nonempty (Y ≅ MarkedSSetOver.mk (natural Y.hom.hom hp) Y.hom.hom) := by
  let Y := (markedAnodyneReplacement S).obj X
  obtain ⟨hp, hMark⟩ := markedAnodyneReplacement_exists_eq_natural X
  refine ⟨hp, ⟨Over.isoMk (eqToIso hMark) ?_⟩⟩
  apply MarkedSSet.hom_ext
  have hUnderlying : (eqToHom hMark).hom = 𝟙 Y.left.obj := by
    change MarkedSSet.forget.map (eqToHom hMark) = _
    rw [eqToHom_map]
    rfl
  change (eqToHom hMark).hom ≫ Y.hom.hom = Y.hom.hom
  exact (congrArg (· ≫ Y.hom.hom) hUnderlying).trans (Category.id_comp _)

/-- **HTT Proposition 3.1.4.2.** Exterior product with any fixed marked object over
`T` preserves Cartesian equivalences over `S`. -/
theorem isCartesianEquivalence_exteriorProduct (Z : MarkedSSetOver T)
    {X Y : MarkedSSetOver S} {f : X ⟶ Y} (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence ((exteriorProduct Z).map f) := by
  let F := markedAnodyneReplacement S
  let η := markedAnodyneReplacementUnit S
  obtain ⟨hX, ⟨eX⟩⟩ := replacementIsoNaturallyMarked X
  obtain ⟨hY, ⟨eY⟩⟩ := replacementIsoNaturallyMarked Y
  let iX := η.app X ≫ eX.hom
  let iY := η.app Y ≫ eY.hom
  let g := eX.inv ≫ F.map f ≫ eY.hom
  have sq : CommSq iX f g iY := by
    constructor
    dsimp [iX, iY, g]
    rw [Category.assoc, eX.hom_inv_id_assoc, ← η.naturality_assoc, Functor.id_map]
  have markedUnit (A' : MarkedSSetOver S) {B' : MarkedSSetOver S}
      (e : F.obj A' ≅ B') : markedAnodyne (η.app A' ≫ e.hom).left := by
    let _ : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    exact markedAnodyne.comp_mem _ _ (markedAnodyneReplacementUnit_markedAnodyne A')
      (markedAnodyne.of_isIso e.hom.left)
  exact isCartesianEquivalence_exteriorProduct_of_markedAnodyne_square Z hX hY sq
    (markedUnit X eX) (markedUnit Y eY) hf

end HigherToposTheory.MarkedSSet
