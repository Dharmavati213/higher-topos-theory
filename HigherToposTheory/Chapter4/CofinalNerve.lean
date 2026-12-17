module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter4.LastVertexMap
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.SkeletalCofinality
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# A cofinal map from the nerve of a category

The last-vertex map `N(Δ/K) ⟶ K` of `HigherToposTheory.Chapter4.LastVertexMap` is cofinal in
the sense of [HTT Definition 4.1.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=241)
for every simplicial set `K` (`isCofinal_categoryOfSimplicesLastVertex`). Since the category of
simplices `Δ/K` is small, every simplicial set receives a cofinal map from the nerve of a small
category (`exists_isCofinal_nerve`). This is
[HTT Proposition 4.2.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=272)
(April 9, 2017, printed p. 254, PDF p. 272).

## The proof

* **Standard simplices.** The identity `𝟙 Δ[n]` is a terminal object of `Δ/Δ[n]`
  (`CategoryOfSimplices.isTerminalMkId`), so the corresponding vertex of `N(Δ/Δ[n])` is
  strongly final in the sense of HTT Definition 1.2.12.3 (`isFinal_nerve_iff_nonempty_isTerminal`).
  The inclusion of such a vertex is right anodyne
  (`LeanFormalizations.Quasicategories.IsFinal.rightAnodyneExtensions_point`).
  The last vertex of `𝟙 Δ[n]` is the vertex `n` of `Δ[n]`, and the inclusion of that vertex is
  right anodyne as well (`isRightAnodyne_const_stdSimplex_last`), hence cofinal. Cancelling the
  right anodyne first factor (`isCofinal_comp_iff_of_isRightAnodyne`, the case of HTT
  Proposition 4.1.1.3(2) with a right anodyne first factor) shows that the last-vertex map of
  `Δ[n]` is cofinal (`isCofinal_categoryOfSimplicesLastVertex_stdSimplex`).
* **All simplicial sets.** The functor `K ↦ N(Δ/K)` preserves colimits and monomorphisms, and the
  last-vertex maps form a natural transformation to the identity. Cofinality at every standard
  simplex therefore spreads to every simplicial set by the skeletal induction of
  `isCofinal_app_of_isCofinal_app_stdSimplex`.

## Source

HTT takes `I = Δ/K` and, for `f`, the inclusion `N(I) ⊆ K_F` of HTT Notation 4.2.3.1 followed by
the retraction `r` of HTT Lemma 4.2.3.13. By inspection, that composite is the last-vertex map
used here (see the module docstring of `HigherToposTheory.Chapter4.LastVertexMap`). The cofinal
map here is therefore the map `f` of HTT's proof (by inspection; not formalized), but the argument
is a **non-source route**. HTT shows that
`N(I) ⊆ K_F` is right anodyne by Proposition 4.2.3.8 and that `r` is cofinal by
Proposition 4.1.1.8 (2)⇒(1) together with Proposition 4.2.3.4. `K_F` is constructed
(`HigherToposTheory.DiagramDecomposition.decompositionSSet`, Notation 4.2.3.1) and
Proposition 4.2.3.4 is proved, but the rest of HTT's route through `K_F` is not formalized:
Proposition 4.2.3.8, Lemma 4.2.3.13 for this `K_F`, and the implication (2)⇒(1) of
Proposition 4.1.1.8. Instead, cofinality is checked on standard simplices and glued along
skeleta. This is unit G-U3 of Hub tracker #1940 of
`higher-category-formalization/synthetic-and-analytic-higher-categories`.

The statement here is stronger: `I` is small in the universe `u` of `K` (the convention recorded in
the ledger row for 2.3.4.5).
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open CategoryOfSimplices

/-- The last-vertex map `N(Δ/Δ[n]) ⟶ Δ[n]` of a standard simplex is cofinal. Its composite with
the final vertex `𝟙 Δ[n]` of `N(Δ/Δ[n])` is the inclusion of the vertex `n`, and both vertex
inclusions are right anodyne. -/
theorem isCofinal_categoryOfSimplicesLastVertex_stdSimplex (n : ℕ) :
    IsCofinal (categoryOfSimplicesLastVertex (Δ[n] : SSet.{u})) := by
  let x : CategoryOfSimplices (Δ[n] : SSet.{u}) := mk (𝟙 (Δ[n] : SSet.{u}))
  let v : (nerve (CategoryOfSimplices (Δ[n] : SSet.{u}))) _⦋0⦌ := nerveEquiv.symm x
  let a : (Δ[0] : SSet.{u}) ⟶ nerve (CategoryOfSimplices (Δ[n] : SSet.{u})) := SSet.const v
  have hfin : LeanFormalizations.Quasicategories.IsFinal
      (nerve (CategoryOfSimplices (Δ[n] : SSet.{u}))) v :=
    (isFinal_nerve_iff_nonempty_isTerminal x).2 ⟨isTerminalMkId n⟩
  have ha : IsRightAnodyne a :=
    (isRightAnodyne_iff_rightAnodyneExtensions a).2 hfin.rightAnodyneExtensions_point
  refine (isCofinal_comp_iff_of_isRightAnodyne ha _).1 ?_
  have e : a ≫ categoryOfSimplicesLastVertex _ =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
    refine (SSet.const_comp v _).trans ?_
    congr 1
  rw [e]
  exact isCofinal_of_isRightAnodyne (isRightAnodyne_const_stdSimplex_last n)

/-- **The last-vertex map `N(Δ/K) ⟶ K` is cofinal** (HTT Definition 4.1.1.1) for every
simplicial set `K`. It is the map `f` in the proof of HTT Proposition 4.2.3.14 (by inspection;
not formalized). -/
theorem isCofinal_categoryOfSimplicesLastVertex (K : SSet.{u}) :
    IsCofinal (categoryOfSimplicesLastVertex K) :=
  isCofinal_app_of_isCofinal_app_stdSimplex (F := categoryOfSimplicesNerve)
    (fun _ ↦ inferInstance) categoryOfSimplicesLastVertexNatTrans
    isCofinal_categoryOfSimplicesLastVertex_stdSimplex K

/-- **HTT Proposition 4.2.3.14.** Every simplicial set `K` receives a cofinal map `N(I) ⟶ K`
from the nerve of a small category `I`. One may take for `I` the category of simplices `Δ/K` and
for the map the last-vertex map (`isCofinal_categoryOfSimplicesLastVertex`). -/
theorem exists_isCofinal_nerve (K : SSet.{u}) :
    ∃ (I : Type u) (_ : SmallCategory I) (f : nerve I ⟶ K), IsCofinal f :=
  ⟨CategoryOfSimplices K, inferInstance, categoryOfSimplicesLastVertex K,
    isCofinal_categoryOfSimplicesLastVertex K⟩

end HigherToposTheory
