module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter5.FilteredHFinal
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation

/-!
# Filtered unions of subcomplexes with final objects

[HTT Proposition 5.3.1.19 (3) ⇒ (2), printed p. 387](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=405)
(April 9, 2017). A union indexed by a `κ`-filtered poset of inclusions is the colimit of that
inclusion diagram, with the union itself as the point. Each stage with a final object is
`κ`-filtered by Remark 5.3.1.17. A categorical equivalence to the union thus has the required
colimit as its codomain.

Mathlib's `SSet.Subcomplex.toSSetFunctor` preserves filtered colimits by evaluating in each
degree and using filtered colimits of types. This lets the least upper bound of the subcomplexes
compute the colimit of their underlying simplicial sets.

The index poset, the simplicial sets in the diagram, and the regular cardinal may live in
independent universes. The input `IsKappaFiltered (nerve I) κ` expresses `κ`-filteredness of the
ordinary poset via HTT Example 5.3.1.8.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace HigherToposTheory

variable {I : Type w} [PartialOrder I] {C : SSet.{u}} {A : I → C.Subcomplex}

/-- The diagram of a monotone family of simplicial subcomplexes, with its inclusion maps. -/
def subcomplexUnionDiagram (hA : Monotone A) : I ⥤ SSet.{u} :=
  hA.functor ⋙ SSet.Subcomplex.toSSetFunctor

/-- The inclusions of the stages into the ambient simplicial set. -/
def subcomplexUnionCocone (hA : Monotone A) : Cocone (subcomplexUnionDiagram hA) where
  pt := C
  ι.app i := (A i).ι

/-- A filtered union of subcomplexes is their colimit in simplicial sets. -/
noncomputable def isColimit_subcomplexUnionCocone [IsFilteredOrEmpty I] (hA : Monotone A)
    (hUnion : (⨆ i, A i) = ⊤) : IsColimit (subcomplexUnionCocone hA) := by
  have hLUB : IsLUB (Set.range hA.functor.obj) (⨆ i, A i) := isLUB_iSup
  let c := Preorder.colimitCoconeOfIsLUB hA.functor hLUB
  let e := SSet.Subcomplex.eqToIso hUnion ≪≫ SSet.Subcomplex.topIso C
  exact IsColimit.ofIsoColimit (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit)
    (Cocone.ext e)

/-- A poset with `κ`-filtered nerve is filtered as an ordinary category. -/
theorem isFiltered_poset_of_isKappaFiltered_nerve {κ : Cardinal.{v}}
    (hI : IsKappaFiltered (nerve I) κ) : CategoryTheory.IsFiltered I := by
  have hκ : κ.IsRegular := hI.2.1
  have upper := (isKappaFiltered_nerve_iff hκ).mp hI
  obtain ⟨i, _⟩ := upper ∅ (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
  exact
    { nonempty := ⟨i⟩
      cocone_objs := fun j k ↦ by
        obtain ⟨l, hl⟩ := upper {j, k} (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
        exact ⟨l, homOfLE (hl j (by simp)), homOfLE (hl k (by simp)), trivial⟩
      cocone_maps := fun _ j _ _ ↦ ⟨j, 𝟙 j, Subsingleton.elim _ _⟩ }

/-- HTT Proposition 5.3.1.19 (3) ⇒ (2). The subcomplex stages are `κ`-filtered and their actual
inclusion cocone is colimiting. The same map `f` remains the categorical equivalence to its point. -/
theorem filteredStageUnion_presentation {S : SSet.{u}} {κ : Cardinal.{v}}
    (hA : Monotone A) (hUnion : (⨆ i, A i) = ⊤) (hI : IsKappaFiltered (nerve I) κ)
    (hStages : ∀ i, (A i : SSet.{u}).Quasicategory ∧
      ∃ y : (A i : SSet.{u}) _⦋0⦌, SimplicialMap.IsHFinal y)
    (f : S ⟶ C) (hf : SimplicialMap.IsCategoricalEquivalence f) :
    Nonempty (IsColimit (subcomplexUnionCocone hA)) ∧
      IsKappaFiltered (nerve I) κ ∧
      (∀ i, IsKappaFiltered ((subcomplexUnionDiagram hA).obj i) κ) ∧
      SimplicialMap.IsCategoricalEquivalence (f : S ⟶ (subcomplexUnionCocone hA).pt) := by
  let _ := isFiltered_poset_of_isKappaFiltered_nerve hI
  refine ⟨⟨isColimit_subcomplexUnionCocone hA hUnion⟩, hI, ?_, hf⟩
  intro i
  obtain ⟨hQi, y, hy⟩ := hStages i
  let _ : (A i : SSet.{u}).Quasicategory := hQi
  change IsKappaFiltered (A i : SSet.{u}) κ
  exact isKappaFiltered_of_isHFinal hI.2.1 y hy

end HigherToposTheory
