module

public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# The equivalence core as the largest Kan subcomplex

HTT Proposition 1.2.5.3 (April 9, 2017, printed p. 35, PDF p. 53).
For an ∞-category `C`, the shared equivalence core is the largest simplicial
subset all of whose edges are equivalences, it is a Kan complex, and maps from
a Kan complex into `C` correspond bijectively to maps into the core.
Equivalences are the edges whose class in the homotopy category is invertible.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet LeanFormalizations.Quasicategories

/-- The equivalence core is the largest subcomplex all of whose edges are
equivalences of `C`, that is, have invertible class in the homotopy category. -/
theorem isGreatest_equivalences_equivalenceCore (C : SSet.{u}) [C.Quasicategory] :
    IsGreatest {A : C.Subcomplex | ∀ e : A.obj (op ⦋1⦌),
      IsIso (HomotopyCategory.homMk (Edge.mk' e.1))} (equivalenceCore C) := by
  refine ⟨fun e ↦ ?_, fun A hA n x hx θ ↦ ?_⟩
  · exact (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' e.1)).mp e.2
  · have h := (edge_mem_equivalenceCore_iff_isIso_homMk
      (Edge.mk' (C.map θ.op x))).mpr (hA ⟨C.map θ.op x, A.map θ.op hx⟩)
    exact edge_mem_equivalenceCore_iff.mp h

/-- The equivalence core of an ∞-category is a Kan complex. -/
theorem equivalenceCore_kanComplex (C : SSet.{u}) [C.Quasicategory] :
    (equivalenceCore C : SSet.{u}).KanComplex :=
  kanComplex_equivalenceCore C

/-- Maps from a Kan complex into the core correspond bijectively to maps into `C`
by postcomposition with the inclusion. -/
theorem bijective_comp_equivalenceCore_ι (C K : SSet.{u}) [K.KanComplex] :
    Function.Bijective
      (fun f : K ⟶ (equivalenceCore C : SSet.{u}) ↦ f ≫ (equivalenceCore C).ι) :=
  (equivalenceCoreLiftEquiv K C).bijective

end HigherToposTheory
