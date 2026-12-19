module

import HigherToposTheory.Chapter6.GroupoidObjectCriteria

/-!
The faces `{0,1,3}` and `{1,2}` meet at an interior vertex of the
three-simplex. Their wedge contains all four vertices but omits the top
simplex. For the terminal-valued simplicial object, the actual restriction
along this proper wedge is a trivial Kan fibration.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.SimplicialObjectRestriction
open scoped Simplicial

namespace GroupoidObjectCriteriaExamples

noncomputable section

private abbrev firstFace : Finset (Fin 4) := {0, 1, 3}
private abbrev secondFace : Finset (Fin 4) := {1, 2}

private abbrev wedge : (Δ[3] : SSet.{0}).Subcomplex := faceWedge firstFace secondFace

private def terminalObject : (simplexCategoryNerve.{0}).op ⟶ ⊤_ SSet.{0} :=
  terminal.from _

private def terminalOvercategory {K : SSet.{0}} (p : K ⟶ ⊤_ SSet.{0}) :
    IsTerminal (simplicialOvercategory p) := by
  refine IsTerminal.ofUniqueHom (fun X ↦ (simplicialOvercategoryHomEquiv p X).symm
    ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) ?_
  intro X f
  apply (simplicialOvercategoryHomEquiv p X).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact terminalIsTerminal.hom_ext _ _

example :
    Function.Bijective (wedge.ι.app (op ⦋0⦌)) ∧
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌) ∉ wedge.obj (op ⦋3⦌) ∧
      trivialKanFibrations (restrict terminalObject wedge.ι) := by
  refine ⟨faceWedge_bijective_vertices firstFace secondFace (by decide), ?_, ?_⟩
  · intro h
    change _ ∈ (SSet.stdSimplex.face firstFace).obj _ ∪
      (SSet.stdSimplex.face secondFace).obj _ at h
    rcases h with h | h
    · have he := (SSet.stdSimplex.mem_face_iff _ _).1 h (2 : Fin 4)
      exact (show (2 : Fin 4) ∉ firstFace by decide) he
    · have he := (SSet.stdSimplex.mem_face_iff _ _).1 h (0 : Fin 4)
      exact (show (0 : Fin 4) ∉ secondFace by decide) he
  · let : IsIso (restrict terminalObject wedge.ι) :=
      isIso_of_isTerminal (terminalOvercategory _) (terminalOvercategory _) _
    exact MorphismProperty.of_isIso _ _

end

end GroupoidObjectCriteriaExamples
