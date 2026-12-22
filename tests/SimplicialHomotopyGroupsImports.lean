module

import HigherToposTheory.Foundations.SimplicialHomotopyGroups

/-!
Narrow-import witnesses for the simplicial homotopy groups of Kan complexes: the group and
abelian group structures are found by instance search through the module import, and the
public names stay available.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace SimplicialHomotopyGroupsImportTests

noncomputable section

/-- `π₁` of a Kan complex is a group. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    Group (SimplicialHomotopyGroup X 1 x) := inferInstance

/-- `π₃` of a Kan complex is an abelian group. -/
example (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    CommGroup (SimplicialHomotopyGroup X 3 x) := inferInstance

example : List Lean.Name :=
  [``SimplicialHomotopyGroup, ``SimplicialHomotopyGroup.mk, ``SimplicialHomotopyGroup.mk_eq_mk_iff,
    ``SimplicialHomotopyGroup.mk_mul_mk_eq_iff, ``SimplicialHomotopyGroup.mk_mul_mk_of_mulStruct,
    ``SimplicialHomotopyGroup.instGroup, ``SimplicialHomotopyGroup.instCommGroup,
    ``SimplicialHomotopyGroup.map, ``SimplicialHomotopyGroup.map_id,
    ``SimplicialHomotopyGroup.map_comp, ``SimplicialHomotopyGroup.mapMonoidHom,
    ``SimplicialHomotopyGroup.Window.exists_fill,
    ``SimplicialHomotopyGroup.mk_eq_mk_of_mulStruct₀_of_mulStruct₁,
    ``SimplicialHomotopyGroup.mk_mul_mk_eq_of_window,
    ``SimplicialHomotopyGroup.homotopyAddition_two,
    ``SimplicialHomotopyGroup.homotopyAddition_three]

end

end SimplicialHomotopyGroupsImportTests
