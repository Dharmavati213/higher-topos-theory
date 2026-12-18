module

import HigherToposTheory.Chapter4.FlankedNecklaces

/-!
Narrow-import witnesses for flagged necklaces and their flanked representatives. Run with
`lake env lean -DwarningAsError=true tests/FlankedNecklacesImports.lean` after building the Book.

The module alone supplies necklaces with prescribed joints, sub-necklaces and the factorization
through them, the category of flagged necklaces with its link to the coherent homs, and the
coreflection onto the flanked flagged necklaces. This file is itself a module, so it sees only
what the module exports. The examples are the uses planned downstream: unit F2 of tracker hub
issue #1871 normalizes flanked representatives, and the strict fibres of the necklace cocone of
unit D2 are categories of elements over flagged necklaces.
-/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap)

universe u

namespace FlankedNecklacesImportTests
noncomputable section

/-! ### Necklaces with prescribed joints -/

/-! ### Sub-necklaces -/

example (T : NecklaceShape.{u}) :
    (⊥ : JointSets T).carrier = {p : Fin (T.dim + 1) | IsNecklaceJoint T.beads p} :=
  rfl

/-! ### Flagged necklaces -/

example (r : ℕ) : SmallCategory (FlaggedNecklace.{u} r) :=
  inferInstance

-- Every simplex of the nerve of the joint sets is the simplex of exactly one flag.
open scoped Simplicial in
example {r : ℕ} (T : NecklaceShape.{u}) :
    Function.Bijective (β := (nerve (JointSets T)) _⦋r⦌)
      fun S : Fin (r + 1) →o JointSets T ↦ FlaggedNecklace.toNerve ⟨T, S⟩ :=
  ⟨FlaggedNecklace.toNerve_injective T, FlaggedNecklace.toNerve_surjective T⟩

/-! ### Flankification -/

-- The flanked flagged necklaces are coreflective, with counit the inclusion.
example (r : ℕ) : Coreflective (FlaggedNecklace.flanked.{u} r).ι :=
  inferInstance

end

end FlankedNecklacesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.NecklaceShape.dim_ofJoints,
  ``HigherToposTheory.NecklaceShape.isNecklaceJoint_ofJoints,
  ``HigherToposTheory.NecklaceShape.ext_of_isNecklaceJoint,
  ``HigherToposTheory.range_subnecklaceVertex,
  ``HigherToposTheory.isNecklaceJoint_subnecklace_iff,
  ``HigherToposTheory.subnecklaceInclusion_comp_subnecklaceLift,
  ``HigherToposTheory.FlaggedNecklace.Hom.map_flag,
  ``HigherToposTheory.FlaggedNecklace.nerveMap_app_toNerve,
  ``HigherToposTheory.FlaggedNecklace.realizedHomMap_app_realizedSimplex_eq_iff,
  ``HigherToposTheory.FlaggedNecklace.isFlanked_flankification,
  ``HigherToposTheory.FlaggedNecklace.range_flankificationι,
  ``HigherToposTheory.FlaggedNecklace.flankificationMap_ι,
  ``HigherToposTheory.FlaggedNecklace.existsUnique_comp_flankificationι,
  ``HigherToposTheory.FlaggedNecklace.isIso_flankificationι,
  ``HigherToposTheory.FlaggedNecklace.flankificationAdjunction_counit_app]
