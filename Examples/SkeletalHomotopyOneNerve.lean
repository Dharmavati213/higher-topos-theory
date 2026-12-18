module

import HigherToposTheory.Chapter2.SkeletalHomotopyOneNerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

open CategoryTheory HigherToposTheory SSet

local instance : coherentIso.{0}.Quasicategory :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

-- The comparison for the walking isomorphism carries the two units to one another.
example : skeletalHomotopyUnit 1 coherentIso.{0} ≫ (skeletalHomotopyCategoryOneIsoNerve _).hom =
    nerveAdjunction.unit.app coherentIso.{0} := by
  rw [skeletalHomotopyCategoryOneIsoNerve_hom, skeletalHomotopyUnit_comp_toNerve]
