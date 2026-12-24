module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Strict local lifting along finite monomorphisms
example : List Lean.Name := [
  ``StrictLocalLifting.Square,
  ``StrictLocalLifting.liftComparison,
  ``StrictLocalLifting.liftSieve_iff,
  ``StrictLocalLifting.LocallyLift,
  ``StrictLocalLifting.locallyLift_iff_exists,
  ``StrictLocalLifting.localLift_comp,
  ``StrictLocalLifting.localLift_sigmaMap,
  ``StrictLocalLifting.localLift_pushout,
  ``StrictLocalLifting.StrictLocalAcyclic,
  ``StrictLocalLifting.localLift_finite_mono]
