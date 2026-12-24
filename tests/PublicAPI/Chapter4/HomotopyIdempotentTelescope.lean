module

import HigherToposTheory

open HigherToposTheory

-- Telescope splitting of homotopy idempotents
example : List Lean.Name := [
  ``HomotopyIdempotentTelescope.chainToCochain,
  ``HomotopyIdempotentTelescope.cochainToChain,
  ``HomotopyIdempotentTelescope.chainToCochainHomotopy,
  ``HomotopyIdempotentTelescope.cochainToChainHomotopy,
  ``HomotopyIdempotentTelescope.negNegIso,
  ``HomotopyIdempotentTelescope.assembleHomotopy,
  ``HomotopyIdempotentTelescope.jointly_epi,
  ``HomotopyIdempotentTelescope.F_leftInverse,
  ``HomotopyIdempotentTelescope.telescope,
  ``HomotopyIdempotentTelescope.telescope_r_i,
  ``HomotopyIdempotentTelescope.telescope_i_r,
  ``HomotopyIdempotentTelescope.telescopeHomotopy,
  ``HomotopyIdempotentTelescope.projective_telescope,
  ``HomotopyIdempotentTelescope.isZero_telescope,
  ``HomotopyIdempotentTelescope.finiteSplitOfHomotopyIdempotent,
  ``HomotopyIdempotentTelescope.exists_finiteFreeSplit_of_homotopyIdempotent]
