import HigherToposTheory

/-! The public join and undercategory API used by `Examples/SimplicialJoin.lean`. -/

open HigherToposTheory

example : List Lean.Name := [
  ``simplicialJoinStdIso_inl,
  ``simplicialJoinStdIso_inr,
  ``simplicialJoinInl_naturality,
  ``simplicialJoinInr_naturality,
  ``simplicialUndercategoryHomEquiv,
  ``simplicialUndercategoryHomEquiv_naturality]
