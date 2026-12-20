module

import HigherToposTheory

/-! The criteria for effective epimorphisms of HTT Corollary 6.2.3.5 and Lemma 6.2.3.13 are
available through the Book root. -/

open HigherToposTheory

example : List Lean.Name :=
  [``isFinal_iff_forall_nonempty_edge_of_isTruncatedObject, ``exists_overcategoryVertex_eq,
    ``isFinal_iff_nonempty_edge_overcategoryVertex_id,
    ``CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge,
    ``CechTruncation.isFinal_apex_iff_isEffectiveEpimorphism, ``isFinal_iff_isEffectiveEpimorphism,
    ``joinConeLeg, ``InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le,
    ``isEffectiveEpimorphism_of_forall_joinConeLeg_factors]
