module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``coherentYonedaLiftNerveIso, ``categoricalEquivalences_uliftFunctor_map,
    ``realizationSingularCovariantPresentation_isCategoricalEquivalence,
    ``realizationSingularCovariantPresentation_vertex,
    ``realizationSingularHomPresheaf_eq_pointwiseKanReplacement,
    ``realizationSingularCovariantYoneda_op, ``realizationSingularCovariantYoneda_vertex, ``realizationSingularCovariantYonedaPullbackIso,
    ``realizationSingularCovariantYoneda_zigzag, ``realizationSingularCovariantPresentation_colimit_iff,
    ``realizationSingularCovariantPresentation_colimitApex,
    ``isWeaklyContractible_colimitApex_of_realizationSingularCovariantYoneda,
    ``printedYonedaProductComparison, ``printedYonedaLabel, ``printedYonedaMap,
    ``printedYonedaEmbedding, ``printedYonedaEmbedding_isFullyFaithful,
    ``printedYonedaRightMappingSpaceMap_geometric, ``printedYonedaEmbedding_evaluation, ``printedYonedaObject_unit,
    ``printedYonedaRightMappingFamily_evaluation, ``printedYonedaEvaluationLabel_identity,
    ``printedYonedaPresheaf_eq, ``printedYonedaPresheafPullbackIso, ``printedYonedaStrictToPullback_identity,
    ``printedYonedaRightMappingToSections, ``printedYonedaRightMappingToSections_atIdentity,
    ``printedYonedaStrictIdentity_target, ``rlp_monomorphisms_printedYonedaIdentityEvaluation,
    ``printedCovariantYonedaRestriction_eq, ``printedCovariantYonedaRestriction_zigzag,
    ``isWeaklyContractible_pointedPullback_of_printedCovariantYoneda,
    ``isWeaklyContractible_colimitApex_of_printedCovariantYoneda,
    ``spacesValueUniverseLift_point, ``pointedSpacesValueUniverseLiftPullbackIso,
    ``isWeaklyContractible_colimitApex_of_enlargedPrintedYoneda]
