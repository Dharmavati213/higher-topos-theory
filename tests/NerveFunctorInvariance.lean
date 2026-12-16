import HigherToposTheory

/-! Concrete witnesses for the nerve clauses of HTT Remark 1.2.10.2 and for the adjoint criterion
in the proof of HTT Theorem 2.2.5.1, through the public import. Run with
`lake env lean -DwarningAsError=true tests/NerveFunctorInvariance.lean` after building the Book.

Every test functor is built from a map `f : X ⟶ Y` of simplicial sets. Its realized coherent
realization |C[f]| is a functor of topological categories. Taking singular complexes of hom
spaces gives Sing |C[f]|, a simplicial functor between simplicial categories whose hom objects
are Kan complexes. The results of `HigherToposTheory.Chapter4.NerveFunctorInvariance` then pass
each condition to the topological nerve of |C[f]| and to the coherent nerve of Sing |C[f]|.

* Positive example: the inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` is a categorical equivalence, so
  both nerves of the corresponding functors are categorical equivalences.
* Negative control: the constant map `Δ[1] ⟶ Δ[1]` at the vertex `0` is neither fully faithful
  nor essentially surjective. The same holds for both nerves, and neither nerve map is a
  categorical equivalence.
* The adjoint criterion: the identity of a coherent nerve is a categorical equivalence, and its
  adjoint is the counit, which is an equivalence. The horn inclusion followed by the unit
  Δ[2] ⟶ N(Sing |C[Δ[2]]|) has as adjoint an equivalence that is not a counit, so it is a
  categorical equivalence. The nerve of the negative control is not a categorical equivalence,
  and neither is its adjoint. -/

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace NerveFunctorInvarianceTests

noncomputable section

private instance (T : TopologicalCategory.{u, u}) (a b : cgSingularEnrichmentFunctor.obj T) :
    (a ⟶[SSet.{u}] b).KanComplex :=
  singularEnrichmentHom_kanComplex T a b

/-- The realized coherent realization |C[f]| of a map of simplicial sets. -/
private abbrev top {X Y : SSet.{u}} (f : X ⟶ Y) :
    topologicalCoherentRealization.obj X ⟶ topologicalCoherentRealization.obj Y :=
  topologicalCoherentRealization.map f

/-- The simplicial functor Sing |C[f]|, between locally Kan simplicial categories. -/
private abbrev sing {X Y : SSet.{u}} (f : X ⟶ Y) :
    cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj X) ⟶
      cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj Y) :=
  cgSingularEnrichmentFunctor.map (top f)

/-! (a) A categorical equivalence: the inner horn `Λ[2, 1] ⟶ Δ[2]`. -/

private abbrev horn : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := Λ[2, 1].ι

private theorem top_horn : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor
    (top (horn.{u}))) :=
  (SimplicialMap.isCategoricalEquivalence_iff_topological _).1
    SimplicialMap.isCategoricalEquivalence_horn_two_one

private theorem sing_horn : SimplicialFunctor.IsGeometricEquivalence (sing (horn.{u})) :=
  (TopologicalCategory.isGeometricEquivalence_iff_singular _).1 top_horn

-- The topological nerve of |C[Λ[2, 1] ⟶ Δ[2]]| is a categorical equivalence.
example : SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map (top (horn.{u}))) :=
  (TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve _).1 top_horn

-- So it is fully faithful and essentially surjective.
example : SimplicialMap.IsFullyFaithful (topologicalNerveFunctor.map (top (horn.{u}))) ∧
    SimplicialMap.IsEssentiallySurjective (topologicalNerveFunctor.map (top (horn.{u}))) :=
  ⟨(TopologicalCategory.isFullyFaithful_iff_topologicalNerve _).1
      ((TopologicalCategory.isGeometricEquivalence_iff _).1 top_horn).1,
    (TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve _).1
      ((TopologicalCategory.isGeometricEquivalence_iff _).1 top_horn).2⟩

-- The coherent nerve of Sing |C[Λ[2, 1] ⟶ Δ[2]]| is a categorical equivalence.
example : SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map (sing (horn.{u}))) :=
  (SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).1 sing_horn

example : SimplicialMap.IsFullyFaithful (simplicialNerveFunctor.map (sing (horn.{u}))) ∧
    SimplicialMap.IsEssentiallySurjective (simplicialNerveFunctor.map (sing (horn.{u}))) :=
  ⟨(SimplicialFunctor.isFullyFaithful_iff_coherentNerve _).1
      ((SimplicialFunctor.isGeometricEquivalence_iff _).1 sing_horn).1,
    (SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve _).1
      ((SimplicialFunctor.isGeometricEquivalence_iff _).1 sing_horn).2⟩

-- The passage from a simplicial set to |C[S]| on the horn inclusion.
example : TopologicalCategory.IsFullyFaithful (top (horn.{u})) ∧
    TopologicalCategory.IsEssentiallySurjective (top (horn.{u})) := by
  have h := (SimplicialMap.isGeometricEquivalence_iff (horn.{u})).1
    SimplicialMap.isCategoricalEquivalence_horn_two_one
  exact ⟨(SimplicialMap.isFullyFaithful_iff_topological _).1 h.1,
    (SimplicialMap.isEssentiallySurjective_iff_topological _).1 h.2⟩

/-! (b) Negative control: the constant map `Δ[1] ⟶ Δ[1]` at the vertex `0`. -/

private abbrev I : SSet.{0} := Δ[1]
private def t (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private def collapse : I ⟶ I := SSet.const (t 0)

/-- The homotopy category of `Δ[1]` is the order `0 ≤ 1`. -/
private def readOrder : I.HomotopyCategory ⥤ ULift.{0} (Fin 2) :=
  SSet.Truncated.HomotopyCategory.descOfTruncation
    ((truncation 2).map (stdSimplex.isoNerve 1).hom)

/-- The collapse is not full on homotopy categories: there is no arrow from `1` to `0`. -/
private theorem not_isFullyFaithful_collapse : ¬ SimplicialMap.IsFullyFaithful collapse := by
  intro h
  obtain ⟨ff⟩ := h.ordinary
  let e := ff.preimage (X := HomotopyCategory.mk (t 1)) (Y := HomotopyCategory.mk (t 0))
    (𝟙 (HomotopyCategory.mk (t 0)))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (readOrder.map e))

/-- The collapse misses the vertex `1` up to isomorphism. -/
private theorem not_isEssentiallySurjective_collapse :
    ¬ SimplicialMap.IsEssentiallySurjective collapse := by
  intro h
  obtain ⟨a, ⟨e⟩⟩ := h.mem_essImage (HomotopyCategory.mk (t 1))
  induction a using HomotopyCategory.rec with
  | mk x => exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (readOrder.map e.inv))

private theorem not_isCategoricalEquivalence_collapse :
    ¬ SimplicialMap.IsCategoricalEquivalence collapse :=
  fun h ↦ not_isFullyFaithful_collapse ((SimplicialMap.isGeometricEquivalence_iff _).1 h).1

-- The topological nerve of |C[collapse]| is neither fully faithful nor essentially surjective.
example : ¬ SimplicialMap.IsFullyFaithful (topologicalNerveFunctor.map (top collapse)) :=
  fun h ↦ not_isFullyFaithful_collapse ((SimplicialMap.isFullyFaithful_iff_topological _).2
    ((TopologicalCategory.isFullyFaithful_iff_topologicalNerve _).2 h))

example : ¬ SimplicialMap.IsEssentiallySurjective (topologicalNerveFunctor.map (top collapse)) :=
  fun h ↦ not_isEssentiallySurjective_collapse
    ((SimplicialMap.isEssentiallySurjective_iff_topological _).2
      ((TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve _).2 h))

example : ¬ SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map (top collapse)) :=
  fun h ↦ not_isCategoricalEquivalence_collapse
    ((SimplicialMap.isCategoricalEquivalence_iff_topological _).2
      ((TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve _).2 h))

/-- Sing |C[collapse]| is not fully faithful. -/
private theorem not_isFullyFaithful_sing_collapse :
    ¬ SimplicialFunctor.IsFullyFaithful (sing collapse) :=
  fun h ↦ not_isFullyFaithful_collapse ((SimplicialMap.isFullyFaithful_iff_topological _).2
    ((TopologicalCategory.isFullyFaithful_iff_singular _).2 h))

-- The coherent nerve of Sing |C[collapse]| is neither fully faithful nor essentially surjective.
example : ¬ SimplicialMap.IsFullyFaithful (simplicialNerveFunctor.map (sing collapse)) :=
  fun h ↦ not_isFullyFaithful_sing_collapse
    ((SimplicialFunctor.isFullyFaithful_iff_coherentNerve _).2 h)

example : ¬ SimplicialMap.IsEssentiallySurjective (simplicialNerveFunctor.map (sing collapse)) :=
  fun h ↦ not_isEssentiallySurjective_collapse
    ((SimplicialMap.isEssentiallySurjective_iff_topological _).2
      ((TopologicalCategory.isEssentiallySurjective_iff_singular _).2
        ((SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve _).2 h)))

/-- The coherent nerve of Sing |C[collapse]| is not a categorical equivalence. -/
private theorem not_isCategoricalEquivalence_nerve_sing_collapse :
    ¬ SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map (sing collapse)) :=
  fun h ↦ not_isFullyFaithful_sing_collapse
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      ((SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).2 h)).1

/-! (c) The adjoint criterion of Theorem 2.2.5.1. -/

/-- The locally Kan simplicial category Sing |C[Δ[1]]|. -/
private abbrev K : SmallSimplicialCategory.{u} :=
  cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj Δ[1])

-- The identity of N(K) is a categorical equivalence, so its adjoint, the counit C[N(K)] ⟶ K,
-- is an equivalence of simplicial categories.
example :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationAdjunction.counit.app K.{u}) := by
  have h := (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct
    (𝟙 (simplicialNerveFunctor.obj K.{u}))).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  rwa [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- The locally Kan simplicial category Sing |C[Δ[2]]|. -/
private abbrev K₂ : SmallSimplicialCategory.{u} :=
  cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj Δ[2])

/-- The unit Δ[2] ⟶ N(Sing |C[Δ[2]]|) of the topological nerve adjunction. -/
private abbrev unit₂ : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj K₂.{u} :=
  topologicalCoherentRealizationAdjunction.unit.app Δ[2]

/-- The equivalence C[Δ[2]] ⟶ Sing |C[Δ[2]]|. -/
private abbrev η₂ : coherentRealization.obj (Δ[2] : SSet.{u}) ⟶ K₂.{u} :=
  cgEnrichmentAdjunction.unit.app (coherentRealization.obj Δ[2])

/-- The unit Δ[2] ⟶ N(Sing |C[Δ[2]]|) is adjoint to C[Δ[2]] ⟶ Sing |C[Δ[2]]|. -/
private theorem unit₂_eq : unit₂.{u} = coherentRealizationAdjunction.homEquiv _ _ η₂.{u} := by
  rw [Adjunction.homEquiv_unit]
  exact Adjunction.comp_unit_app coherentRealizationAdjunction cgEnrichmentAdjunction _

-- A positive example that is not an identity: Λ[2, 1] ⟶ Δ[2] ⟶ N(Sing |C[Δ[2]]|). Its adjoint
-- is C[Λ[2, 1] ⟶ Δ[2]] followed by the equivalence C[Δ[2]] ⟶ Sing |C[Δ[2]]|, so the criterion,
-- read from right to left, makes the composite a categorical equivalence.
example : SimplicialMap.IsCategoricalEquivalence (horn.{u} ≫ unit₂.{u}) := by
  refine (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct _).2 ?_
  rw [Adjunction.homEquiv_naturality_left_symm, unit₂_eq, Equiv.symm_apply_apply]
  have h := (SimplicialFunctor.isGeometricEquivalence_iff _).1
    SimplicialMap.isCategoricalEquivalence_horn_two_one
  have post := SimplicialFunctor.postcomp_geometricEquivalence_iff
    (coherentRealization.map horn.{u}) η₂.{u} (cgEnrichmentUnit_isGeometricEquivalence _)
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
  exact ⟨post.1.2 h.1, post.2.2 h.2⟩

-- The nerve of the negative control is not a categorical equivalence, and neither is its adjoint
-- C[N(Sing |C[Δ[1]]|)] ⟶ Sing |C[Δ[1]]|.
example : ¬ SimplicialFunctor.IsGeometricEquivalence
    ((coherentRealizationAdjunction.homEquiv _ _).symm
      (simplicialNerveFunctor.map (sing collapse))) :=
  fun h ↦ not_isCategoricalEquivalence_nerve_sing_collapse
    ((SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct _).2 h)

end

end NerveFunctorInvarianceTests
