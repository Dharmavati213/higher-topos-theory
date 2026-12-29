module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences

/-!
# Composition of simplicial base changes

The two pullback isomorphisms carry the comparison after successive base changes to the
comparison along their composite. Taking the second test to be a vertex identifies the
strict fiber map after restricting to a standard simplex in HTT Proposition 3.1.3.5.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

/-- The actual comparison maps after two successive base changes and after one base change
along the composite commute with the canonical pullback isomorphisms. -/
theorem baseChangeMap_comp_pullbackLeftPullbackSndIso
    {X Y S T U : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    {f : X ⟶ Y} (hf : f ≫ q = p) (g : T ⟶ S) (v : U ⟶ T) :
    baseChangeMap (baseChangeMap_snd hf g) v ≫ (pullbackLeftPullbackSndIso q g v).hom =
      (pullbackLeftPullbackSndIso p g v).hom ≫ baseChangeMap hf (v ≫ g) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, baseChangeMap_fst, baseChangeMap_fst_assoc,
      pullbackLeftPullbackSndIso_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst_assoc]
  · simp only [Category.assoc, baseChangeMap_snd,
      pullbackLeftPullbackSndIso_hom_snd]

/-- The comparison after successive base changes is a categorical equivalence precisely when
the comparison after base change along their composite is one. -/
theorem isCategoricalEquivalence_baseChangeMap_iterated_iff
    {X Y S T U : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    {f : X ⟶ Y} (hf : f ≫ q = p) (g : T ⟶ S) (v : U ⟶ T) :
    SimplicialMap.IsCategoricalEquivalence (baseChangeMap (baseChangeMap_snd hf g) v) ↔
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap hf (v ≫ g)) := by
  have hp := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullbackLeftPullbackSndIso p g v).hom
  have hq := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullbackLeftPullbackSndIso q g v).hom
  have hComp := baseChangeMap_comp_pullbackLeftPullbackSndIso hf g v
  constructor
  · intro h
    have h' := h.comp hq
    rw [hComp] at h'
    exact hp.of_precomp h'
  · intro h
    have h' := hp.comp h
    rw [← hComp] at h'
    exact hq.of_postcomp h'

end HigherToposTheory
