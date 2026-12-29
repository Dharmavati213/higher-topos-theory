module

import HigherToposTheory.Chapter6.EffectiveRelationsInSets

/-! Parity identifies 0 and 2 while descending to a map to two elements. -/

open CategoryTheory HigherToposTheory Limits

private def SameParity (x y : Fin 4) : Prop := x.val % 2 = y.val % 2

private def parityRelation :
    EquivalenceRelation (TypeCat.p₁OfRel SameParity) (TypeCat.p₂OfRel SameParity) :=
  TypeCat.EquivalenceRelation.ofEquivalence ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

private abbrev Q := Quotient (setoidOfTypeEquivalenceRelation parityRelation)

private def parity : Fin 4 ⟶ Fin 2 :=
  TypeCat.ofHom fun x ↦ ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem parity_respects_relation :
    TypeCat.p₁OfRel SameParity ≫ parity = TypeCat.p₂OfRel SameParity ≫ parity := by
  ext r
  exact r.property

private noncomputable def parityFromQuotient : Q ⟶ Fin 2 :=
  (isPushout_quotientOfTypeEquivalenceRelation parityRelation).desc
    parity parity parity_respects_relation

example :
    quotientOfTypeEquivalenceRelation parityRelation 0 =
      quotientOfTypeEquivalenceRelation parityRelation 2 :=
  (quotientOfTypeEquivalenceRelation_eq_iff parityRelation 0 2).2 ⟨⟨(0, 2), rfl⟩, rfl, rfl⟩

private theorem parityFromQuotient_mk (x : Fin 4) :
    parityFromQuotient (quotientOfTypeEquivalenceRelation parityRelation x) = parity x :=
  congrArg (fun f : Fin 4 ⟶ Fin 2 ↦ f x)
    ((isPushout_quotientOfTypeEquivalenceRelation parityRelation).inl_desc
      parity parity parity_respects_relation)

example :
    parityFromQuotient (quotientOfTypeEquivalenceRelation parityRelation 0) = 0 ∧
      parityFromQuotient (quotientOfTypeEquivalenceRelation parityRelation 1) = 1 :=
  ⟨parityFromQuotient_mk 0, parityFromQuotient_mk 1⟩

example : EffectiveEpi parity := by
  apply (effectiveEpi_iff_surjective_types parity).2
  intro x
  refine ⟨⟨x.val, Nat.lt_trans x.isLt (by decide)⟩, Fin.ext ?_⟩
  exact Nat.mod_eq_of_lt x.isLt
