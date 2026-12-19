module

public import HigherToposTheory.Chapter4.ConcreteJoin
public import HigherToposTheory.Chapter4.DiagramDecompositionSimplexLifts

/-!
# The join of a simplex and its lift nerve

The attachment construction of
[HTT Proposition 4.2.3.8, April 9, 2017, printed p. 252](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270)
uses the join of a representable simplex and the nerve of its ordinary
lift category. The map into the decomposition reads the given prefix and
the actual chain of lifts, with the lift at its first retained stage.
-/

@[expose] public section

open CategoryTheory Opposite SimplexCategory SSet
open scoped Simplicial
open HigherToposTheory.DiagramDecompositionRetraction.Assembly
  (Shape BlockOperator reindex)

universe u

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
variable {n : ℕ} (σ : K _⦋n⦌)

/-- The cutwise map from the concrete join, restricting the first lift along the
displayed prefix ordinal map. -/
def simplexLiftJoinCutHom : CutFamily.Hom
    (joinFamily (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))) (cutFamily F) where
  app s := match s with
    | .leftOnly _ => fun x ↦ (SSet.yonedaEquiv.symm σ).app _ x
    | .rightOnly _ => fun c ↦ c ⋙ Functor.Elements.π (simplexLiftFunctor F σ)
    | .mixed _ l => fun x ↦
      (simplexLiftChainEquiv F σ l x.2).val.restrict
        (SSet.stdSimplex.objEquiv x.1).toOrderHom OrderHom.id
  comm {a b} f x := by
    cases a <;> cases b
    all_goals
      first
      | exact Fin.elim0 (f.front 0)
      | exact Fin.elim0 (f.back 0)
      | rfl
      | exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm σ) _ _
      | change (SSet.yonedaEquiv.symm σ).app _ ((Δ[n] : SSet.{u}).map (mkHom f.front).op x.1) =
          K.map (mkHom f.front).op
            (((simplexLiftChainEquiv F σ _ x.2).val.restrict
              (SSet.stdSimplex.objEquiv x.1).toOrderHom OrderHom.id).base)
        rw [MixedData.base_restrict, (simplexLiftChainEquiv F σ _ x.2).property]
        rw [SSet.yonedaEquiv_symm_app]
        exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm σ) _ _
      | change (simplexLiftChainEquiv F σ _ (reindex x.2 f.back)).val.restrict
            (SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map (mkHom f.front).op x.1)).toOrderHom
            OrderHom.id =
          ((simplexLiftChainEquiv F σ _ x.2).val.restrict
            (SSet.stdSimplex.objEquiv x.1).toOrderHom OrderHom.id).restrict f.front f.back
        have h := congrArg (fun (y : MixedData F n _) ↦ y.restrict
          (SSet.stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map (mkHom f.front).op x.1)).toOrderHom
          OrderHom.id) (simplexLiftChainEquiv_reindex F x.2 f.back)
        refine h.trans ?_
        rw [MixedData.restrict_restrict, MixedData.restrict_restrict]
        rfl

/-- The map from the actual join of a base simplex with its lift nerve into the
diagram decomposition. -/
def simplexLiftJoinMap :
    simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ)) ⟶ decompositionSSet F :=
  (concreteJoinIso _ _).hom ≫ (simplexLiftJoinCutHom F σ).toSSetHom

/-- On the simplex factor, the attachment map is the specified base simplex. -/
theorem simplexLiftJoinMap_inl :
    simplicialJoinInl _ _ ≫ simplexLiftJoinMap F σ = SSet.yonedaEquiv.symm σ ≫ prefixInclusion F := by
  rw [simplexLiftJoinMap, ← Category.assoc]
  change (simplicialJoinInl _ _ ≫ concreteJoinComparison _ _) ≫ _ = _
  rw [simplicialJoinInl_concreteJoinComparison]
  rfl

/-- On the lift nerve, the attachment map records the underlying index chain. -/
theorem simplexLiftJoinMap_inr :
    simplicialJoinInr _ _ ≫ simplexLiftJoinMap F σ =
      nerveMap (Functor.Elements.π (simplexLiftFunctor F σ)) ≫ nerveInclusion F := by
  rw [simplexLiftJoinMap, ← Category.assoc]
  change (simplicialJoinInr _ _ ≫ concreteJoinComparison _ _) ≫ _ = _
  rw [simplicialJoinInr_concreteJoinComparison]
  rfl

/-- With the identity ordinal map on the full prefix, a mixed simplex maps to
the actual fixed-prefix chain data. -/
theorem simplexLiftJoinMap_mixed_fullPrefix {l : ℕ} (c : ComposableArrows (SimplexLiftCategory F σ) l) :
    ((concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))).inv ≫
      simplexLiftJoinMap F σ).app (op ⦋n + 1 + l⦌)
        ⟨.mixed n l, rfl, (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌), c)⟩ =
      ⟨.mixed n l, rfl, (simplexLiftChainEquiv F σ l c).val⟩ := by
  rw [simplexLiftJoinMap, Iso.inv_hom_id_assoc]
  have h : (simplexLiftChainEquiv F σ l c).val.restrict
      (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).toOrderHom OrderHom.id =
      (simplexLiftChainEquiv F σ l c).val := by
    rw [Equiv.apply_symm_apply]
    exact MixedData.restrict_id _
  exact congrArg (fun d ↦ (⟨.mixed n l, rfl, d⟩ : (decompositionSSet F) _⦋n + 1 + l⦌)) h

end

end HigherToposTheory.DiagramDecomposition
