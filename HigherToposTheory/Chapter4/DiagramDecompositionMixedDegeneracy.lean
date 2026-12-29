module

public import HigherToposTheory.Chapter4.DiagramDecomposition
import HigherToposTheory.Chapter4.DiagramDecompositionExtension

/-!
# Degeneracies in the mixed part of a diagram decomposition

In the mixed simplices of the decomposition used in
[HTT Proposition 4.2.3.8, April 9, 2017, printed p. 252](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270),
the first lift and the index chain can degenerate independently. A surjective
restriction has surjective block maps and keeps the first index of the suffix.
-/

@[expose] public section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial
open HigherToposTheory.DiagramDecompositionRetraction.Assembly
  (Shape BlockOperator PulledCut castOrdinal reindex reindex_id)

universe u

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

private theorem block_surjective_iff {a b : Shape} (f : BlockOperator a b) :
    Function.Surjective f.toOrderHom ↔ Function.Surjective f.front ∧ Function.Surjective f.back := by
  constructor
  · intro hf
    constructor
    · intro j
      obtain ⟨i, hi⟩ := hf (Fin.castAdd b.backCount j)
      have hin : i.val < a.frontCount := (f.prefixReflection i).2 (hi ▸ j.isLt)
      let ii : Fin a.frontCount := ⟨i.val, hin⟩
      have he : Fin.castAdd a.backCount ii = i := Fin.ext rfl
      refine ⟨ii, (Fin.castAddOrderEmb b.backCount).injective ?_⟩
      change Fin.castAdd b.backCount (f.front ii) = Fin.castAdd b.backCount j
      rw [← BlockOperator.toOrderHom_front, he, hi]
    · intro j
      obtain ⟨i, hi⟩ := hf (Fin.natAdd b.frontCount j)
      have hin : a.frontCount ≤ i.val := by
        by_contra! hh
        have hj := (f.prefixReflection i).1 hh
        rw [hi] at hj
        change b.frontCount + j.val < b.frontCount at hj
        omega
      let ii : Fin a.backCount := ⟨i.val - a.frontCount, by omega⟩
      have he : Fin.natAdd a.frontCount ii = i := by
        apply Fin.ext
        change a.frontCount + (i.val - a.frontCount) = i.val
        omega
      refine ⟨ii, (Fin.natAddOrderEmb b.frontCount).injective ?_⟩
      change Fin.natAdd b.frontCount (f.back ii) = Fin.natAdd b.frontCount j
      rw [← BlockOperator.toOrderHom_back, he, hi]
  · rintro ⟨ha, hb⟩ j
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨i, hi⟩ := ha j
      exact ⟨Fin.castAdd a.backCount i, by rw [BlockOperator.toOrderHom_front, hi]⟩
    | right j =>
      obtain ⟨i, hi⟩ := hb j
      exact ⟨Fin.natAdd a.frontCount i, by rw [BlockOperator.toOrderHom_back, hi]⟩

private theorem orderHom_zero_of_surjective {l l' : ℕ}
    {b : Fin (l' + 1) →o Fin (l + 1)} (hb : Function.Surjective b) : b 0 = 0 := by
  obtain ⟨j, hj⟩ := hb 0
  exact le_antisymm ((b.monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] {F : I ⥤ Over K}

/-- Regard mixed cut data as a simplex of the actual decomposition. -/
def MixedData.simplex {k l : ℕ} (x : MixedData F k l) :
    (decompositionSSet F) _⦋k + 1 + l⦌ := ⟨.mixed k l, rfl, x⟩

private theorem lift_restrict_heq_of_back_zero {k l k' l' : ℕ} (x : MixedData F k l)
    (a : Fin (k' + 1) →o Fin (k + 1)) (b : Fin (l' + 1) →o Fin (l + 1)) (hb : b 0 = 0) :
    HEq (x.restrict a b).lift ((F.obj (x.chain.obj 0)).left.map (mkHom a).op x.lift) := by
  let e := (F.obj (x.chain.obj 0)).left.map (mkHom a).op x.lift
  have atStage (i : Fin (l + 1)) (hi : i = 0) :
      HEq ((chainMap F x.chain (Fin.zero_le i)).app _ e) e := by
    subst i
    rw [chainMap_self, NatTrans.id_app, id_apply]
  exact atStage (b 0) hb

private theorem mixed_degenerate_of_surjective_restriction {k l k' l' : ℕ} (x : MixedData F k l)
    (a : Fin (k' + 1) →o Fin (k + 1)) (b : Fin (l' + 1) →o Fin (l + 1))
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hlt : k + l < k' + l') :
    (x.restrict a b).simplex ∈ (decompositionSSet F).degenerate (k' + 1 + l') := by
  let o : BlockOperator (.mixed k' l') (.mixed k l) := ⟨a, b⟩
  let f : ⦋k' + 1 + l'⦌ ⟶ ⦋k + 1 + l⦌ := mkHom o.toOrderHom
  apply (SSet.mem_degenerate_iff _ _).2
  refine ⟨k + 1 + l, by omega, f, (SimplexCategory.epi_iff_surjective).2
    ((block_surjective_iff o).2 ⟨ha, hb⟩), ⟨x.simplex, ?_⟩⟩
  exact CutFamily.Simplex.restrict_of_operator x.simplex o rfl f.toOrderHom (fun _ ↦ rfl)

/-- A degenerate first lift yields a genuine prefix degeneracy of the mixed simplex. -/
theorem MixedData.degenerate_simplex_of_degenerate_lift {k l : ℕ} (x : MixedData F k l)
    (h : x.lift ∈ (F.obj (x.chain.obj 0)).left.degenerate k) :
    x.simplex ∈ (decompositionSSet F).degenerate (k + 1 + l) := by
  obtain ⟨j, hj, a, ha, e, he⟩ := (SSet.mem_degenerate_iff _ _).1 h
  change j < k at hj
  let y : MixedData F j l := ⟨x.chain, e⟩
  have hy : y.restrict a.toOrderHom OrderHom.id = x :=
    MixedData.ext_of_heq F (reindex_id x.chain) <|
      (lift_restrict_heq_of_back_zero y a.toOrderHom OrderHom.id rfl).trans (heq_of_eq he)
  rw [← hy]
  exact mixed_degenerate_of_surjective_restriction (k' := k) (l' := l) y a.toOrderHom OrderHom.id
    ((SimplexCategory.epi_iff_surjective).1 ha) Function.surjective_id (by omega)

/-- A degenerate index chain yields a genuine suffix degeneracy of the mixed simplex. -/
theorem MixedData.degenerate_simplex_of_degenerate_chain {k l : ℕ} (x : MixedData F k l)
    (h : x.chain ∈ (nerve I).degenerate l) :
    x.simplex ∈ (decompositionSSet F).degenerate (k + 1 + l) := by
  obtain ⟨j, hj, b, hb, c, hc⟩ := (SSet.mem_degenerate_iff _ _).1 h
  change j < l at hj
  change reindex c b.toOrderHom = x.chain at hc
  have hSurj : Function.Surjective b.toOrderHom := (SimplexCategory.epi_iff_surjective).1 hb
  have hZero := orderHom_zero_of_surjective hSurj
  have hObj : c.obj 0 = x.chain.obj 0 :=
    (congrArg c.obj hZero).symm.trans (congrArg (fun q ↦ q.obj 0) hc)
  let y : MixedData F k j :=
    ⟨c, cast (congrArg (fun i ↦ (F.obj i).left _⦋k⦌) hObj.symm) x.lift⟩
  have hLift : HEq y.lift x.lift := cast_heq _ _
  have hy : y.restrict OrderHom.id b.toOrderHom = x := by
    have he := lift_restrict_heq_of_back_zero y OrderHom.id b.toOrderHom hZero
    change HEq _ ((F.obj (c.obj 0)).left.map (𝟙 ⦋k⦌).op y.lift) at he
    rw [op_id, Functor.map_id_apply] at he
    exact MixedData.ext_of_heq F hc (he.trans hLift)
  rw [← hy]
  exact mixed_degenerate_of_surjective_restriction (k' := k) (l' := l) y OrderHom.id b.toOrderHom
    Function.surjective_id hSurj (by omega)

private theorem castOrdinal_surjective {a b : ℕ} (h : a = b) :
    Function.Surjective (castOrdinal h) := by
  subst b
  exact Function.surjective_id

/-- A mixed simplex is degenerate precisely when its first lift or its index chain
is degenerate. Degeneracy of the base simplex alone does not enter this test. -/
theorem MixedData.simplex_mem_degenerate_iff {k l : ℕ} (x : MixedData F k l) :
    x.simplex ∈ (decompositionSSet F).degenerate (k + 1 + l) ↔
      x.lift ∈ (F.obj (x.chain.obj 0)).left.degenerate k ∨ x.chain ∈ (nerve I).degenerate l := by
  constructor
  · intro h
    obtain ⟨m, hm, f, hf, ⟨s, hs, d⟩, he⟩ := (SSet.mem_degenerate_iff _ _).1 h
    let p := PulledCut.canonical ((castOrdinal hs.symm).comp f.toOrderHom) (Nat.zero_lt_succ (k + 1 + l))
    have he' : (⟨p.shape, p.total, cutAct p.operator d⟩ :
        (decompositionSSet F) _⦋k + 1 + l⦌) = x.simplex :=
      (CutFamily.Simplex.restrict_eq ⟨s, hs, d⟩ f.toOrderHom p).symm.trans he
    have hShape : p.shape = .mixed k l := congrArg CutFamily.Simplex.shape he'
    have hWhole : Function.Surjective p.operator.toOrderHom := by
      rw [p.realizes]
      exact (castOrdinal_surjective hs.symm).comp
        (((SimplexCategory.epi_iff_surjective).1 hf).comp (castOrdinal_surjective p.total))
    obtain ⟨shape, size, o, _⟩ := p
    change shape = .mixed k l at hShape
    subst shape
    have hData : cutAct o d = x := eq_of_heq (CutFamily.Simplex.mk.inj he').2
    have ⟨hFront, hBack⟩ := (block_surjective_iff o).1 hWhole
    cases s with
    | leftOnly _ => exact Fin.elim0 (o.back 0)
    | rightOnly _ => exact Fin.elim0 (o.front 0)
    | mixed a b =>
      change a + 1 + (b + 1) = m + 1 at hs
      have hFrontEpi : Epi (mkHom o.front) := (SimplexCategory.epi_iff_surjective).2 hFront
      have hBackEpi : Epi (mkHom o.back) := (SimplexCategory.epi_iff_surjective).2 hBack
      have ha : a ≤ k := SimplexCategory.le_of_epi (mkHom o.front)
      have hb : b ≤ l := SimplexCategory.le_of_epi (mkHom o.back)
      have hZero := orderHom_zero_of_surjective hBack
      change d.restrict o.front o.back = x at hData
      rw [← hData]
      by_cases ha' : a < k
      · left
        have atStage (i : Fin (b + 1)) (hi : i = 0) :
            (chainMap F d.chain (Fin.zero_le i)).app _
                ((F.obj (d.chain.obj 0)).left.map (mkHom o.front).op d.lift) ∈
              (F.obj (d.chain.obj i)).left.degenerate k := by
          subst i
          rw [chainMap_self, NatTrans.id_app, id_apply]
          exact (SSet.mem_degenerate_iff _ _).2 ⟨a, ha', mkHom o.front, hFrontEpi, ⟨d.lift, rfl⟩⟩
        exact atStage (o.back 0) hZero
      · right
        exact (SSet.mem_degenerate_iff _ _).2 ⟨b, by omega, mkHom o.back, hBackEpi, ⟨d.chain, rfl⟩⟩
  · rintro (h | h)
    · exact x.degenerate_simplex_of_degenerate_lift h
    · exact x.degenerate_simplex_of_degenerate_chain h

/-- A mixed simplex is nondegenerate when both its first lift and its index
chain are nondegenerate, with the converse as well. -/
theorem MixedData.simplex_mem_nonDegenerate_iff {k l : ℕ} (x : MixedData F k l) :
    x.simplex ∈ (decompositionSSet F).nonDegenerate (k + 1 + l) ↔
      x.lift ∈ (F.obj (x.chain.obj 0)).left.nonDegenerate k ∧
        x.chain ∈ (nerve I).nonDegenerate l := by
  change (¬ x.simplex ∈ (decompositionSSet F).degenerate (k + 1 + l)) ↔
    (¬ x.lift ∈ (F.obj (x.chain.obj 0)).left.degenerate k) ∧
      (¬ x.chain ∈ (nerve I).degenerate l)
  rw [x.simplex_mem_degenerate_iff, not_or]

end

end HigherToposTheory.DiagramDecomposition
