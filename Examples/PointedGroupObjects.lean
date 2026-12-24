module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Examples for HTT Definition 7.2.2.7, Lemma 7.2.2.9, and Lemma 7.2.2.10

Non-degenerate positive witnesses and negative controls on:

1. **`Walk := SSet.coherentIso.{0}`** (walking isomorphism with two distinct vertices `x₀ ≠ x₁`):
   both `x₀` and `x₁` are zero objects (HTT Definition 7.2.2.7) and `pointedObjectsTarget Walk`
   is a categorical equivalence (HTT Lemma 7.2.2.9 part 2).
2. **`nerve (Fin 3)`** (3-object linear poset `0 < 1 < 2`, which has initial `0` and final `2`
   with `0 ≠ 2`, and admits all finite limits):
   - Negative control for HTT 7.2.2.7: `nerve (Fin 3)` has no zero object.
   - Positive witness for HTT 7.2.2.9 part 1: `pointedObjects (nerve (Fin 3))` has a zero object
     `pointedZeroVertex h2` lying over `2`.
   - Negative control for HTT 7.2.2.9 part 2: `pointedObjectsTarget (nerve (Fin 3))` is NOT a
     categorical equivalence (vertex `0` is missed up to isomorphism).
   - Positive witness for HTT 7.2.2.10 on a non-pointed category: even though
     `pointedObjectsTarget (nerve (Fin 3))` fails to be a categorical equivalence,
     `groupObjectsForget (nerve (Fin 3))` and `groupObjectsSection (nerve (Fin 3))` ARE
     categorical equivalences.
   - Positive/negative witness for `IsGroupObject`: the constant simplicial object at `2` is a
     group object of `nerve (Fin 3)`, whereas the constant simplicial object at `0` is a groupoid
     object that is NOT a group object.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Part 1: Walking isomorphism `SSet.coherentIso.{0}` (`x₀ ≠ x₁`) -/

private abbrev Walk := SSet.coherentIso.{0}

private theorem walk_x₀_ne_x₁ : SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁.{0} := fun h ↦
  Bool.false_ne_true (congrArg (fun v : Walk _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) h)

private theorem walk_final (x : Walk _⦋0⦌) : IsFinal Walk x := by
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective x
  exact (isFinal_nerve_iff_nonempty_isTerminal w).2
    ⟨IsTerminal.ofUniqueHom (fun _ ↦ default) (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem walk_initial (x : Walk _⦋0⦌) : IsInitial Walk x := by
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective x
  exact (isInitial_nerve_iff_nonempty_isInitial w).2
    ⟨IsInitial.ofUniqueHom (fun _ ↦ default) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Both distinct vertices `x₀ ≠ x₁` of `SSet.coherentIso.{0}` are zero objects (HTT 7.2.2.7). -/
example :
    SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁.{0} ∧
    IsZeroObject Walk SSet.coherentIso.x₀ ∧
    IsZeroObject Walk SSet.coherentIso.x₁ :=
  ⟨walk_x₀_ne_x₁, ⟨walk_initial _, walk_final _⟩, ⟨walk_initial _, walk_final _⟩⟩

/-- By HTT Lemma 7.2.2.9 (part 2), `pointedObjectsTarget Walk` is a categorical equivalence. -/
example : SimplicialMap.IsCategoricalEquivalence (pointedObjectsTarget Walk) :=
  isCategoricalEquivalence_pointedObjectsTarget_of_isZeroObject
    ⟨walk_initial SSet.coherentIso.x₀, walk_final SSet.coherentIso.x₀⟩

/-! ### Part 2: Linear poset `nerve (Fin 3)` (`0 < 1 < 2`) -/

private abbrev Chain3 : SSet.{0} := nerve (Fin 3)

private theorem chain3_final_two : IsFinal Chain3 (nerveVertex (2 : Fin 3)) :=
  (isFinal_nerve_iff_nonempty_isTerminal (2 : Fin 3)).2
    ⟨IsTerminal.ofUniqueHom (fun i ↦ homOfLE (Fin.le_last i)) (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem chain3_initial_zero : IsInitial Chain3 (nerveVertex (0 : Fin 3)) :=
  (isInitial_nerve_iff_nonempty_isInitial (0 : Fin 3)).2
    ⟨IsInitial.ofUniqueHom (fun i ↦ homOfLE (Fin.zero_le i)) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Negative control for HTT 7.2.2.7: `nerve (Fin 3)` has initial `0` and final `2`, yet no
vertex is a zero object. -/
example : ∀ z : Chain3 _⦋0⦌, ¬ IsZeroObject Chain3 z := by
  intro z ⟨hInit, hFin⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨hi⟩ := (isInitial_nerve_iff_nonempty_isInitial a).1 hInit
  obtain ⟨ht⟩ := (isFinal_nerve_iff_nonempty_isTerminal a).1 hFin
  have hle0 : a ≤ 0 := (hi.to (0 : Fin 3)).le
  have hge2 : (2 : Fin 3) ≤ a := (ht.from (2 : Fin 3)).le
  exact absurd (le_trans hge2 hle0) (by decide)

/-- Positive witness for HTT 7.2.2.9 (part 1): `pointedObjects (nerve (Fin 3))` has a zero object
lying over `2 : Fin 3`. -/
example :
    IsZeroObject (pointedObjects Chain3) (pointedZeroVertex chain3_final_two) ∧
    (pointedObjectsTarget Chain3).app (op ⦋0⦌) (pointedZeroVertex chain3_final_two) =
      nerveVertex (2 : Fin 3) :=
  ⟨isZeroObject_pointedZeroVertex chain3_final_two,
    pointedObjectsTarget_pointedZeroVertex chain3_final_two⟩

/-- Negative control for HTT 7.2.2.9 (part 2): without a zero object in `Chain3`, the forgetful
functor `pointedObjectsTarget Chain3` is NOT a categorical equivalence. -/
example : ¬ SimplicialMap.IsCategoricalEquivalence (pointedObjectsTarget Chain3) := by
  intro hEq
  have hzero : IsZeroObject Chain3
      ((pointedObjectsTarget Chain3).app (op ⦋0⦌) (pointedZeroVertex chain3_final_two)) :=
    (isZeroObject_iff_of_isCategoricalEquivalence hEq _).2
      (isZeroObject_pointedZeroVertex chain3_final_two)
  rw [pointedObjectsTarget_pointedZeroVertex] at hzero
  obtain ⟨hi⟩ := (isInitial_nerve_iff_nonempty_isInitial (2 : Fin 3)).1 hzero.1
  exact absurd (hi.to (0 : Fin 3)).le (by decide)

/-- Complete-lattice isomorphism between `(Fin 3)ᵒᵖ` and `(Fin 3)ᵒᵈ`. -/
private def fin3OpIsoOrderDual : Cat.of (Fin 3)ᵒᵖ ≅ Cat.of (Fin 3)ᵒᵈ where
  hom := (CategoryTheory.Functor.mk (fun x ↦ OrderDual.toDual x.unop)
    (fun f ↦ homOfLE f.unop.le) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).toCatHom
  inv := (CategoryTheory.Functor.mk (fun x ↦ op (OrderDual.ofDual x))
    (fun f ↦ op (homOfLE f.le)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  inv_hom_id := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- `(nerve (Fin 3)).op` is isomorphic to the nerve of the complete lattice `(Fin 3)ᵒᵈ`. -/
private def chain3OpIso : Chain3.op ≅ nerve (Fin 3)ᵒᵈ :=
  (nerveOpIso (Fin 3)).symm ≪≫ nerveFunctor.mapIso fin3OpIsoOrderDual

/-- Every diagram in `nerve (Fin 3)ᵒᵈ` admits a colimit (its least upper bound in `(Fin 3)ᵒᵈ`,
i.e., infimum in `Fin 3`). -/
private theorem admitsFiniteColimits_chain3_op : AdmitsFiniteColimits Chain3.op := by
  intro K _ p
  let p' : K ⟶ nerve (Fin 3)ᵒᵈ := p ≫ chain3OpIso.hom
  let u : (Fin 3)ᵒᵈ := sSup (Set.range (posetNerveEval p'))
  have hle : ∀ k : K _⦋0⦌, posetNerveEval p' k ≤ u :=
    fun k ↦ le_sSup ⟨k, rfl⟩
  let pair : { pq : (K ⟶ nerve (Fin 3)ᵒᵈ) × ((Δ[0] : SSet.{0}) ⟶ nerve (Fin 3)ᵒᵈ) //
      ∀ (k : K _⦋0⦌) (l : (Δ[0] : SSet.{0}) _⦋0⦌),
        posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
    ⟨(p', SSet.const (nerveVertex u)), fun k l ↦ by
      have hval : posetNerveEval (SSet.const (nerveVertex u) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 3)ᵒᵈ)
          (stdSimplex.obj₀Equiv.symm 0) = u := by
        dsimp only [posetNerveEval]
        rw [SSet.const_app]
        exact nerveEquiv.apply_symm_apply u
      have heq : l = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      rw [heq, hval]
      exact hle k⟩
  let f' : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ nerve (Fin 3)ᵒᵈ :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) (Fin 3)ᵒᵈ).symm pair
  have hf'_inl : simplicialJoinInl K (Δ[0] : SSet.{0}) ≫ f' = p' := by
    have h := (nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) (Fin 3)ᵒᵈ).apply_symm_apply pair
    exact congrArg (fun z ↦ z.1.1) h
  have hf'_colim : IsColimitDiagram f' := by
    rw [isColimitDiagram_nerve_iff f', hf'_inl]
    have hapex : rightConeApex f' = u := by
      have h := (nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) (Fin 3)ᵒᵈ).apply_symm_apply pair
      have hinr : simplicialJoinInr K (Δ[0] : SSet.{0}) ≫ f' = SSet.const (nerveVertex u) :=
        congrArg (fun z ↦ z.1.2) h
      unfold rightConeApex
      have hev := ConcreteCategory.congr_hom (congr_app hinr (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
      change nerveEquiv ((simplicialJoinInr K (Δ[0] : SSet.{0}) ≫ f').app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = u
      rw [hev]
      exact nerveEquiv.apply_symm_apply u
    rw [hapex]
    exact isLUB_sSup _
  let : Chain3.op.Quasicategory := quasicategory_op
  refine ⟨f' ≫ chain3OpIso.inv, ?_, ?_⟩
  · rw [← Category.assoc, hf'_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso chain3OpIso.inv) f').2 hf'_colim

/-- Positive witness for HTT Lemma 7.2.2.10 on a non-pointed ∞-category: `Chain3 = nerve (Fin 3)`
has no zero object and `pointedObjectsTarget Chain3` is NOT a categorical equivalence, yet
`pointedObjectsTarget Chain3` is left exact and both `groupObjectsForget Chain3` and
`groupObjectsSection Chain3` ARE categorical equivalences. -/
example :
    IsLeftExact (pointedObjectsTarget Chain3) ∧
    SimplicialMap.IsCategoricalEquivalence
      (groupObjectsForget Chain3 admitsFiniteColimits_chain3_op) ∧
    SimplicialMap.IsCategoricalEquivalence (groupObjectsSection Chain3) :=
  ⟨isLeftExact_pointedObjectsTarget admitsFiniteColimits_chain3_op,
    isCategoricalEquivalence_groupObjectsForget Chain3 admitsFiniteColimits_chain3_op,
    isCategoricalEquivalence_groupObjectsSection Chain3 admitsFiniteColimits_chain3_op⟩

/-- Positive and negative witnesses for `IsGroupObject` in `nerve (Fin 3)`:
the constant simplicial object at `2` is a group object, while the constant simplicial object at
`0` is a groupoid object that is NOT a group object. -/
example :
    IsGroupObject (SSet.const (nerveVertex (2 : Fin 3)) : SimplicialObjectIn Chain3) ∧
    IsGroupoidObject (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) ∧
    ¬ IsGroupObject (SSet.const (nerveVertex (0 : Fin 3)) : SimplicialObjectIn Chain3) := by
  have hConstGpd (a : Fin 3) :
      IsGroupoidObject (SSet.const (nerveVertex a) : SimplicialObjectIn Chain3) := by
    intro n S T s hST h
    have hdiag : SimplicialObjectRestriction.faceSquareDiagram
        (SSet.const (nerveVertex a) : SimplicialObjectIn Chain3) S T s h =
        SSet.const (nerveVertex a) := by
      have h1 : SimplicialObjectRestriction.faceSquareDiagram
          (SSet.const (nerveVertex a) : SimplicialObjectIn Chain3) S T s h =
          SimplicialObjectRestriction.faceSquareDiagram (𝟙 (simplexCategoryNerve.{0}).op) S T s h ≫
            SSet.const (nerveVertex a) := by
        rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, Category.id_comp]
      rw [h1, SSet.comp_const]
    rw [hdiag]
    let q : simplicialLeftCone (nerve SimplicialObjectRestriction.FaceCospan.{0}) ⟶ Chain3 :=
      SSet.const (nerveVertex a)
    change IsLimitDiagram q
    rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
    have hq' : (oppositeLimitConeDiagram q ≫ chain3OpIso.hom :
        simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{0}).op (Δ[0] : SSet.{0}) ⟶
          nerve (Fin 3)ᵒᵈ) =
        SSet.const (nerveVertex (OrderDual.toDual a)) := by
      have hop : opFunctor.map q = SSet.const (opObjEquiv.symm (nerveVertex a)) := by
        ext d s; rfl
      have h1 : oppositeLimitConeDiagram q = SSet.const (opObjEquiv.symm (nerveVertex a)) := by
        unfold oppositeLimitConeDiagram
        rw [hop, SSet.comp_const]
      have h2 : oppositeLimitConeDiagram q ≫ chain3OpIso.hom =
          SSet.const (chain3OpIso.hom.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex a))) := by
        rw [h1, SSet.const_comp]
      refine h2.trans (congrArg SSet.const ?_)
      apply ComposableArrows.ext₀
      change OrderDual.toDual (((nerveOpIso (Fin 3)).inv.app (op ⦋0⦌)
        (opObjEquiv.symm (nerveVertex a))).obj 0).unop = OrderDual.toDual a
      have hobj := nerveOpIso_hom_app_obj (Fin 3) (nerveVertex (op a)) 0
      have hv : (nerveOpIso (Fin 3)).hom.app (op ⦋0⦌) (nerveVertex (op a)) =
          opObjEquiv.symm (nerveVertex a) := by
        apply opObjEquiv.injective
        apply ComposableArrows.ext₀
        exact hobj
      have hinv := congrArg ((nerveOpIso (Fin 3)).inv.app (op ⦋0⦌)) hv.symm
      rw [Iso.hom_inv_id_app_apply] at hinv
      rw [hinv]
      rfl
    let : Chain3.op.Quasicategory := quasicategory_op
    apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso chain3OpIso.hom) _).1
    refine hq'.symm ▸ (isColimitDiagram_nerve_iff _).2 ?_
    let K0 : SSet.{0} := (nerve SimplicialObjectRestriction.FaceCospan.{0}).op
    have hrange : Set.range (posetNerveEval
        (simplicialJoinInl K0 (Δ[0] : SSet.{0}) ≫
          SSet.const (nerveVertex (OrderDual.toDual a)))) = {OrderDual.toDual a} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        dsimp only [posetNerveEval]
        exact nerveEquiv.apply_symm_apply (OrderDual.toDual a)
      · rintro rfl
        refine ⟨opObjEquiv.symm (nerveVertex (AsSmall.up.obj WalkingCospan.one)), ?_⟩
        dsimp only [posetNerveEval]
        exact nerveEquiv.apply_symm_apply y
    have hapex : rightConeApex (SSet.const (nerveVertex (OrderDual.toDual a)) :
        simplicialJoin K0 (Δ[0] : SSet.{0}) ⟶ nerve (Fin 3)ᵒᵈ) = OrderDual.toDual a := by
      dsimp only [rightConeApex]
      exact nerveEquiv.apply_symm_apply (OrderDual.toDual a)
    change IsLUB (Set.range (posetNerveEval
        (simplicialJoinInl K0 (Δ[0] : SSet.{0}) ≫
          SSet.const (nerveVertex (OrderDual.toDual a)))))
      (rightConeApex (SSet.const (nerveVertex (OrderDual.toDual a)) :
        simplicialJoin K0 (Δ[0] : SSet.{0}) ⟶ nerve (Fin 3)ᵒᵈ))
    rw [hrange, hapex]
    exact isLUB_singleton
  have hdeg (a : Fin 3) :
      SSet.yonedaEquiv
        (SimplicialObjectIn.degree (SSet.const (nerveVertex a) : SimplicialObjectIn Chain3) 0) =
      nerveVertex a := by
    rw [SimplicialObjectIn.yonedaEquiv_degree]
    rfl
  refine ⟨⟨hConstGpd 2, by rw [hdeg 2]; exact chain3_final_two⟩, hConstGpd 0, ?_⟩
  rintro ⟨_, hFin0⟩
  rw [hdeg 0] at hFin0
  obtain ⟨ht⟩ := (isFinal_nerve_iff_nonempty_isTerminal (0 : Fin 3)).1 hFin0
  exact absurd (ht.from (2 : Fin 3)).le (by decide)

end

end HigherToposTheory.Examples
