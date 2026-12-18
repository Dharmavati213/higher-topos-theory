module

import HigherToposTheory.Chapter2.FiberInitialSections
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial IsFinal)
open scoped Simplicial

noncomputable section

private abbrev Base := (Δ[1] : SSet.{0})
private abbrev Fiber := (Δ[1] : SSet.{0})
private abbrev p : Base ⊗ Fiber ⟶ Base := fst _ _
private abbrev endpoint (i : Fin 2) : Fiber _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (s : Base _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ Base := SSet.const s

private theorem pCartesian : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct Base Fiber)
      stdSimplex.isTerminalObj₀).flip (MarkedSSet.isCartesianFibration_toPoint _)

private def fiberIso (s : Base _⦋0⦌) : pullback p (point s) ≅ Fiber where
  hom := pullback.fst p (point s) ≫ snd Base Fiber
  inv := pullback.lift (lift (SSet.const s) (𝟙 Fiber))
    (stdSimplex.isTerminalObj₀.from Fiber) (by
      rw [CartesianMonoidalCategory.lift_fst, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const, pullback.condition,
          SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [← Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]

private theorem fiberHasInitial (s : Base _⦋0⦌) :
    ∃ x : (pullback p (point s)) _⦋0⦌, SimplicialMap.IsHInitial x := by
  let : InnerFibration p := pCartesian.innerFibration
  let : (pullback p (point s)).Quasicategory := quasicategory_of_innerFibration (pullback.snd p (point s))
  refine ⟨(fiberIso s).inv.app (op ⦋0⦌) (endpoint 0), (SimplicialMap.isHInitial_iff_isInitial _).2 ?_⟩
  exact IsFinal.map_iso ((SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero)
    (SSet.opFunctor.mapIso (fiberIso s).symm)

private abbrev chosenSection (i : Fin 2) : Base ⟶ Base ⊗ Fiber :=
  lift (𝟙 Base) (SSet.const (endpoint i))

private theorem chosenSection_comp (i : Fin 2) : chosenSection i ≫ p = 𝟙 Base :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem initialAtZero (s : Base _⦋0⦌) :
    IsFiberInitial p ((chosenSection 0).app (op ⦋0⦌) s) := by
  let x := (chosenSection 0).app (op ⦋0⦌) s
  have hx : p.app (op ⦋0⦌) x = s :=
    ConcreteCategory.congr_hom (congr_app (chosenSection_comp 0) (op ⦋0⦌)) s
  let a := strictFiberVertex p x hx
  have hImage : (fiberIso s).hom.app (op ⦋0⦌) a = endpoint 0 := by
    change (snd Base Fiber).app (op ⦋0⦌) ((pullback.fst p (point s)).app (op ⦋0⦌) a) = _
    rw [strictFiberVertex_fst]
    rfl
  have hPreimage : (fiberIso s).inv.app (op ⦋0⦌) (endpoint 0) = a := by
    rw [← hImage]
    change ((fiberIso s).hom ≫ (fiberIso s).inv).app (op ⦋0⦌) a = a
    rw [Iso.hom_inv_id]
    rfl
  apply (isFiberInitial_iff p hx).2
  change IsInitial _ a
  rw [← hPreimage]
  exact IsFinal.map_iso ((SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero)
    (SSet.opFunctor.mapIso (fiberIso s).symm)

-- The section through the initial endpoints lies in the full subcomplex.
example : SimplicialMap.IsHInitial (sectionVertex p (chosenSection 0) (chosenSection_comp 0)) := by
  apply (pCartesian.isHInitial_sectionVertex_iff fiberHasInitial _ _).2
  have hRange : Subcomplex.range (chosenSection 0) ≤ fiberInitialSubcomplex p := by
    rintro d _ ⟨x, rfl⟩ φ
    change IsFiberInitial p ((Base ⊗ Fiber).map φ.op ((chosenSection 0).app d x))
    have hn := ConcreteCategory.congr_hom ((chosenSection 0).naturality φ.op) x
    change (chosenSection 0).app (op ⦋0⦌) (Base.map φ.op x) =
      (Base ⊗ Fiber).map φ.op ((chosenSection 0).app d x) at hn
    exact hn ▸ initialAtZero _
  exact ⟨Subcomplex.lift _ hRange, Subcomplex.lift_ι _ hRange⟩

-- The section through the terminal endpoints fails the same initiality test.
example : ¬ SimplicialMap.IsHInitial (sectionVertex p (chosenSection 1) (chosenSection_comp 1)) := by
  intro h
  obtain ⟨q, hq⟩ := (pCartesian.isHInitial_sectionVertex_iff fiberHasInitial _ _).1 h
  let s := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  let x := (chosenSection 1).app (op ⦋0⦌) s
  have hMem : x ∈ (fiberInitialSubcomplex p).obj (op ⦋0⦌) := by
    have hEval := ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) s
    change (q.app (op ⦋0⦌) s).val = x at hEval
    exact hEval ▸ (q.app (op ⦋0⦌) s).property
  have hx : p.app (op ⦋0⦌) x = s :=
    ConcreteCategory.congr_hom (congr_app (chosenSection_comp 1) (op ⦋0⦌)) s
  let a := strictFiberVertex p x hx
  have hImage : (fiberIso s).hom.app (op ⦋0⦌) a = endpoint 1 := by
    change (snd Base Fiber).app (op ⦋0⦌) ((pullback.fst p (point s)).app (op ⦋0⦌) a) = _
    rw [strictFiberVertex_fst]
    rfl
  have ha := (isFiberInitial_iff p hx).1 ((mem_fiberInitialSubcomplex_zero p x).1 hMem)
  have hEnd : IsInitial Fiber (endpoint 1) :=
    hImage ▸ IsFinal.map_iso ha (SSet.opFunctor.mapIso (fiberIso s))
  exact not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_isInitial _).2 hEnd)
