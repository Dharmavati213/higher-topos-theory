module

public import HigherToposTheory.Chapter2.FiberInitialSubcomplex
public import HigherToposTheory.Chapter2.InitialSectionEvaluation

import HigherToposTheory.Chapter2.CartesianBoundaryLifting
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Initial sections of a Cartesian fibration

[HTT Proposition 2.4.4.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=152),
April 2017, printed pp. 133–134. A section is initial exactly when it takes
values in the full subcomplex of vertices initial in their strict fibers.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A section as a vertex of the actual simplicial set of sections. -/
noncomputable def sectionVertex {X S : SSet.{u}} (p : X ⟶ S) (q : S ⟶ X)
    (hq : q ≫ p = 𝟙 S) : (sectionSpace p (𝟙 S)) _⦋0⦌ :=
  SSet.yonedaEquiv ((sectionSpaceHomEquiv p (𝟙 S) (Δ[0] : SSet.{u})).symm
    ⟨fst S Δ[0] ≫ q, by rw [Category.assoc, hq]⟩)

open SSet.relativeCellComplexOfMono in
/-- Attach the relative simplices when the first vertex of each new cell is
already prescribed and initial in its strict fiber. -/
private theorem hasLift_of_fiberInitial_cellVertices {A B X S : SSet.{u}}
    {i : A ⟶ B} [Mono i] {p : X ⟶ S} (hp : IsCartesianFibration p)
    {f : A ⟶ X} {g : B ⟶ S} (sq : CommSq f i p g)
    (h0 : Function.Surjective (i.app (op ⦋0⦌)))
    (hFirst : ∀ (d : ℕ) (c : Cell i (d + 1)), ∃ a : A _⦋0⦌,
      i.app (op ⦋0⦌) a =
        (∂Δ[d + 1].ι ≫ c.map).app (op ⦋0⦌) (boundaryFirstVertex d) ∧
      IsFiberInitial p (f.app (op ⦋0⦌) a)) : sq.HasLift := by
  let tower := SSet.relativeCellComplexOfMono i
  let stage (d : ℕ) := (skeletonOfMono i d : SSet.{u})
  let inc (d : ℕ) : stage d ⟶ B := (skeletonOfMono i d).ι
  let isoBot : stage 0 ≅ A :=
    Subcomplex.eqToIso (skeletonOfMono_zero i) ≪≫ (asIso (Subcomplex.toRange i)).symm
  have hi : isoBot.inv ≫ inc 0 = i := by simp [isoBot, inc]
  let fromBase (d : ℕ) : A ⟶ stage d :=
    isoBot.inv ≫ Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le d))
  have fromBase_inc (d : ℕ) : fromBase d ≫ inc d = i := by
    dsimp only [fromBase]
    rw [Category.assoc, Subcomplex.homOfLE_ι, hi]
  let Step (d : ℕ) := {next : stage d ⟶ X // fromBase d ≫ next = f ∧ next ≫ p = inc d ≫ g}
  have advance (d : ℕ) (prev : Step d) : ∃ next : Step (d + 1), r i d ≫ next.val = prev.val := by
    have hCell : ∀ c : Cell i d, ∃ fill : Δ[d] ⟶ X,
        ∂Δ[d].ι ≫ fill = c.ιSigmaBoundary ≫ t i d ≫ prev.val ∧ fill ≫ p = c.map ≫ g := by
      cases d with
      | zero =>
          intro c
          exact (c.notMem (h0 c.simplex)).elim
      | succ d =>
          intro c
          let a := c.ιSigmaBoundary ≫ t i (d + 1)
          have ha : a ≫ inc (d + 1) = ∂Δ[d + 1].ι ≫ c.map := by
            dsimp only [a, inc]
            rw [Category.assoc, Cell.ι_t_ι_eq_ι_l_b_ι, Cell.ι_b_ι]
          let cellSq : CommSq (a ≫ prev.val) ∂Δ[d + 1].ι p (c.map ≫ g) := ⟨by
            rw [Category.assoc, prev.property.2, ← Category.assoc, ha, Category.assoc]⟩
          obtain ⟨x, hx, hInitial⟩ := hFirst d c
          have hx' : a.app (op ⦋0⦌) (boundaryFirstVertex d) = (fromBase (d + 1)).app (op ⦋0⦌) x := by
            let v := op ⦋0⦌
            let : Mono ((inc (d + 1)).app v) := (NatTrans.mono_iff_mono_app (inc (d + 1))).1 inferInstance _
            apply (mono_iff_injective ((inc (d + 1)).app v)).1 inferInstance
            change (a ≫ inc (d + 1)).app v (boundaryFirstVertex d) =
              (fromBase (d + 1) ≫ inc (d + 1)).app v x
            rw [ha, fromBase_inc, hx]
          have hFirstImage : (a ≫ prev.val).app (op ⦋0⦌) (boundaryFirstVertex d) = f.app (op ⦋0⦌) x := by
            change prev.val.app (op ⦋0⦌) (a.app (op ⦋0⦌) (boundaryFirstVertex d)) = _
            rw [hx']
            exact ConcreteCategory.congr_hom (congr_app prev.property.1 (op ⦋0⦌)) x
          have hLift := hp.hasLift_boundary_of_isInitial_strictFiber cellSq
            (show IsFiberInitial p ((a ≫ prev.val).app (op ⦋0⦌) (boundaryFirstVertex d)) from hFirstImage.symm ▸ hInitial)
          obtain ⟨fill⟩ := hLift.exists_lift
          exact ⟨fill.l, fill.fac_left, fill.fac_right⟩
    let po := SSet.relativeCellComplexOfMono.isPushout i d
    let cells := Sigma.desc fun c : Cell i d ↦ (hCell c).choose
    let next := po.desc prev.val cells (by
      ext c : 1
      rw [Cell.ι_l_assoc, Sigma.ι_comp_desc]
      exact (hCell c).choose_spec.1.symm)
    have hPrev : r i d ≫ next = prev.val := po.inl_desc _ _ _
    refine ⟨⟨next, ?_, ?_⟩, hPrev⟩
    · have step : fromBase (d + 1) = fromBase d ≫ r i d := by
        simp only [fromBase, Category.assoc]
        rfl
      rw [step, Category.assoc, hPrev, prev.property.1]
    · apply po.hom_ext
      · rw [← Category.assoc, hPrev, prev.property.2, ← Category.assoc]
        rfl
      · rw [← Category.assoc, po.inr_desc]
        ext c : 1
        rw [Sigma.ι_comp_desc_assoc]
        exact (hCell c).choose_spec.2.trans (congrArg (· ≫ g) c.ι_b_ι).symm
  let build : (d : ℕ) → Step d := Nat.rec
    ⟨isoBot.hom ≫ f, by change isoBot.inv ≫ 𝟙 _ ≫ isoBot.hom ≫ f = f; simp, by
      rw [Category.assoc, sq.w, ← Category.assoc, ← hi, Iso.hom_inv_id_assoc]⟩
    (fun d prev ↦ (advance d prev).choose)
  have step (d : ℕ) : r i d ≫ (build (d + 1)).val = (build d).val :=
    (advance d (build d)).choose_spec
  have compatible {m n : ℕ} (hle : m ≤ n) :
      Subcomplex.homOfLE ((skeletonOfMono i).monotone hle) ≫ (build n).val = (build m).val := by
    induction n with
    | zero =>
        obtain rfl : m = 0 := Nat.le_zero.mp hle
        exact Category.id_comp _
    | succ n ih =>
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · exact Category.id_comp _
        · have hmn := Nat.lt_succ_iff.mp hlt
          change (Subcomplex.homOfLE ((skeletonOfMono i).monotone hmn) ≫ r i n) ≫
            (build (n + 1)).val = (build m).val
          rw [Category.assoc, step, ih hmn]
  let cocone : Cocone tower.F := ⟨X, {
    app := fun d ↦ (build d).val
    naturality := fun m n h ↦ (compatible (leOfHom h)).trans (Category.comp_id _).symm }⟩
  let fill := tower.isColimit.desc cocone
  have hFill (d : ℕ) : inc d ≫ fill = (build d).val := tower.isColimit.fac cocone d
  refine CommSq.HasLift.mk' ⟨fill, ?_, ?_⟩
  · rw [← fromBase_inc 0, Category.assoc, hFill]
    exact (build 0).property.1
  · apply tower.isColimit.hom_ext
    intro d
    change inc d ≫ (fill ≫ p) = inc d ≫ g
    rw [← Category.assoc, hFill]
    exact (build d).property.2

private theorem isInitial_sectionVertex_of_fiberInitial {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (q : S ⟶ X) (hq : q ≫ p = 𝟙 S)
    (hFiber : ∀ s : S _⦋0⦌, IsFiberInitial p (q.app (op ⦋0⦌) s)) :
    IsInitial (sectionSpace p (𝟙 S)) (sectionVertex p q hq) := by
  apply isInitial_iff_boundary.mpr
  intro n f hf
  let A : SSet.{u} := ∂Δ[n + 1]
  let B : SSet.{u} := Δ[n + 1]
  let j : A ⟶ B := (boundary (n + 1)).ι
  let i := S ◁ j
  let f' := (sectionSpaceHomEquiv p (𝟙 S) A f).val
  let a₀ := SSet.yonedaEquiv.symm (boundaryFirstVertex.{u} n)
  have hPoint : a₀ ≫ f = (sectionSpaceHomEquiv p (𝟙 S) (Δ[0] : SSet.{u})).symm
      ⟨fst S Δ[0] ≫ q, by rw [Category.assoc, hq]⟩ := by
    apply SSet.yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, a₀, Equiv.apply_symm_apply, sectionVertex] using hf
  have hFirstFace : (S ◁ a₀) ≫ f' = fst S Δ[0] ≫ q := by
    rw [← sectionSpaceHomEquiv_comp_parameter p (𝟙 S) f a₀, hPoint, Equiv.apply_symm_apply]
  have hImage (x : (S ⊗ (Δ[0] : SSet.{u})) _⦋0⦌) :
      f'.app (op ⦋0⦌) ((S ◁ a₀).app (op ⦋0⦌) x) = q.app (op ⦋0⦌) x.1 := by
    change ((S ◁ a₀) ≫ f').app (op ⦋0⦌) x = (fst S Δ[0] ≫ q).app (op ⦋0⦌) x
    rw [hFirstFace]
  let sq : CommSq f' i p (fst S B) := ⟨by
    rw [(sectionSpaceHomEquiv p (𝟙 S) A f).property, Category.comp_id]
    exact (CartesianMonoidalCategory.whiskerLeft_fst S j).symm⟩
  let : Mono i := inferInstanceAs (Mono ((tensorLeft S).map j))
  have h0 : Function.Surjective (i.app (op ⦋0⦌)) := by
    intro x
    refine ⟨⟨x.1, ⟨x.2, ?_⟩⟩, rfl⟩
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial
  have hCells (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell i (d + 1)) :
      ∃ a : (S ⊗ A) _⦋0⦌,
        i.app (op ⦋0⦌) a =
          ((boundary (d + 1)).ι ≫ c.map).app (op ⦋0⦌) (boundaryFirstVertex d) ∧
        IsFiberInitial p (f'.app (op ⦋0⦌) a) := by
    let z := ((boundary (d + 1)).ι ≫ c.map).app (op ⦋0⦌) (boundaryFirstVertex d)
    have hNot : c.simplex.2 ∉ (boundary (n + 1)).obj (op ⦋d + 1⦌) := by
      intro hmem
      exact c.notMem ⟨⟨c.simplex.1, ⟨c.simplex.2, hmem⟩⟩, rfl⟩
    have hSurj : Function.Surjective c.simplex.2 := by
      intro y
      by_contra hy
      exact hNot ((mem_boundary_iff_notMem_range _).2 ⟨y, hy⟩)
    have hz : z.2 = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective
      change c.simplex.2 0 = 0
      obtain ⟨k, hk⟩ := hSurj 0
      exact bot_unique (((stdSimplex.objEquiv c.simplex.2).toOrderHom.monotone (Fin.zero_le k)).trans_eq hk)
    let x : (S ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ := ⟨z.1, stdSimplex.obj₀Equiv.symm 0⟩
    let a := (S ◁ a₀).app (op ⦋0⦌) x
    have ha : a = ⟨z.1, boundaryFirstVertex n⟩ := rfl
    refine ⟨a, ?_, ?_⟩
    · rw [ha]
      change (z.1, stdSimplex.obj₀Equiv.symm 0) = z
      exact Prod.ext rfl hz.symm
    · change IsFiberInitial p (f'.app (op ⦋0⦌) ((S ◁ a₀).app (op ⦋0⦌) x))
      rw [hImage]
      exact hFiber z.1
  obtain ⟨fill⟩ := (hasLift_of_fiberInitial_cellVertices hp sq h0 hCells).exists_lift
  let extension := (sectionSpaceHomEquiv p (𝟙 S) B).symm
    ⟨fill.l, fill.fac_right.trans (Category.comp_id _).symm⟩
  refine ⟨extension, (sectionSpaceHomEquiv p (𝟙 S) A).injective ?_⟩
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [extension]
  rw [Equiv.apply_symm_apply]
  exact fill.fac_left

private theorem isFiberInitial_iff_evaluation {X S : SSet.{u}} {p : X ⟶ S}
    (q : S ⟶ X) (hq : q ≫ p = 𝟙 S) (s : S _⦋0⦌) :
    IsFiberInitial p (q.app (op ⦋0⦌) s) ↔
      IsInitial _ ((strictFiberSectionEvaluation p s).app (op ⦋0⦌) (sectionVertex p q hq)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  have hx : p.app (op ⦋0⦌) (q.app (op ⦋0⦌) s) = s :=
    ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) s
  let a := (sectionSpaceHomEquiv p (𝟙 S) Δ[0]).symm
    ⟨fst S Δ[0] ≫ q, by rw [Category.assoc, hq]⟩
  have hEval : a ≫ strictFiberSectionEvaluation p s ≫ pullback.fst p v =
      SSet.const (q.app (op ⦋0⦌) s) := by
    rw [comp_strictFiberSectionEvaluation_fst]
    dsimp only [a]
    rw [Equiv.apply_symm_apply, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  have same : (strictFiberSectionEvaluation p s).app (op ⦋0⦌) (sectionVertex p q hq) =
      strictFiberVertex p (q.app (op ⦋0⦌) s) hx := by
    apply (mono_iff_injective ((pullback.fst p v).app (op ⦋0⦌))).1 inferInstance
    rw [strictFiberVertex_fst]
    simpa only [sectionVertex, v, a, yonedaEquiv_comp, yonedaEquiv_const, NatTrans.comp_app,
      ConcreteCategory.comp_apply] using congrArg SSet.yonedaEquiv hEval
  rw [same]
  exact isFiberInitial_iff p hx

private theorem exists_factor_fiberInitial_iff {X S : SSet.{u}} (p : X ⟶ S) (q : S ⟶ X) :
    (∃ q₀ : S ⟶ (fiberInitialSubcomplex p : SSet.{u}), q₀ ≫ (fiberInitialSubcomplex p).ι = q) ↔
      ∀ s : S _⦋0⦌, IsFiberInitial p (q.app (op ⦋0⦌) s) := by
  constructor
  · rintro ⟨q₀, rfl⟩ s
    exact (mem_fiberInitialSubcomplex_zero p _).1 (q₀.app (op ⦋0⦌) s).property
  · intro h
    have hr : Subcomplex.range q ≤ fiberInitialSubcomplex p := by
      rintro d _ ⟨y, rfl⟩ v
      change IsFiberInitial p (X.map v.op (q.app d y))
      have hn := ConcreteCategory.congr_hom (q.naturality v.op) y
      change q.app (op ⦋0⦌) (S.map v.op y) = X.map v.op (q.app d y) at hn
      exact hn ▸ h _
    exact ⟨Subcomplex.lift q hr, Subcomplex.lift_ι q hr⟩

/-- The strong form of HTT Proposition 2.4.4.9(2) for the actual space of
sections of a Cartesian fibration over an arbitrary simplicial set. -/
theorem IsCartesianFibration.isInitial_sectionVertex_iff {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (h : ∀ s : S _⦋0⦌, ∃ a : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌,
      SimplicialMap.IsHInitial a)
    (q : S ⟶ X) (hq : q ≫ p = 𝟙 S) :
    IsInitial (sectionSpace p (𝟙 S)) (sectionVertex p q hq) ↔
      ∃ q₀ : S ⟶ (fiberInitialSubcomplex p : SSet.{u}), q₀ ≫ (fiberInitialSubcomplex p).ι = q := by
  rw [exists_factor_fiberInitial_iff]
  refine ⟨fun hInitial s ↦ ?_, isInitial_sectionVertex_of_fiberInitial hp q hq⟩
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (hp.trivialKanFibrations_fiberInitialProjection h)
  let q' := r ≫ (fiberInitialSubcomplex p).ι
  have hq' : q' ≫ p = 𝟙 S := hr
  have hFiber' := (exists_factor_fiberInitial_iff p q').1 ⟨r, rfl⟩
  have hInitial' := isInitial_sectionVertex_of_fiberInitial hp q' hq' hFiber'
  apply (isFiberInitial_iff_evaluation q hq s).2
  exact (isInitial_strictFiberSectionEvaluation_iff hp s hInitial hInitial').2
    ((isFiberInitial_iff_evaluation q' hq' s).1 (hFiber' s))

/-- HTT Proposition 2.4.4.9(2), stated using initiality in the homotopy
category of the actual section space. -/
theorem IsCartesianFibration.isHInitial_sectionVertex_iff {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (h : ∀ s : S _⦋0⦌, ∃ a : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌,
      SimplicialMap.IsHInitial a)
    (q : S ⟶ X) (hq : q ≫ p = 𝟙 S) :
    SimplicialMap.IsHInitial (sectionVertex p q hq) ↔
      ∃ q₀ : S ⟶ (fiberInitialSubcomplex p : SSet.{u}), q₀ ≫ (fiberInitialSubcomplex p).ι = q := by
  let : InnerFibration p := hp.innerFibration
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace p (𝟙 S)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)))
  exact (SimplicialMap.isHInitial_iff_isInitial _).trans (hp.isInitial_sectionVertex_iff h q hq)

end HigherToposTheory
