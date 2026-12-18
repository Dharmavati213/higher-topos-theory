module

public import HigherToposTheory.Chapter3.SliceInverseCylinderColimits
public import HigherToposTheory.Chapter3.SliceCylinderCartesianEdges
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Over

/-!
# Skeletal assembly of Cartesian inverse data

The passage from simplex boundary extensions to a general base in
[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
uses compatible left inverses and homotopies at each stage. The standard
simplicial skeleton attaches all new simplices of the same dimension together.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet Opposite
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

variable {S X Y J : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A left inverse cylinder whose vertical edges along the specified parameter edge
are Cartesian over the original base. -/
@[expose] def CartesianLeftInverseCylinder (f : X ⟶ Y) (hf : f ≫ q = p) (a b : J _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ J) (T : Over S) :=
  {d : SliceLeftInverseCylinder f hf a b T //
    ∀ x : (pullback T.hom p) _⦋0⦌, IsCartesianEdge p (lift (SSet.const x) e ≫ d.cylinder)}

namespace CartesianLeftInverseCylinder

variable {f : X ⟶ Y} {hf : f ≫ q = p} {a b : J _⦋0⦌} {e : (Δ[1] : SSet.{u}) ⟶ J}
variable {T U V : Over S}

/-- Restrict the inverse and the cylinder to the source base test. -/
noncomputable def restrict (d : CartesianLeftInverseCylinder f hf a b e U) (k : T ⟶ U) :
    CartesianLeftInverseCylinder f hf a b e T := by
  refine ⟨d.val.restrict k, fun x ↦ ?_⟩
  let m := ((Over.pullback p).map k).left
  have h :
      lift (SSet.const x) e ≫ (m ▷ J) = lift (SSet.const (m.app (op ⦋0⦌) x)) e := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  change IsCartesianEdge p (lift (SSet.const x) e ≫ (m ▷ J) ≫ d.val.cylinder)
  rw [← Category.assoc, h]
  exact d.property _

/-- Forgetting the Cartesian edge condition commutes with restriction. -/
theorem restrict_val (d : CartesianLeftInverseCylinder f hf a b e U) (k : T ⟶ U) :
    (d.restrict k).val = d.val.restrict k := by
  unfold restrict
  rfl

@[simp]
theorem restrict_id (d : CartesianLeftInverseCylinder f hf a b e T) :
    d.restrict (𝟙 T) = d :=
  Subtype.ext (SliceLeftInverseCylinder.restrict_id d.val)

theorem restrict_comp (d : CartesianLeftInverseCylinder f hf a b e V) (k : T ⟶ U) (l : U ⟶ V) :
    d.restrict (k ≫ l) = (d.restrict l).restrict k :=
  Subtype.ext (SliceLeftInverseCylinder.restrict_comp d.val k l)

/-- Compatible inverse data with Cartesian vertical edges glue along a colimit of base tests. -/
theorem exists_of_isColimit {I : Type v} [Category.{w} I] {D : I ⥤ Over S}
    {c : Cocone D} (hc : IsColimit c) (data : ∀ i, CartesianLeftInverseCylinder f hf a b e (D.obj i))
    (compatible : ∀ ⦃i j⦄ (k : i ⟶ j), (data j).restrict (D.map k) = data i) :
    ∃ d : CartesianLeftInverseCylinder f hf a b e c.pt, ∀ i, d.restrict (c.ι.app i) = data i := by
  obtain ⟨d, hR, hH⟩ := SliceLeftInverseCylinder.exists_of_isColimit hc (fun i ↦ (data i).val)
    (fun {_ _} k ↦ congrArg (fun d ↦ d.val.inverse) (compatible k))
    (fun {_ _} k ↦ congrArg (fun d ↦ d.val.cylinder) (compatible k))
  have hCart := (SimplicialSliceCylinder.forall_isCartesianEdge_vertical_iff_of_isColimit
    hc p p d.cylinder e).2 (fun i x ↦ by
      rw [hH i]
      exact (data i).property x)
  refine ⟨⟨d, hCart⟩, fun i ↦ Subtype.ext ?_⟩
  exact SliceLeftInverseCylinder.ext (hR i) (hH i)

private theorem eq_of_restrict_eq {I : Type v} [Category.{w} I] {D : I ⥤ Over S}
    {c : Cocone D} (hc : IsColimit c) {d₁ d₂ : CartesianLeftInverseCylinder f hf a b e c.pt}
    (h : ∀ i, d₁.restrict (c.ι.app i) = d₂.restrict (c.ι.app i)) : d₁ = d₂ := by
  let F := Over.pullback p ⋙ Over.forget X
  let G := Over.pullback q ⋙ Over.forget Y
  let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let : (Over.pullback q).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint q
  apply Subtype.ext
  apply SliceLeftInverseCylinder.ext
  · apply (isColimitOfPreserves G hc).hom_ext
    intro i
    exact congrArg (fun d ↦ d.val.inverse) (h i)
  · apply (isColimitOfPreserves (F ⋙ tensorRight J) hc).hom_ext
    intro i
    exact congrArg (fun d ↦ d.val.cylinder) (h i)

private theorem exists_of_isInitial (hT : IsInitial T.left) :
    Nonempty (CartesianLeftInverseCylinder f hf a b e T) := by
  let initial : IsInitial T :=
    IsInitial.ofUniqueHom (fun U ↦ Over.homMk (hT.to U.left) (hT.hom_ext _ _))
      (fun _ _ ↦ Over.OverMorphism.ext (hT.hom_ext _ _))
  obtain ⟨d, _⟩ := exists_of_isColimit (c := asEmptyCocone T) initial
    (fun i ↦ PEmpty.elim i.as) (fun {i} ↦ PEmpty.elim i.as)
  exact ⟨d⟩

private theorem exists_of_isCofan {I : Type v} {D : I → Over S}
    {c : Cofan D} (hc : IsColimit c) (data : ∀ i, CartesianLeftInverseCylinder f hf a b e (D i)) :
    ∃ d : CartesianLeftInverseCylinder f hf a b e c.pt, ∀ i, d.restrict (c.inj i) = data i := by
  obtain ⟨d, hd⟩ := exists_of_isColimit hc (fun i ↦ data i.as) (by
    intro i j k
    obtain rfl : j = i := IsDiscrete.eq_of_hom k |>.symm
    have eId : k = 𝟙 j := Subsingleton.elim _ _
    rw [eId, (Discrete.functor D).map_id, restrict_id])
  exact ⟨d, fun i ↦ hd ⟨i⟩⟩

private theorem exists_of_isPushout {A B C P : Over S} {i : A ⟶ B} {j : A ⟶ C}
    {k : B ⟶ P} {l : C ⟶ P} (hP : IsPushout i j k l)
    (dB : CartesianLeftInverseCylinder f hf a b e B)
    (dC : CartesianLeftInverseCylinder f hf a b e C) (h : dB.restrict i = dC.restrict j) :
    ∃ d : CartesianLeftInverseCylinder f hf a b e P, d.restrict k = dB ∧ d.restrict l = dC := by
  let data : ∀ n, CartesianLeftInverseCylinder f hf a b e ((span i j).obj n)
    | WalkingSpan.zero => dB.restrict i
    | WalkingSpan.left => dB
    | WalkingSpan.right => dC
  have compatible {n m : WalkingSpan} (g : n ⟶ m) :
      (data m).restrict ((span i j).map g) = data n := by
    change WalkingSpan.Hom n m at g
    cases g with
    | id n => exact restrict_id (data n)
    | init leg =>
      cases leg
      · rfl
      · exact h.symm
  obtain ⟨d, hd⟩ := exists_of_isColimit hP.isColimit data (fun {_ _} g ↦ compatible g)
  exact ⟨d, hd WalkingSpan.left, hd WalkingSpan.right⟩

open SSet.relativeCellComplexOfMono in
/-- Exact extension of the prescribed data across every standard simplex boundary
gives a left inverse with its Cartesian cylinder on every simplicial base test. -/
theorem nonempty_of_boundaryExtensions
    (extend : ∀ (n : ℕ) (s : (Δ[n] : SSet.{u}) ⟶ S)
      (d : CartesianLeftInverseCylinder f hf a b e (Over.mk ((∂Δ[n]).ι ≫ s))),
      ∃ d' : CartesianLeftInverseCylinder f hf a b e (Over.mk s),
        d'.restrict (Over.homMk (∂Δ[n]).ι rfl) = d)
    (T : Over S) : Nonempty (CartesianLeftInverseCylinder f hf a b e T) := by
  classical
  let k := (Subcomplex.ι (⊥ : T.left.Subcomplex))
  let tower := SSet.relativeCellComplex T.left
  let D := tower.F.toOver S (fun n ↦ tower.incl.app n ≫ T.hom)
    (by intro n m g; simp [← Category.assoc, tower.incl.naturality])
  let c : Cocone D := ⟨T,
    { app n := Over.homMk (tower.incl.app n) rfl
      naturality n m g := Over.OverMorphism.ext (tower.incl.naturality g) }⟩
  let hc : IsColimit c := isColimitOfReflects (Over.forget S) tower.isColimit
  let Step (n : ℕ) := CartesianLeftInverseCylinder f hf a b e (D.obj n)
  let nextIn (n : ℕ) : D.obj n ⟶ D.obj (n + 1) := D.map (homOfLE (Nat.le_succ n))
  have advance (n : ℕ) (prev : Step n) :
      ∃ next : Step (n + 1), next.restrict (nextIn n) = prev := by
    let P := D.obj (n + 1)
    let C := D.obj n
    let B := Over.mk (SSet.relativeCellComplexOfMono.b k n ≫ P.hom)
    let A := Over.mk (l k n ≫ B.hom)
    let i : A ⟶ B := Over.homMk (l k n) rfl
    let projection : (skeletonOfMono k (n + 1) : SSet.{u}) ⟶ S := P.hom
    have hr : r k n ≫ projection = C.hom := Over.w (nextIn n)
    let j : A ⟶ C := Over.homMk (t k n) (by
      change t k n ≫ C.hom = l k n ≫ SSet.relativeCellComplexOfMono.b k n ≫ projection
      rw [← hr, ← Category.assoc, w k n, Category.assoc])
    let bIn : B ⟶ P := Over.homMk (SSet.relativeCellComplexOfMono.b k n) rfl
    have hP : IsPushout i j bIn (nextIn n) := by
      apply IsPushout.of_map_of_faithful (Over.forget S)
      exact (SSet.relativeCellComplexOfMono.isPushout k n).flip
    let simplex (cell : Cell k n) := cell.ιSigmaStdSimplex ≫ B.hom
    let cellB (cell : Cell k n) : Over.mk (simplex cell) ⟶ B :=
      Over.homMk cell.ιSigmaStdSimplex rfl
    let cellA (cell : Cell k n) : Over.mk ((∂Δ[n]).ι ≫ simplex cell) ⟶ A :=
      Over.homMk cell.ιSigmaBoundary (by
        change (cell.ιSigmaBoundary ≫ l k n) ≫ B.hom = (∂Δ[n]).ι ≫ simplex cell
        rw [Cell.ι_l, Category.assoc])
    let boundaryIn (cell : Cell k n) :
        Over.mk ((∂Δ[n]).ι ≫ simplex cell) ⟶ Over.mk (simplex cell) :=
      Over.homMk (∂Δ[n]).ι rfl
    have hBoundary (cell : Cell k n) : cellA cell ≫ i = boundaryIn cell ≫ cellB cell :=
      Over.OverMorphism.ext cell.ι_l
    have fill (cell : Cell k n) : ∃ d : CartesianLeftInverseCylinder f hf a b e
        (Over.mk (simplex cell)), d.restrict (boundaryIn cell) = prev.restrict (cellA cell ≫ j) :=
      extend n (simplex cell) (prev.restrict (cellA cell ≫ j))
    let cB : Cofan (fun cell : Cell k n ↦ Over.mk (simplex cell)) := Cofan.mk B cellB
    let hB : IsColimit cB :=
      isColimitOfIsColimitCofanMkObj (Over.forget S) _ cellB (coproductIsCoproduct _)
    obtain ⟨onCells, hCells⟩ := exists_of_isCofan hB (fun cell ↦ (fill cell).choose)
    let cA : Cofan (fun cell : Cell k n ↦ Over.mk ((∂Δ[n]).ι ≫ simplex cell)) := Cofan.mk A cellA
    let hA : IsColimit cA :=
      isColimitOfIsColimitCofanMkObj (Over.forget S) _ cellA (coproductIsCoproduct _)
    have hMatch : onCells.restrict i = prev.restrict j := by
      apply eq_of_restrict_eq hA
      intro ⟨cell⟩
      change (onCells.restrict i).restrict (cellA cell) = (prev.restrict j).restrict (cellA cell)
      rw [← restrict_comp, hBoundary, restrict_comp]
      exact (congrArg (fun d ↦ d.restrict (boundaryIn cell)) (hCells cell)).trans
        ((fill cell).choose_spec.trans (restrict_comp prev (cellA cell) j))
    obtain ⟨next, _, hPrev⟩ := exists_of_isPushout hP onCells prev hMatch
    exact ⟨next, hPrev⟩
  let initial : IsInitial (D.obj 0).left :=
    Subcomplex.isInitialBot.ofIso tower.isoBot.symm
  let build : (n : ℕ) → Step n := Nat.rec (Classical.choice (exists_of_isInitial initial))
    (fun n prev ↦ (advance n prev).choose)
  have step (n : ℕ) : (build (n + 1)).restrict (nextIn n) = build n :=
    (advance n (build n)).choose_spec
  have compatible {m n : ℕ} (g : m ⟶ n) : (build n).restrict (D.map g) = build m := by
    induction n generalizing m with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp (leOfHom g)
      have : g = 𝟙 0 := Subsingleton.elim _ _
      rw [this, D.map_id, restrict_id]
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (leOfHom g) with rfl | hlt
      · have : g = 𝟙 (n + 1) := Subsingleton.elim _ _
        rw [this, D.map_id, restrict_id]
      · let g₀ : m ⟶ n := homOfLE (Nat.lt_succ_iff.mp hlt)
        have : g = g₀ ≫ homOfLE (Nat.le_succ n) := Subsingleton.elim _ _
        rw [this, D.map_comp, restrict_comp]
        change ((build (n + 1)).restrict (nextIn n)).restrict (D.map g₀) = _
        rw [step, ih g₀]
  obtain ⟨d, _⟩ := exists_of_isColimit hc build (fun {_ _} g ↦ compatible g)
  exact ⟨d⟩

end CartesianLeftInverseCylinder
end HigherToposTheory
