module

import HigherToposTheory.Chapter1.NerveJoin
import HigherToposTheory.Chapter4.CoproductColimits

/-!
# Concrete Examples and Negative Controls for HTT Proposition 4.4.1.1

This module exercises `HigherToposTheory.Chapter4.CoproductColimits` on concrete poset nerves:
- **Positive coproduct decomposition** in `N(Fin 2)`: `p₀ : Δ⁰ ⟶ N(Fin 2)` (`1`, colimit `1`)
  and `p₁ : Δ⁰ ⟶ N(Fin 2)` (`0`, colimit `0`) amalgamate to `p : Δ⁰ ∐ Δ⁰ ⟶ N(Fin 2)` whose colimit
  exists and has cone object `1` (and NOT `0`), deduced via
  `exists_isInfinityColimit_sigma_with_vertex_iff`.
- **Negative control (colimits exist, coproduct does not)** in the 3-element V-shaped poset
  `VPoset = {(0,0), (1,0), (0,1)}` (missing top element `(1,1)`): each `p_α : Δ⁰ ⟶ N(VPoset)` has a
  colimit (`(1,0)` and `(0,1)`), yet the pair `{(1,0), (0,1)}` has NO coproduct, so
  `exists_isInfinityColimit_sigma_iff` deduces that `p₀ ∐ p₁` has NO colimit in `N(VPoset)`.
- **Empty index set (`A = PEmpty`)**: in `N(Fin 2)`, the empty coproduct has colimit `0` (not `1`),
  exercising `exists_isInfinityColimit_sigma_with_vertex_iff` on an empty indexing set.
- **Dual product decomposition of limits**: positive witness in `N(Fin 2)` and negative control in
  `N(CospanPoset)` (missing bottom `(0,0)`), plus the empty index set witness, exercising
  `exists_isInfinityLimit_sigma_with_vertex_iff` and `exists_isInfinityLimit_sigma_iff`.

Run with `lake env lean -DwarningAsError=true Examples/CoproductColimits.lean` after building the Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
  (IsInitial IsFinal isInitial_iff_boundary boundaryFirstVertex boundaryLastVertex)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.Examples.CoproductColimits

noncomputable section

/-! ### General poset-nerve colimit & limit toolkit -/

/-- The 0-simplex of `nerve P` at an object `x : P`. -/
private def nervePt {P : Type u} [Category.{u} P] (x : P) : (nerve P) _⦋0⦌ :=
  (Functor.const _).obj x

/-- Two 0-simplices of `nerve C` are equal iff they agree on `0 : Fin 1`. -/
private theorem nerve_zero_ext {C : Type u} [Category.{u} C] {x y : (nerve C) _⦋0⦌}
    (h : x.obj 0 = y.obj 0) : x = y := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · fin_cases i; exact h
  · fin_cases i; fin_cases j
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf
    rw [x.map_id, y.map_id]
    simp

/-- Two simplicial maps into the nerve of a preorder are equal iff they agree on 0-simplices. -/
private theorem nerve_preorder_hom_ext {P : Type u} [Preorder P] {X : SSet.{u}}
    {f g : X ⟶ nerve P}
    (h0 : ∀ x : X _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0) : f = g := by
  ext d x k
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  exact hf.symm.trans ((h0 (X.map ι.op x)).trans hg)

/-- Two maps out of a join into the nerve of a preorder are equal iff they agree on vertices of
both join factors. -/
private theorem nerve_preorder_join_hom_ext {P : Type u} [Preorder P] {X Y : SSet.{u}}
    {f g : simplicialJoin X Y ⟶ nerve P}
    (hl : ∀ x : X _⦋0⦌,
      ((simplicialJoinInl X Y ≫ f).app (op ⦋0⦌) x).obj 0 =
        ((simplicialJoinInl X Y ≫ g).app (op ⦋0⦌) x).obj 0)
    (hr : ∀ y : Y _⦋0⦌,
      ((simplicialJoinInr X Y ≫ f).app (op ⦋0⦌) y).obj 0 =
        ((simplicialJoinInr X Y ≫ g).app (op ⦋0⦌) y).obj 0) : f = g := by
  apply nerve_preorder_hom_ext
  intro z
  rcases simplicialJoin_vertex_mem_range X Y z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hl x
  · exact hr y

/-- Helper: `nerveJoinIso` compatibility with `simplicialJoinInl`. -/
private theorem nerveJoinIso_inl' (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInl (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclLeft A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl A B

/-- Helper: `nerveJoinIso` compatibility with `simplicialJoinInr`. -/
private theorem nerveJoinIso_inr' (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInr (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclRight A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr A B

/-- Canonical isomorphism `Δ⁰ ≅ nerve (Discrete PUnit)`. -/
private def stdZeroIsoPUnit : (Δ[0] : SSet.{u}) ≅ nerve (Discrete PUnit.{u + 1}) :=
  stdSimplex.isoNerve 0 ≪≫
    { hom := nerveMap { obj := fun _ ↦ ⟨PUnit.unit⟩, map := fun _ ↦ 𝟙 _ }
      inv := nerveMap { obj := fun _ ↦ ⟨0⟩, map := fun _ ↦ 𝟙 _ }
      hom_inv_id := by ext d x; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      inv_hom_id := by ext d x }

/-- A diagram `pBar : nerve Q ⋆ Δ⁰ ⟶ nerve P` (for any category `Q` and preorder `P`) whose cone
vertex `y` is a least upper bound of all vertices in `Q` is a colimit diagram. -/
private theorem isColimitDiagram_nerve_of_isLUB
    {Q P : Type u} [Category.{u} Q] [Preorder P]
    (pBar : simplicialJoin (nerve Q) (Δ[0] : SSet.{u}) ⟶ nerve P)
    (hLUB : ∀ z : P,
      (∀ q : Q, ((simplicialJoinInl (nerve Q) Δ[0] ≫ pBar).app (op ⦋0⦌)
        ((Functor.const _).obj q)).obj 0 ≤ z) →
      (rightConePoint pBar).obj 0 ≤ z) :
    IsColimitDiagram pBar := by
  let p : nerve Q ⟶ nerve P := simplicialJoinInl (nerve Q) Δ[0] ≫ pBar
  let y : P := (rightConePoint pBar).obj 0
  let pVal : Q → P := fun q ↦ (p.app (op ⦋0⦌) ((Functor.const _).obj q)).obj 0
  have hpVal_mono : ∀ {q₁ q₂ : Q}, (q₁ ⟶ q₂) → pVal q₁ ≤ pVal q₂ := by
    intro q₁ q₂ f
    let e : (Δ[1] : SSet.{u}) ⟶ nerve Q :=
      (stdSimplex.isoNerve 1).hom ≫ nerveMap
        { obj := fun t ↦ if t.down.val = 0 then q₁ else q₂
          map := fun {i j} hij ↦
            match i, j, (leOfHom hij : i ≤ j) with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 q₁
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => f
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h =>
              have h' : (1 : ℕ) ≤ 0 := h; absurd h' (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 q₂
            | ⟨⟨_ + 2, hi⟩⟩, _, _ => absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _ => absurd hj (by omega)
          map_id := fun i ↦ by
            match i with
            | ⟨⟨0, _⟩⟩ => rfl
            | ⟨⟨1, _⟩⟩ => rfl
            | ⟨⟨_ + 2, hi⟩⟩ => exact absurd hi (by omega)
          map_comp := fun {i j l} f₁ f₂ ↦ by
            match i, j, l, f₁, f₂ with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ => simp
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => simp
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => simp
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => simp
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₁, _ =>
              have hle := leOfHom f₁; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨_ + 2, hi⟩⟩, _, _, _, _ => exact absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _, _, _ => exact absurd hj (by omega)
            | _, _, ⟨⟨_ + 2, hl⟩⟩, _, _ => exact absurd hl (by omega) }
    let E := (e ≫ p).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have hE0 : E.obj 0 = pVal q₁ := by
      have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (ConcreteCategory.congr_hom ((e ≫ p).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (Functor.const _).obj q₁ :=
        nerve_zero_ext rfl
      change (p.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).obj 0 = E.obj 0 at hnat
      rw [he0] at hnat
      exact hnat.symm
    have hE1 : E.obj 1 = pVal q₂ := by
      have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (ConcreteCategory.congr_hom ((e ≫ p).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he1 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (Functor.const _).obj q₂ :=
        nerve_zero_ext rfl
      change (p.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).obj 0 = E.obj 1 at hnat
      rw [he1] at hnat
      exact hnat.symm
    rwa [hE0, hE1] at hle
  let c : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  rw [IsColimitDiagram, IsInfinityColimit, isInitial_iff_boundary]
  intro n g hg0
  let gm : simplicialJoin (nerve Q) (boundary (n + 1) : SSet.{u}) ⟶ nerve P :=
    (simplicialUndercategoryHomEquiv p (boundary (n + 1)) g).val
  have hgm_inl : simplicialJoinInl (nerve Q) (boundary (n + 1)) ≫ gm = p :=
    (simplicialUndercategoryHomEquiv p (boundary (n + 1)) g).property
  let vtx : Fin (n + 2) → (boundary (n + 1) : SSet.{u}) _⦋0⦌ := fun k ↦
    ⟨stdSimplex.obj₀Equiv.symm k, by rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial⟩
  let val : Fin (n + 2) → P := fun k ↦
    ((simplicialJoinInr (nerve Q) (boundary (n + 1)) ≫ gm).app (op ⦋0⦌) (vtx k)).obj 0
  have hv0_eq : val 0 = y := by
    have hbfv : vtx 0 = boundaryFirstVertex n := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h0 : g.app (op ⦋0⦌) (vtx 0) = c := by rw [hbfv]; exact hg0
    have hcone : SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) (vtx 0)) =
        SSet.yonedaEquiv.symm (vtx 0) ≫ g := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hc_eq : SSet.yonedaEquiv.symm c =
        (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨pBar, rfl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨pBar, rfl⟩
    have hdiag : simplicialJoinBifunctor.map (𝟙 (nerve Q) ×ₘ SSet.yonedaEquiv.symm (vtx 0)) ≫ gm =
        pBar := by
      have h1 := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv p Δ[0] u).val)
        (hcone.symm.trans ((congrArg SSet.yonedaEquiv.symm h0).trans hc_eq))
      simpa only [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply] using h1
    have hpt := congrArg (fun m : simplicialJoin (nerve Q) (Δ[0] : SSet.{u}) ⟶ nerve P ↦
      ((simplicialJoinInr (nerve Q) Δ[0] ≫ m).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)
      hdiag
    have h1 : (simplicialJoinInr (nerve Q) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (nerve Q) ×ₘ SSet.yonedaEquiv.symm (vtx 0)) ≫ gm).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInr (nerve Q) (boundary (n + 1)) ≫ gm).app (op ⦋0⦌) (vtx 0) := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      change (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm (vtx 0)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      have hid : (SSet.yonedaEquiv.symm (vtx 0)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vtx 0 :=
        Equiv.apply_symm_apply SSet.yonedaEquiv (vtx 0)
      rw [hid]
    rw [h1] at hpt
    have hid0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌) =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    rw [hid0] at hpt
    exact hpt
  have hQ_le : ∀ (q : Q) (k : Fin (n + 2)), pVal q ≤ val k := by
    intro q k
    let vk : (Δ[0] : SSet.{u}) ⟶ boundary (n + 1) := SSet.yonedaEquiv.symm (vtx k)
    let m : simplicialJoin (nerve Q) (nerve (Discrete PUnit.{u + 1})) ⟶ nerve P :=
      simplicialJoinBifunctor.map (𝟙 (nerve Q) ×ₘ stdZeroIsoPUnit.inv ≫ vk) ≫ gm
    let eJoin : (Δ[1] : SSet.{u}) ⟶ nerve (Join Q (Discrete PUnit.{u + 1})) :=
      (stdSimplex.isoNerve 1).hom ≫ nerveMap
        { obj := fun t ↦ if t.down.val = 0 then .left q else .right ⟨PUnit.unit⟩
          map := fun {i j} hij ↦
            match i, j, (leOfHom hij : i ≤ j) with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => ULift.up (𝟙 q)
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => PUnit.unit
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h =>
              have h' : (1 : ℕ) ≤ 0 := h; absurd h' (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => ULift.up (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}))
            | ⟨⟨_ + 2, hi⟩⟩, _, _ => absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _ => absurd hj (by omega)
          map_id := fun i ↦ by
            match i with
            | ⟨⟨0, _⟩⟩ => rfl
            | ⟨⟨1, _⟩⟩ => rfl
            | ⟨⟨_ + 2, hi⟩⟩ => exact absurd hi (by omega)
          map_comp := fun {i j l} f₁ f₂ ↦ by
            match i, j, l, f₁, f₂ with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ =>
              dsimp only; change ULift.up (𝟙 q) = ULift.up (𝟙 q ≫ 𝟙 q); rw [Category.id_comp]
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₁, _ =>
              have hle := leOfHom f₁; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨_ + 2, hi⟩⟩, _, _, _, _ => exact absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _, _, _ => exact absurd hj (by omega)
            | _, _, ⟨⟨_ + 2, hl⟩⟩, _, _ => exact absurd hl (by omega) }
    let edge : (Δ[1] : SSet.{u}) ⟶ nerve P :=
      eJoin ≫ (nerveJoinIso Q (Discrete PUnit.{u + 1})).hom ≫ m
    let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have hE0 : E.obj 0 = pVal q := by
      have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he0 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (nerveMap (Join.inclLeft Q (Discrete PUnit.{u + 1}))).app (op ⦋0⦌)
            ((Functor.const _).obj q) :=
        nerve_zero_ext rfl
      have h1 : nerveMap (Join.inclLeft Q (Discrete PUnit.{u + 1})) ≫
          (nerveJoinIso Q (Discrete PUnit.{u + 1})).hom ≫ m = p := by
        rw [← Category.assoc, ← nerveJoinIso_inl', Category.assoc (simplicialJoinInl _ _),
          Iso.inv_hom_id, Category.comp_id]
        dsimp only [m]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hgm_inl]
      have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          p.app (op ⦋0⦌) ((Functor.const _).obj q) := by
        dsimp only [edge]
        change ((nerveJoinIso _ _).hom ≫ m).app (op ⦋0⦌) (eJoin.app (op ⦋0⦌) _) = _
        rw [he0]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
      rw [hpt] at hnat
      exact hnat.symm
    have hE1 : E.obj 1 = val k := by
      have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he1 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (nerveMap (Join.inclRight Q (Discrete PUnit.{u + 1}))).app (op ⦋0⦌)
            ((Functor.const _).obj ⟨PUnit.unit⟩) := by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
        · fin_cases i; rfl
        · fin_cases i; fin_cases j; exact ULift.ext (Subsingleton.elim _ _)
      have h1 : nerveMap (Join.inclRight Q (Discrete PUnit.{u + 1})) ≫
          (nerveJoinIso Q (Discrete PUnit.{u + 1})).hom ≫ m =
          stdZeroIsoPUnit.inv ≫ vk ≫ simplicialJoinInr _ _ ≫ gm := by
        rw [← Category.assoc, ← nerveJoinIso_inr', Category.assoc (simplicialJoinInr _ _),
          Iso.inv_hom_id, Category.comp_id]
        dsimp only [m]
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Category.assoc]
      have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (nerveMap (Join.inclRight Q (Discrete PUnit.{u + 1})) ≫
            (nerveJoinIso Q (Discrete PUnit.{u + 1})).hom ≫ m).app (op ⦋0⦌)
            ((Functor.const _).obj ⟨PUnit.unit⟩) := by
        dsimp only [edge]
        change ((nerveJoinIso _ _).hom ≫ m).app (op ⦋0⦌) (eJoin.app (op ⦋0⦌) _) = _
        rw [he1]; rfl
      rw [hpt, h1] at hnat
      have hvk : vk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vtx k :=
        Equiv.apply_symm_apply SSet.yonedaEquiv (vtx k)
      have hinv0 : stdZeroIsoPUnit.inv.app (op ⦋0⦌) ((Functor.const _).obj ⟨PUnit.unit⟩) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      change ((simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
        (vk.app (op ⦋0⦌) (stdZeroIsoPUnit.inv.app (op ⦋0⦌) ((Functor.const _).obj ⟨PUnit.unit⟩)))).obj 0 =
        E.obj 1 at hnat
      rw [hinv0, hvk] at hnat
      exact hnat.symm
    rwa [hE0, hE1] at hle
  have hval_mono : ∀ i j : Fin (n + 2), i ≤ j → val i ≤ val j := by
    intro i j hij
    cases n with
    | zero =>
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · change val 0 ≤ val 1
        rw [hv0_eq]
        exact hLUB (val 1) (fun q ↦ hQ_le q 1)
      · exact absurd hij (by decide)
      · exact le_rfl
    | succ m =>
      have hex : ∃ a : Fin (m + 3), a ≠ i ∧ a ≠ j := by
        have h01 : (0 : Fin (m + 3)) ≠ 1 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)] at this
        have h02 : (0 : Fin (m + 3)) ≠ 2 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
        have h12 : (1 : Fin (m + 3)) ≠ 2 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega),
            Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
        by_cases h0 : (0 : Fin (m + 3)) ≠ i ∧ (0 : Fin (m + 3)) ≠ j
        · exact ⟨0, h0⟩
        · by_cases h1 : (1 : Fin (m + 3)) ≠ i ∧ (1 : Fin (m + 3)) ≠ j
          · exact ⟨1, h1⟩
          · refine ⟨2, ?_, ?_⟩
            · intro h2; subst h2
              rcases not_and_or.1 h0 with h0 | h0
              · exact h02 (not_not.1 h0)
              · rcases not_and_or.1 h1 with h1 | h1
                · exact h12 (not_not.1 h1)
                · exact h01 ((not_not.1 h0).trans (not_not.1 h1).symm)
            · intro h2; subst h2
              rcases not_and_or.1 h0 with h0 | h0
              · rcases not_and_or.1 h1 with h1 | h1
                · exact h01 ((not_not.1 h0).trans (not_not.1 h1).symm)
                · exact h12 (not_not.1 h1)
              · exact h02 (not_not.1 h0)
      obtain ⟨a, hai, haj⟩ := hex
      let e1 : (Δ[1] : SSet.{u}) ⟶ (boundary (m + 2)).toSSet :=
        { app := fun d ↦ TypeCat.ofHom fun s ↦
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
              ⟨fun t ↦ if stdSimplex.asOrderHom s t = 0 then i else j,
               fun u v huv ↦ by
                have h := (stdSimplex.asOrderHom s).monotone huv
                by_cases hu : stdSimplex.asOrderHom s u = 0
                · by_cases hv : stdSimplex.asOrderHom s v = 0
                  · simp [hu, hv]
                  · simp [hu, hv, hij]
                · by_cases hv : stdSimplex.asOrderHom s v = 0
                  · have hlt : (stdSimplex.asOrderHom s u).val ≤ (stdSimplex.asOrderHom s v).val := h
                    have hu1 : (stdSimplex.asOrderHom s u).val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
                    have hv0 : (stdSimplex.asOrderHom s v).val = 0 := congrArg Fin.val hv
                    omega
                  · simp [hu, hv]⟩), by
              rw [mem_boundary_iff_notMem_range]
              refine ⟨a, ?_⟩
              rintro ⟨t, ht⟩
              change (if stdSimplex.asOrderHom s t = 0 then i else j) = a at ht
              split_ifs at ht
              · exact hai ht.symm
              · exact haj ht.symm⟩
          naturality := fun _ _ _ ↦ by ext s; apply Subtype.ext; apply stdSimplex.ext; intro t; rfl }
      let edge : (Δ[1] : SSet.{u}) ⟶ nerve P := e1 ≫ simplicialJoinInr _ _ ≫ gm
      have h0 : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌) (vtx i) := by
        change (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
          (e1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        congr 1
      have h1 : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌) (vtx j) := by
        change (simplicialJoinInr _ _ ≫ gm).app (op ⦋0⦌)
          (e1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
        congr 1
      let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      have hE0 : E.obj 0 = val i := by
        have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
          (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [CategoryTheory.types_comp_apply] at hnat
        have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg, h0] at hnat
        exact hnat.symm
      have hE1 : E.obj 1 = val j := by
        have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
          (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [CategoryTheory.types_comp_apply] at hnat
        have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg, h1] at hnat
        exact hnat.symm
      rwa [hE0, hE1] at hle
  let Hfun : Join Q (ULift.{u} (Fin (n + 2))) ⥤ P :=
    { obj := fun x ↦ match x with
        | .left q => pVal q
        | .right k => val k.down
      map := fun {x y} h ↦
        match x, y, h with
        | .left q, .left r, h => homOfLE (hpVal_mono h.down)
        | .left q, .right k, _ => homOfLE (hQ_le q k.down)
        | .right _, .left _, h => (h : PEmpty).elim
        | .right k, .right l, h =>
          have hkl : k ≤ l := leOfHom h.down
          homOfLE (hval_mono k.down l.down hkl) }
  let H : simplicialJoin (nerve Q) (Δ[n + 1] : SSet.{u}) ⟶ nerve P :=
    simplicialJoinBifunctor.map (𝟙 (nerve Q) ×ₘ (stdSimplex.isoNerve (n + 1)).hom) ≫
      (nerveJoinIso Q (ULift.{u} (Fin (n + 2)))).inv ≫ nerveMap Hfun
  have hH_inl : simplicialJoinInl (nerve Q) Δ[n + 1] ≫ H = p := by
    dsimp only [H]
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    apply nerve_preorder_hom_ext
    intro x
    have hx : x = (Functor.const _).obj (x.obj 0) := nerve_zero_ext rfl
    conv_rhs => rw [hx]
    rfl
  refine ⟨(simplicialUndercategoryHomEquiv p Δ[n + 1]).symm ⟨H, hH_inl⟩, ?_⟩
  apply (simplicialUndercategoryHomEquiv p (boundary (n + 1))).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  apply nerve_preorder_join_hom_ext
  · intro x
    have h1 : simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ (boundary (n + 1)).ι) ≫ H = p := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hH_inl]
    rw [h1, hgm_inl]
  · intro z
    have h1 : simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ (boundary (n + 1)).ι) ≫ H =
        (boundary (n + 1)).ι ≫ (stdSimplex.isoNerve (n + 1)).hom ≫
          nerveMap (Join.inclRight Q (ULift.{u} (Fin (n + 2)))) ≫ nerveMap Hfun := by
      dsimp only [H]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
    rw [h1]
    have hz : z = vtx (stdSimplex.asOrderHom z.1 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [hz]
    rfl

/-- In `nerve P` for any preorder `P`, any constant right cone `Δ⁰ ⋆ Δ⁰ ⟶ nerve P` at `x : P` is a
colimit diagram for the point `x : Δ⁰ ⟶ nerve P`. -/
private theorem isColimitDiagram_const_point {P : Type u} [Preorder P] (x : P) :
    let px : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.yonedaEquiv.symm (nervePt x)
    let pBar : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve P :=
      stdSimplex.isTerminalObj₀.from _ ≫ px
    simplicialJoinInl Δ[0] Δ[0] ≫ pBar = px ∧
      IsColimitDiagram pBar ∧
      (rightConePoint pBar).obj 0 = x := by
  intro px pBar
  have hrest : simplicialJoinInl Δ[0] Δ[0] ≫ pBar = px := by
    dsimp only [pBar]
    rw [← Category.assoc]
    have ht : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        stdSimplex.isTerminalObj₀.from (simplicialJoin Δ[0] Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
  have hpt : (rightConePoint pBar).obj 0 = x := by
    dsimp only [rightConePoint, pBar]
    rw [← Category.assoc]
    have ht : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
        stdSimplex.isTerminalObj₀.from (simplicialJoin Δ[0] Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
    dsimp only [px]
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨hrest, ?_, hpt⟩
  -- Pull back along `Δ⁰ ≅ nerve (Discrete PUnit)` and apply `isColimitDiagram_nerve_of_isLUB`
  let e := stdZeroIsoPUnit.{u}
  let qBar : simplicialJoin (nerve (Discrete PUnit.{u + 1})) (Δ[0] : SSet.{u}) ⟶ nerve P :=
    simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫ pBar
  have hq : IsColimitDiagram qBar := by
    apply isColimitDiagram_nerve_of_isLUB
    intro z hz
    have hqpt : (rightConePoint qBar).obj 0 = x := by
      dsimp only [rightConePoint, qBar]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      exact hpt
    rw [hqpt]
    have hz0 := hz ⟨PUnit.unit⟩
    have hval : ((simplicialJoinInl (nerve (Discrete PUnit.{u + 1})) Δ[0] ≫ qBar).app (op ⦋0⦌)
        ((Functor.const _).obj ⟨PUnit.unit⟩)).obj 0 = x := by
      dsimp only [qBar]
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hrest]
      change (px.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) ((Functor.const _).obj ⟨PUnit.unit⟩))).obj 0 = x
      have h0 : e.inv.app (op ⦋0⦌) ((Functor.const _).obj ⟨PUnit.unit⟩) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      rw [h0]
      exact congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (Equiv.apply_symm_apply SSet.yonedaEquiv ((Functor.const _).obj x))
    rwa [hval] at hz0
  -- Transfer `IsColimitDiagram` across the isomorphism `e : Δ⁰ ≅ nerve (Discrete PUnit)`
  let p := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ pBar
  let q := simplicialJoinInl (nerve (Discrete PUnit.{u + 1})) (Δ[0] : SSet.{u}) ≫ qBar
  have hpq : e.hom ≫ q = p := by
    dsimp only [p, q, qBar]
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      ← Category.assoc, Iso.hom_inv_id_assoc]
  let eUnder : simplicialUndercategory q ≅ simplicialUndercategory p :=
    { hom := simplicialUndercategoryChange (r := p) q e.hom (𝟙 _) (by rw [Category.comp_id, hpq])
      inv := simplicialUndercategoryChange (r := q) p e.inv (𝟙 _) (by
        rw [Category.comp_id, ← hpq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T u
        change (u ≫ _) ≫ _ = u
        apply (simplicialUndercategoryHomEquiv q T.unop).injective; apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
          Category.comp_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Iso.inv_hom_id, Category.id_comp]
        have hid : simplicialJoinBifunctor.map
            (𝟙 (nerve (Discrete PUnit.{u + 1})) ×ₘ 𝟙 T.unop) = 𝟙 _ :=
          simplicialJoinBifunctor.map_id (_, _)
        rw [hid, Category.id_comp]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T u
        change (u ≫ _) ≫ _ = u
        apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
          Category.comp_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Iso.hom_inv_id, Category.id_comp]
        have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 T.unop) = 𝟙 _ :=
          simplicialJoinBifunctor.map_id (_, _)
        rw [hid, Category.id_comp] }
  have hmap : eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv q).symm ⟨qBar, rfl⟩) =
      (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩ := by
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    have hcomp : SSet.yonedaEquiv.symm
        (eUnder.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv q).symm ⟨qBar, rfl⟩)) =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv q).symm ⟨qBar, rfl⟩) ≫ eUnder.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hq1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv q).symm ⟨qBar, rfl⟩) =
        (simplicialUndercategoryHomEquiv q Δ[0]).symm ⟨qBar, rfl⟩ := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply q ⟨qBar, rfl⟩
    have hp1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩) =
        (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨pBar, rfl⟩ := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply p ⟨pBar, rfl⟩
    rw [hcomp, hp1, Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, hq1, Equiv.apply_symm_apply]
    dsimp only [qBar]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Iso.hom_inv_id, Category.id_comp]
    have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (_, _)
    rw [hid, Category.id_comp]
  rw [IsColimitDiagram, IsInfinityColimit] at hq ⊢
  rw [← hmap]
  rw [isInitial_iff_boundary] at hq ⊢
  intro n g hg
  have hg' : (g ≫ eUnder.inv).app (op ⦋0⦌) (boundaryFirstVertex n) =
      (simplicialUndercategoryVertexEquiv q).symm ⟨qBar, rfl⟩ := by
    change eUnder.inv.app (op ⦋0⦌) (g.app (op ⦋0⦌) (boundaryFirstVertex n)) = _
    rw [hg]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eUnder.hom_inv_id (op ⦋0⦌)) _
  obtain ⟨h, hh⟩ := hq n (g ≫ eUnder.inv) hg'
  refine ⟨h ≫ eUnder.hom, ?_⟩
  have h' := congrArg (· ≫ eUnder.hom) hh
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'

/-- In `nerve P`, any cocone `c` under `discreteDiagram X` satisfies `X a ≤ (proj c).obj 0` for
every `a : A`. -/
private theorem discreteDiagram_le_of_cocone {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (c : (simplicialUndercategory (discreteDiagram X)) _⦋0⦌) (a : A) :
    (X a).obj 0 ≤ ((simplicialUndercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) c).obj 0 := by
  let f : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ nerve P :=
    (simplicialUndercategoryHomEquiv (discreteDiagram X) Δ[0] (SSet.yonedaEquiv.symm c)).val
  have hf_inl : simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ f = discreteDiagram X :=
    (simplicialUndercategoryHomEquiv (discreteDiagram X) Δ[0] (SSet.yonedaEquiv.symm c)).property
  have hf_inr : simplicialJoinInr (nerve (Discrete A)) Δ[0] ≫ f =
      SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryProjection (discreteDiagram X) :=
    (simplicialUndercategoryProjection_homEquiv (discreteDiagram X) (SSet.yonedaEquiv.symm c)).symm
  let eJoin : (Δ[1] : SSet.{u}) ⟶ nerve (Join (Discrete A) (Discrete PUnit.{u + 1})) :=
    (stdSimplex.isoNerve 1).hom ≫ nerveMap
      { obj := fun t ↦ if t.down.val = 0 then .left ⟨a⟩ else .right ⟨PUnit.unit⟩
        map := fun {i j} hij ↦
          match i, j, (leOfHom hij : i ≤ j) with
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => ULift.up (𝟙 _)
          | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => PUnit.unit
          | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h =>
            have h' : (1 : ℕ) ≤ 0 := h; absurd h' (by omega)
          | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => ULift.up (𝟙 _)
          | ⟨⟨_ + 2, hi⟩⟩, _, _ => absurd hi (by omega)
          | _, ⟨⟨_ + 2, hj⟩⟩, _ => absurd hj (by omega)
        map_id := fun i ↦ by
          match i with
          | ⟨⟨0, _⟩⟩ => rfl
          | ⟨⟨1, _⟩⟩ => rfl
          | ⟨⟨_ + 2, hi⟩⟩ => exact absurd hi (by omega)
        map_comp := fun {i j l} f₁ f₂ ↦ by
          match i, j, l, f₁, f₂ with
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ => rfl
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
          | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
          | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
          | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
            have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
          | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₁, _ =>
            have hle := leOfHom f₁; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
          | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
            have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
          | ⟨⟨_ + 2, hi⟩⟩, _, _, _, _ => exact absurd hi (by omega)
          | _, ⟨⟨_ + 2, hj⟩⟩, _, _, _ => exact absurd hj (by omega)
          | _, _, ⟨⟨_ + 2, hl⟩⟩, _, _ => exact absurd hl (by omega) }
  let edge : (Δ[1] : SSet.{u}) ⟶ nerve P :=
    eJoin ≫ (nerveJoinIso (Discrete A) (Discrete PUnit.{u + 1})).hom ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete A)) ×ₘ stdZeroIsoPUnit.inv) ≫ f
  let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have hE0 : E.obj 0 = (X a).obj 0 := by
    have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
      (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    simp only [CategoryTheory.types_comp_apply] at hnat
    have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [harg] at hnat
    have he0 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (nerveMap (Join.inclLeft (Discrete A) (Discrete PUnit.{u + 1}))).app (op ⦋0⦌)
          ((Functor.const _).obj ⟨a⟩) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
      · fin_cases i; rfl
      · fin_cases i; fin_cases j; exact ULift.ext (Subsingleton.elim _ _)
    have h1 : nerveMap (Join.inclLeft (Discrete A) (Discrete PUnit.{u + 1})) ≫
        (nerveJoinIso (Discrete A) (Discrete PUnit.{u + 1})).hom ≫
        simplicialJoinBifunctor.map (𝟙 (nerve (Discrete A)) ×ₘ stdZeroIsoPUnit.inv) ≫ f =
        discreteDiagram X := by
      rw [← Category.assoc, ← nerveJoinIso_inl', Category.assoc (simplicialJoinInl _ _),
        Iso.inv_hom_id, Category.comp_id, ← Category.assoc, simplicialJoinInl_naturality,
        Category.id_comp, hf_inl]
    have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (discreteDiagram X).app (op ⦋0⦌) ((Functor.const _).obj ⟨a⟩) := by
      dsimp only [edge]
      rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, he0]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
    rw [hpt, discreteDiagram_app_zero] at hnat
    exact hnat.symm
  have hE1 : E.obj 1 =
      ((simplicialUndercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) c).obj 0 := by
    have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
      (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    simp only [CategoryTheory.types_comp_apply] at hnat
    have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [harg] at hnat
    have he1 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (nerveMap (Join.inclRight (Discrete A) (Discrete PUnit.{u + 1}))).app (op ⦋0⦌)
          (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
      · fin_cases i; rfl
      · fin_cases i; fin_cases j; exact ULift.ext (Subsingleton.elim _ _)
    have h1 : nerveMap (Join.inclRight (Discrete A) (Discrete PUnit.{u + 1})) ≫
        (nerveJoinIso (Discrete A) (Discrete PUnit.{u + 1})).hom ≫
        simplicialJoinBifunctor.map (𝟙 (nerve (Discrete A)) ×ₘ stdZeroIsoPUnit.inv) ≫ f =
        stdZeroIsoPUnit.inv ≫ SSet.yonedaEquiv.symm c ≫
          simplicialUndercategoryProjection (discreteDiagram X) := by
      rw [← Category.assoc, ← nerveJoinIso_inr', Category.assoc (simplicialJoinInr _ _),
        Iso.inv_hom_id, Category.comp_id, ← Category.assoc, simplicialJoinInr_naturality,
        Category.assoc, hf_inr]
    have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (stdZeroIsoPUnit.inv ≫ SSet.yonedaEquiv.symm c ≫
          simplicialUndercategoryProjection (discreteDiagram X)).app (op ⦋0⦌)
          (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) := by
      dsimp only [edge]
      rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, he1]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
    rw [hpt] at hnat
    have hinv0 : stdZeroIsoPUnit.inv.app (op ⦋0⦌)
        (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) =
        stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    have hc0 : (SSet.yonedaEquiv.symm c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c := by
      have hid : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌) =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      rw [hid]
      exact Equiv.apply_symm_apply SSet.yonedaEquiv c
    rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, hinv0,
      NatTrans.comp_app, CategoryTheory.types_comp_apply, hc0] at hnat
    exact hnat.symm
  rwa [hE0, hE1] at hle

/-- Construct a coproduct diagram `N(Discrete A) ⋆ Δ⁰ ⟶ nerve P` at any upper bound `y : P` of
`X : A → (nerve P) _⦋0⦌`. -/
private def mkDiscreteCone {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (y : P) (hy : ∀ a : A, (X a).obj 0 ≤ y) :
    simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ nerve P :=
  simplicialJoinBifunctor.map (𝟙 (nerve (Discrete A)) ×ₘ stdZeroIsoPUnit.hom) ≫
    (nerveJoinIso (Discrete A) (Discrete PUnit.{u + 1})).inv ≫
    nerveMap
      { obj := fun t ↦ match t with
          | .left ⟨a⟩ => (X a).obj 0
          | .right _ => y
        map := fun {x₁ x₂} h ↦
          match x₁, x₂, h with
          | .left ⟨a⟩, .left ⟨b⟩, h => by
            obtain rfl : a = b := Discrete.eq_of_hom h.down
            exact homOfLE le_rfl
          | .left ⟨a⟩, .right _, _ => homOfLE (hy a)
          | .right _, .left _, h => (h : PEmpty).elim
          | .right _, .right _, _ => homOfLE le_rfl }

private theorem mkDiscreteCone_inl {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (y : P) (hy : ∀ a : A, (X a).obj 0 ≤ y) :
    simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ mkDiscreteCone X y hy = discreteDiagram X := by
  dsimp only [mkDiscreteCone]
  rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
  apply nerve_preorder_hom_ext
  intro x
  have hx : x = (Functor.const _).obj (x.obj 0) := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
    · fin_cases i; rfl
    · fin_cases i; fin_cases j; exact Subsingleton.elim _ _
  conv_rhs => rw [hx]
  rw [discreteDiagram_app_zero]
  rfl

private theorem mkDiscreteCone_rightConePoint {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (y : P) (hy : ∀ a : A, (X a).obj 0 ≤ y) :
    (rightConePoint (mkDiscreteCone X y hy)).obj 0 = y := by
  dsimp only [rightConePoint, mkDiscreteCone]
  rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
  rfl

/-- If `y : P` is the least upper bound of `X : A → (nerve P) _⦋0⦌`, then `y` is the cone object
of a coproduct of `X` in `nerve P`. -/
private theorem exists_isCoproduct_nerve_of_isLUB {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (y : P)
    (hy : ∀ a : A, (X a).obj 0 ≤ y)
    (hLUB : ∀ z : P, (∀ a : A, (X a).obj 0 ≤ z) → y ≤ z) :
    ∃ d, IsCoproduct X d ∧
      ((simplicialUndercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) d).obj 0 = y := by
  let f := mkDiscreteCone X y hy
  have hf_inl : simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ f = discreteDiagram X :=
    mkDiscreteCone_inl X y hy
  let d : (simplicialUndercategory (discreteDiagram X)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (discreteDiagram X)).symm ⟨f, hf_inl⟩
  refine ⟨d, ?_, ?_⟩
  · rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram]
    dsimp only [d]
    rw [Equiv.apply_symm_apply]
    apply isColimitDiagram_nerve_of_isLUB
    intro z hz
    rw [mkDiscreteCone_rightConePoint]
    refine hLUB z fun a ↦ ?_
    have hza := hz ⟨a⟩
    rwa [hf_inl, discreteDiagram_app_zero] at hza
  · have hd_eq : SSet.yonedaEquiv.symm d =
        (simplicialUndercategoryHomEquiv (discreteDiagram X) Δ[0]).symm ⟨f, hf_inl⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply _ _
    have hproj : (simplicialUndercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) d =
        rightConePoint f := by
      dsimp only [rightConePoint]
      have h1 := simplicialUndercategoryProjection_homEquiv (discreteDiagram X)
        (SSet.yonedaEquiv.symm d)
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hd_eq, Equiv.apply_symm_apply] at h2
      exact h2
    rw [hproj, mkDiscreteCone_rightConePoint]

/-! ### Example 1: Positive coproduct decomposition in `N(Fin 2)` -/

/-- The 2-element poset `0 ≤ 1` in `Type u`. -/
abbrev TwoPoset : Type u := ULift.{u} (Fin 2)

/-- The ∞-category `N(Fin 2)`. -/
abbrev Two : SSet.{u} := nerve TwoPoset.{u}

/-- **Positive coproduct decomposition witness.** In `N(Fin 2)`, let `p₀ : Δ⁰ ⟶ N(Fin 2)` pick out
`1` (colimit `1`) and `p₁ : Δ⁰ ⟶ N(Fin 2)` pick out `0` (colimit `0`). Their coproduct `{1, 0}` in
`N(Fin 2)` has cone object `1` (and NOT `0`), so `exists_isInfinityColimit_sigma_with_vertex_iff`
deduces that `p₀ ∐ p₁` has a colimit with cone object `1` and has NO colimit with cone object `0`. -/
example :
    let K : ULift.{u} (Fin 2) → SSet.{u} := fun _ ↦ (Δ[0] : SSet.{u})
    let p : ∀ α : ULift.{u} (Fin 2), K α ⟶ Two.{u} := fun α ↦
      SSet.yonedaEquiv.symm (nervePt (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩)
    (∃ c, IsInfinityColimit (Sigma.desc p) c ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c =
          nervePt (P := TwoPoset.{u}) ⟨1⟩) ∧
      ¬ (∃ c, IsInfinityColimit (Sigma.desc p) c ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c =
          nervePt (P := TwoPoset.{u}) ⟨0⟩) := by
  intro K p
  let pBar : ∀ α : ULift.{u} (Fin 2), simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ Two.{u} :=
    fun α ↦ stdSimplex.isTerminalObj₀.from _ ≫ p α
  have hrest : ∀ α, simplicialJoinInl (K α) Δ[0] ≫ pBar α = p α := fun α ↦
    (isColimitDiagram_const_point (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩).1
  have hcolim : ∀ α, IsColimitDiagram (pBar α) := fun α ↦
    (isColimitDiagram_const_point (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩).2.1
  have hpt : ∀ α, (rightConePoint (pBar α)).obj 0 = ⟨if α.down = 0 then 1 else 0⟩ := fun α ↦
    (isColimitDiagram_const_point (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩).2.2
  constructor
  · rw [exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim]
    obtain ⟨d, hd, hdy⟩ := exists_isCoproduct_nerve_of_isLUB (P := TwoPoset.{u})
      (fun α ↦ rightConePoint (pBar α)) ⟨1⟩
      (fun α ↦ by rw [hpt α]; change (if α.down = 0 then (1 : Fin 2) else 0) ≤ 1; split_ifs <;> decide)
      (fun z hz ↦ by
        have h0 := hz ⟨0⟩
        rw [hpt ⟨0⟩] at h0
        exact h0)
    refine ⟨d, hd, ?_⟩
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    exact hdy
  · rw [exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim]
    rintro ⟨d, _, hd0⟩
    have hle := discreteDiagram_le_of_cocone (P := TwoPoset.{u})
      (fun α ↦ rightConePoint (pBar α)) d ⟨0⟩
    rw [hd0, hpt ⟨0⟩] at hle
    exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)

/-! ### Example 2: Negative control — colimits exist, coproduct does NOT exist -/

/-- The 3-element V-shaped poset `{(0,0), (1,0), (0,1)}` with no top element. -/
abbrev VPoset : Type u := ULift.{u} { p : Fin 2 × Fin 2 // p ≠ (1, 1) }

/-- **Negative control for HTT Proposition 4.4.1.1.** In `N(VPoset)`, take `p₀ : Δ⁰ ⟶ N(VPoset)`
picking `(1,0)` and `p₁ : Δ⁰ ⟶ N(VPoset)` picking `(0,1)`. Each `p_α` has a colimit in `N(VPoset)`,
yet `{(1,0), (0,1)}` has NO coproduct (no object lies above both `(1,0)` and `(0,1)`). By
`exists_isInfinityColimit_sigma_iff`, `p₀ ∐ p₁` has NO colimit in `N(VPoset)`. -/
example :
    let K : ULift.{u} (Fin 2) → SSet.{u} := fun _ ↦ (Δ[0] : SSet.{u})
    let v : ULift.{u} (Fin 2) → VPoset.{u} := fun α ↦
      if α.down = 0 then ⟨⟨(1, 0), by decide⟩⟩ else ⟨⟨(0, 1), by decide⟩⟩
    let p : ∀ α : ULift.{u} (Fin 2), K α ⟶ nerve VPoset.{u} := fun α ↦
      SSet.yonedaEquiv.symm (nervePt (P := VPoset.{u}) (v α))
    (∀ α, ∃ c, IsInfinityColimit (p α) c) ∧
      ¬ (∃ c, IsInfinityColimit (Sigma.desc p) c) := by
  intro K v p
  let pBar : ∀ α : ULift.{u} (Fin 2), simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ nerve VPoset.{u} :=
    fun α ↦ stdSimplex.isTerminalObj₀.from _ ≫ p α
  have hrest : ∀ α, simplicialJoinInl (K α) Δ[0] ≫ pBar α = p α := fun α ↦
    (isColimitDiagram_const_point (P := VPoset.{u}) (v α)).1
  have hcolim : ∀ α, IsColimitDiagram (pBar α) := fun α ↦
    (isColimitDiagram_const_point (P := VPoset.{u}) (v α)).2.1
  have hpt : ∀ α, (rightConePoint (pBar α)).obj 0 = v α := fun α ↦
    (isColimitDiagram_const_point (P := VPoset.{u}) (v α)).2.2
  refine ⟨fun α ↦ ⟨(simplicialUndercategoryVertexEquiv (p α)).symm ⟨pBar α, hrest α⟩, ?_⟩, ?_⟩
  · rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcolim α
  · rw [exists_isInfinityColimit_sigma_iff p pBar hrest hcolim]
    rintro ⟨d, _⟩
    let y : VPoset.{u} :=
      ((simplicialUndercategoryProjection
        (discreteDiagram (fun α ↦ rightConePoint (pBar α)))).app (op ⦋0⦌) d).obj 0
    have h0 : v ⟨0⟩ ≤ y := by
      have h := discreteDiagram_le_of_cocone (P := VPoset.{u})
        (fun α ↦ rightConePoint (pBar α)) d ⟨0⟩
      rwa [hpt ⟨0⟩] at h
    have h1 : v ⟨1⟩ ≤ y := by
      have h := discreteDiagram_le_of_cocone (P := VPoset.{u})
        (fun α ↦ rightConePoint (pBar α)) d ⟨1⟩
      rwa [hpt ⟨1⟩] at h
    have h10 : (1 : Fin 2) ≤ y.down.1.1 := h0.1
    have h01 : (1 : Fin 2) ≤ y.down.1.2 := h1.2
    have hy11 : y.down.1 = (1, 1) := by
      rcases y with ⟨⟨⟨a, b⟩, hne⟩⟩
      change (1 : Fin 2) ≤ a at h10
      change (1 : Fin 2) ≤ b at h01
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | (exact absurd h10 (by decide))
        | (exact absurd h01 (by decide))
    exact y.down.2 hy11

/-! ### Example 3: Empty indexing set (`A = PEmpty`) -/

/-- **Empty indexing set witness.** In `N(Fin 2)`, the empty coproduct `∐ (PEmpty.elim)` has
colimit `0` (and NOT `1`), exercising `exists_isInfinityColimit_sigma_with_vertex_iff` for empty
`A`. -/
example :
    let K : PEmpty.{u + 1} → SSet.{u} := PEmpty.elim
    let p : ∀ α : PEmpty.{u + 1}, K α ⟶ Two.{u} := fun α ↦ α.elim
    (∃ c, IsInfinityColimit (Sigma.desc p) c ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c =
          nervePt (P := TwoPoset.{u}) ⟨0⟩) ∧
      ¬ (∃ c, IsInfinityColimit (Sigma.desc p) c ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c =
          nervePt (P := TwoPoset.{u}) ⟨1⟩) := by
  intro K p
  let pBar : ∀ α : PEmpty.{u + 1}, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ Two.{u} :=
    fun α ↦ α.elim
  have hrest : ∀ α, simplicialJoinInl (K α) Δ[0] ≫ pBar α = p α := fun α ↦ α.elim
  have hcolim : ∀ α, IsColimitDiagram (pBar α) := fun α ↦ α.elim
  constructor
  · rw [exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim]
    obtain ⟨d, hd, hdy⟩ := exists_isCoproduct_nerve_of_isLUB (P := TwoPoset.{u})
      (fun α : PEmpty.{u + 1} ↦ rightConePoint (pBar α)) ⟨0⟩
      (fun α ↦ α.elim)
      (fun z _ ↦ show (0 : Fin 2) ≤ z.down from Fin.zero_le _)
    refine ⟨d, hd, ?_⟩
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    exact hdy
  · rw [exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim]
    rintro ⟨d, hd, hd1⟩
    -- If `1` were an initial object of `Two_{∅/}`, there would be an edge `1 → 0` in `Two`, impossible.
    obtain ⟨d₀, _, hd₀0⟩ := exists_isCoproduct_nerve_of_isLUB (P := TwoPoset.{u})
      (fun α : PEmpty.{u + 1} ↦ rightConePoint (pBar α)) ⟨0⟩
      (fun α ↦ α.elim)
      (fun z _ ↦ show (0 : Fin 2) ≤ z.down from Fin.zero_le _)
    let q := discreteDiagram (C := Two.{u}) (fun α : PEmpty.{u + 1} ↦ rightConePoint (pBar α))
    rw [IsCoproduct, IsInfinityColimit, isInitial_iff_boundary] at hd
    let g : (boundary 1).toSSet ⟶ simplicialUndercategory q :=
      { app := fun s ↦ TypeCat.ofHom fun x ↦
          if stdSimplex.asOrderHom x.1 0 = 0 then
            (simplicialUndercategory q).map (SimplexCategory.const s.unop ⦋0⦌ 0).op d
          else
            (simplicialUndercategory q).map (SimplexCategory.const s.unop ⦋0⦌ 0).op d₀
        naturality := fun d₁ d₂ α ↦ by
          ext s
          have hconst : ∀ i : Fin (d₁.unop.len + 1),
              stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
            intro i
            obtain ⟨a, ha⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
            have h0 : stdSimplex.asOrderHom s.1 0 ≠ a := fun h ↦ ha ⟨0, h⟩
            have hi : stdSimplex.asOrderHom s.1 i ≠ a := fun h ↦ ha ⟨i, h⟩
            generalize stdSimplex.asOrderHom s.1 0 = v0 at h0 ⊢
            generalize stdSimplex.asOrderHom s.1 i = vi at hi ⊢
            fin_cases a <;> fin_cases v0 <;> fin_cases vi <;> simp_all
          have heq : stdSimplex.asOrderHom ((boundary 1).toSSet.map α s).1 0 =
              stdSimplex.asOrderHom s.1 0 := hconst (α.unop.toOrderHom 0)
          change (if stdSimplex.asOrderHom ((boundary 1).toSSet.map α s).1 0 = 0 then _ else _) =
            (simplicialUndercategory q).map α (if stdSimplex.asOrderHom s.1 0 = 0 then _ else _)
          rw [heq]
          split_ifs
          · rw [← CategoryTheory.types_comp_apply, ← Functor.map_comp]; rfl
          · rw [← CategoryTheory.types_comp_apply, ← Functor.map_comp]; rfl }
    have hg0 : g.app (op ⦋0⦌) (boundaryFirstVertex 0) = d := by
      have h0 : stdSimplex.asOrderHom (boundaryFirstVertex.{u} 0).1 0 = 0 := rfl
      dsimp only [g, TypeCat.ofHom]
      change (if stdSimplex.asOrderHom (boundaryFirstVertex.{u} 0).1 0 = 0 then
          (simplicialUndercategory q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d
        else (simplicialUndercategory q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d₀) = d
      rw [ite_eq_left_iff.2 (fun hne ↦ absurd h0 hne)]
      have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
      rw [hid, CategoryTheory.Functor.map_id]; rfl
    obtain ⟨f, hf⟩ := hd 0 g hg0
    let edge : (Δ[1] : SSet.{u}) ⟶ Two.{u} := f ≫ simplicialUndercategoryProjection q
    let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hle : (E.obj 0).down ≤ (E.obj 1).down :=
      show E.obj 0 ≤ E.obj 1 from leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have hf0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = d := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌))
        ⟨stdSimplex.obj₀Equiv.symm 0, by rw [boundary_obj_eq_univ 0 1 (by decide)]; trivial⟩
      have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
      change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        if stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 then
          (simplicialUndercategory q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d
        else (simplicialUndercategory q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d₀ at h
      have h0 : stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 := rfl
      rw [ite_eq_left_iff.2 (fun hne ↦ absurd h0 hne), hid, CategoryTheory.Functor.map_id] at h
      exact h
    have hf1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = d₀ := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌))
        ⟨stdSimplex.obj₀Equiv.symm 1, by rw [boundary_obj_eq_univ 0 1 (by decide)]; trivial⟩
      have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
      change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        if stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0 then
          (simplicialUndercategory q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d
        else (simplicialUndercategory q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op d₀ at h
      have h1 : stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 ≠ 0 := by
        decide
      rw [ite_eq_right_iff.2 (fun heq ↦ absurd heq h1), hid, CategoryTheory.Functor.map_id] at h
      exact h
    have hE0 : (E.obj 0).down = 1 := by
      have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      change (((simplicialUndercategoryProjection q).app (op ⦋0⦌)
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).obj 0).down = (E.obj 0).down at hnat
      rw [hf0, hd1] at hnat
      exact hnat.symm
    have hE1 : (E.obj 1).down = 0 := by
      have hnat := congrArg (fun F : Two.{u}.obj (op ⦋0⦌) ↦ (F.obj 0).down)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      change (((simplicialUndercategoryProjection q).app (op ⦋0⦌)
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).obj 0).down = (E.obj 1).down at hnat
      rw [hf1] at hnat
      have h0' : (((simplicialUndercategoryProjection q).app (op ⦋0⦌) d₀).obj 0).down = 0 :=
        congrArg ULift.down hd₀0
      rw [h0'] at hnat
      exact hnat.symm
    rw [hE0, hE1] at hle
    exact absurd hle (by decide)

/-! ### Dual poset-nerve limit toolkit (for discrete diagrams and points) -/

/-- A left cone `pBar : Δ⁰ ⋆ N(Discrete A) ⟶ nerve P` whose cone vertex `y` is a greatest lower
bound of all vertices in `A` is a limit of its restriction to `N(Discrete A)`. -/
private theorem isInfinityLimit_discrete_of_isGLB
    {A P : Type u} [Preorder P]
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ nerve P)
    (hGLB : ∀ z : P,
      (∀ a : A, z ≤ ((simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ pBar).app (op ⦋0⦌)
        (nervePt (P := Discrete A) ⟨a⟩)).obj 0) →
      z ≤ (SSet.yonedaEquiv (simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫ pBar)).obj 0) :
    IsInfinityLimit (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫ pBar)
      (SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv _ Δ[0]).symm ⟨pBar, rfl⟩)) := by
  let p : nerve (Discrete A) ⟶ nerve P := simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ pBar
  let y : P := (SSet.yonedaEquiv (simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫ pBar)).obj 0
  let pVal : A → P := fun a ↦ (p.app (op ⦋0⦌) (nervePt (P := Discrete A) ⟨a⟩)).obj 0
  let c : (simplicialOvercategory p) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨pBar, rfl⟩)
  rw [IsInfinityLimit]
  intro n g hglast
  let gm : simplicialJoin (boundary (n + 1) : SSet.{u}) (nerve (Discrete A)) ⟶ nerve P :=
    (simplicialOvercategoryHomEquiv p (boundary (n + 1)) g).val
  have hgm_inr : simplicialJoinInr (boundary (n + 1)) (nerve (Discrete A)) ≫ gm = p :=
    (simplicialOvercategoryHomEquiv p (boundary (n + 1)) g).property
  let vtx : Fin (n + 2) → (boundary (n + 1) : SSet.{u}) _⦋0⦌ := fun k ↦
    ⟨stdSimplex.obj₀Equiv.symm k, by rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial⟩
  let val : Fin (n + 2) → P := fun k ↦
    ((simplicialJoinInl (boundary (n + 1)) (nerve (Discrete A)) ≫ gm).app (op ⦋0⦌) (vtx k)).obj 0
  have hvlast_eq : val (Fin.last (n + 1)) = y := by
    have hblv : vtx (Fin.last (n + 1)) = boundaryLastVertex n := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h0 : g.app (op ⦋0⦌) (vtx (Fin.last (n + 1))) = c := by rw [hblv]; exact hglast
    have hcone : SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) (vtx (Fin.last (n + 1)))) =
        SSet.yonedaEquiv.symm (vtx (Fin.last (n + 1))) ≫ g := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hc_eq : SSet.yonedaEquiv.symm c =
        (simplicialOvercategoryHomEquiv p Δ[0]).symm ⟨pBar, rfl⟩ :=
      Equiv.symm_apply_apply SSet.yonedaEquiv _
    have hdiag : simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm (vtx (Fin.last (n + 1))) ×ₘ 𝟙 (nerve (Discrete A))) ≫ gm = pBar := by
      have h1 := congrArg (fun u ↦ (simplicialOvercategoryHomEquiv p Δ[0] u).val)
        (hcone.symm.trans ((congrArg SSet.yonedaEquiv.symm h0).trans hc_eq))
      simpa only [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply] using h1
    have hpt := congrArg (fun m : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ nerve P ↦
      ((simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫ m).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)).obj 0) hdiag
    have h1 : (simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (vtx (Fin.last (n + 1))) ×ₘ 𝟙 (nerve (Discrete A))) ≫ gm).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInl (boundary (n + 1)) (nerve (Discrete A)) ≫ gm).app (op ⦋0⦌)
          (vtx (Fin.last (n + 1))) := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change (simplicialJoinInl _ _ ≫ gm).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm (vtx (Fin.last (n + 1)))).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = _
      have hid : (SSet.yonedaEquiv.symm (vtx (Fin.last (n + 1)))).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = vtx (Fin.last (n + 1)) :=
        Equiv.apply_symm_apply SSet.yonedaEquiv (vtx (Fin.last (n + 1)))
      rw [hid]
    rw [h1] at hpt
    have hid0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌) =
        stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
      apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    rw [hid0] at hpt
    exact hpt
  have hle_A : ∀ (k : Fin (n + 2)) (a : A), val k ≤ pVal a := by
    intro k a
    let vk : (Δ[0] : SSet.{u}) ⟶ boundary (n + 1) := SSet.yonedaEquiv.symm (vtx k)
    let m : simplicialJoin (nerve (Discrete PUnit.{u + 1})) (nerve (Discrete A)) ⟶ nerve P :=
      simplicialJoinBifunctor.map (stdZeroIsoPUnit.inv ≫ vk ×ₘ 𝟙 (nerve (Discrete A))) ≫ gm
    let eJoin : (Δ[1] : SSet.{u}) ⟶ nerve (Join (Discrete PUnit.{u + 1}) (Discrete A)) :=
      (stdSimplex.isoNerve 1).hom ≫ nerveMap
        { obj := fun t ↦ if t.down.val = 0 then .left ⟨PUnit.unit⟩ else .right ⟨a⟩
          map := fun {i j} hij ↦
            match i, j, (leOfHom hij : i ≤ j) with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => ULift.up (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}))
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => PUnit.unit
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h =>
              have h' : (1 : ℕ) ≤ 0 := h; absurd h' (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => ULift.up (𝟙 (⟨a⟩ : Discrete A))
            | ⟨⟨_ + 2, hi⟩⟩, _, _ => absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _ => absurd hj (by omega)
          map_id := fun i ↦ by
            match i with
            | ⟨⟨0, _⟩⟩ => rfl
            | ⟨⟨1, _⟩⟩ => rfl
            | ⟨⟨_ + 2, hi⟩⟩ => exact absurd hi (by omega)
          map_comp := fun {i j l} f₁ f₂ ↦ by
            match i, j, l, f₁, f₂ with
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
            | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₁, _ =>
              have hle := leOfHom f₁; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
              have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
            | ⟨⟨_ + 2, hi⟩⟩, _, _, _, _ => exact absurd hi (by omega)
            | _, ⟨⟨_ + 2, hj⟩⟩, _, _, _ => exact absurd hj (by omega)
            | _, _, ⟨⟨_ + 2, hl⟩⟩, _, _ => exact absurd hl (by omega) }
    let edge : (Δ[1] : SSet.{u}) ⟶ nerve P :=
      eJoin ≫ (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).hom ≫ m
    let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    have hE0 : E.obj 0 = val k := by
      have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he0 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) (Discrete A))).app (op ⦋0⦌)
            (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) := nerve_zero_ext rfl
      have h1 : nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) (Discrete A)) ≫
          (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).hom ≫ m =
          stdZeroIsoPUnit.inv ≫ vk ≫ simplicialJoinInl _ _ ≫ gm := by
        rw [← Category.assoc, ← nerveJoinIso_inl', Category.assoc (simplicialJoinInl _ _),
          Iso.inv_hom_id, Category.comp_id]
        dsimp only [m]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, Category.assoc]
      have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (stdZeroIsoPUnit.inv ≫ vk ≫ simplicialJoinInl _ _ ≫ gm).app (op ⦋0⦌)
            (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) := by
        dsimp only [edge]
        rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, he0]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
      rw [hpt] at hnat
      have hinv0 : stdZeroIsoPUnit.inv.app (op ⦋0⦌)
          (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      have hvk : vk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vtx k :=
        Equiv.apply_symm_apply SSet.yonedaEquiv (vtx k)
      rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, hinv0,
        NatTrans.comp_app, CategoryTheory.types_comp_apply, hvk] at hnat
      exact hnat.symm
    have hE1 : E.obj 1 = pVal a := by
      have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      simp only [CategoryTheory.types_comp_apply] at hnat
      have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [harg] at hnat
      have he1 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) (Discrete A))).app (op ⦋0⦌)
            (nervePt (P := Discrete A) ⟨a⟩) := nerve_zero_ext rfl
      have h1 : nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) (Discrete A)) ≫
          (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).hom ≫ m = p := by
        rw [← Category.assoc, ← nerveJoinIso_inr', Category.assoc (simplicialJoinInr _ _),
          Iso.inv_hom_id, Category.comp_id]
        dsimp only [m]
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hgm_inr]
      have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          p.app (op ⦋0⦌) (nervePt (P := Discrete A) ⟨a⟩) := by
        dsimp only [edge]
        rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, he1]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
      rw [hpt] at hnat
      exact hnat.symm
    rwa [hE0, hE1] at hle
  have hval_mono : ∀ i j : Fin (n + 2), i ≤ j → val i ≤ val j := by
    intro i j hij
    cases n with
    | zero =>
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · change val 0 ≤ val (Fin.last 1)
        rw [hvlast_eq]
        exact hGLB (val 0) (fun a ↦ hle_A 0 a)
      · exact absurd hij (by decide)
      · exact le_rfl
    | succ m =>
      have hex : ∃ a : Fin (m + 3), a ≠ i ∧ a ≠ j := by
        have h01 : (0 : Fin (m + 3)) ≠ 1 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)] at this
        have h02 : (0 : Fin (m + 3)) ≠ 2 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
        have h12 : (1 : Fin (m + 3)) ≠ 2 := by
          intro h; have := congrArg Fin.val h
          simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega),
            Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at this
        by_cases h0 : (0 : Fin (m + 3)) ≠ i ∧ (0 : Fin (m + 3)) ≠ j
        · exact ⟨0, h0⟩
        · by_cases h1 : (1 : Fin (m + 3)) ≠ i ∧ (1 : Fin (m + 3)) ≠ j
          · exact ⟨1, h1⟩
          · refine ⟨2, ?_, ?_⟩
            · intro h2; subst h2
              rcases not_and_or.1 h0 with h0 | h0
              · exact h02 (not_not.1 h0)
              · rcases not_and_or.1 h1 with h1 | h1
                · exact h12 (not_not.1 h1)
                · exact h01 ((not_not.1 h0).trans (not_not.1 h1).symm)
            · intro h2; subst h2
              rcases not_and_or.1 h0 with h0 | h0
              · rcases not_and_or.1 h1 with h1 | h1
                · exact h01 ((not_not.1 h0).trans (not_not.1 h1).symm)
                · exact h12 (not_not.1 h1)
              · exact h02 (not_not.1 h0)
      obtain ⟨a, hai, haj⟩ := hex
      let e1 : (Δ[1] : SSet.{u}) ⟶ (boundary (m + 2)).toSSet :=
        { app := fun d ↦ TypeCat.ofHom fun s ↦
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
              ⟨fun t ↦ if stdSimplex.asOrderHom s t = 0 then i else j,
               fun u v huv ↦ by
                have h := (stdSimplex.asOrderHom s).monotone huv
                by_cases hu : stdSimplex.asOrderHom s u = 0
                · by_cases hv : stdSimplex.asOrderHom s v = 0
                  · simp [hu, hv]
                  · simp [hu, hv, hij]
                · by_cases hv : stdSimplex.asOrderHom s v = 0
                  · have hlt : (stdSimplex.asOrderHom s u).val ≤ (stdSimplex.asOrderHom s v).val := h
                    have hu1 : (stdSimplex.asOrderHom s u).val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
                    have hv0 : (stdSimplex.asOrderHom s v).val = 0 := congrArg Fin.val hv
                    omega
                  · simp [hu, hv]⟩), by
              rw [mem_boundary_iff_notMem_range]
              refine ⟨a, ?_⟩
              rintro ⟨t, ht⟩
              change (if stdSimplex.asOrderHom s t = 0 then i else j) = a at ht
              split_ifs at ht
              · exact hai ht.symm
              · exact haj ht.symm⟩
          naturality := fun _ _ _ ↦ by ext s; apply Subtype.ext; apply stdSimplex.ext; intro t; rfl }
      let edge : (Δ[1] : SSet.{u}) ⟶ nerve P := e1 ≫ simplicialJoinInl _ _ ≫ gm
      have h0 : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInl _ _ ≫ gm).app (op ⦋0⦌) (vtx i) := by
        change (simplicialJoinInl _ _ ≫ gm).app (op ⦋0⦌)
          (e1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        congr 1
      have h1 : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (simplicialJoinInl _ _ ≫ gm).app (op ⦋0⦌) (vtx j) := by
        change (simplicialJoinInl _ _ ≫ gm).app (op ⦋0⦌)
          (e1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
        congr 1
      let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      have hE0 : E.obj 0 = val i := by
        have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
          (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [CategoryTheory.types_comp_apply] at hnat
        have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg, h0] at hnat
        exact hnat.symm
      have hE1 : E.obj 1 = val j := by
        have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
          (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        simp only [CategoryTheory.types_comp_apply] at hnat
        have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg, h1] at hnat
        exact hnat.symm
      rwa [hE0, hE1] at hle
  let Hfun : Join (ULift.{u} (Fin (n + 2))) (Discrete A) ⥤ P :=
    { obj := fun x ↦ match x with
        | .left k => val k.down
        | .right ⟨a⟩ => pVal a
      map := fun {x y} h ↦
        match x, y, h with
        | .left k, .left l, h =>
          have hkl : k ≤ l := leOfHom h.down
          homOfLE (hval_mono k.down l.down hkl)
        | .left k, .right ⟨a⟩, _ => homOfLE (hle_A k.down a)
        | .right _, .left _, h => (h : PEmpty).elim
        | .right ⟨a⟩, .right ⟨b⟩, h => by
          obtain rfl : a = b := Discrete.eq_of_hom h.down
          exact homOfLE le_rfl }
  let H : simplicialJoin (Δ[n + 1] : SSet.{u}) (nerve (Discrete A)) ⟶ nerve P :=
    simplicialJoinBifunctor.map ((stdSimplex.isoNerve (n + 1)).hom ×ₘ 𝟙 (nerve (Discrete A))) ≫
      (nerveJoinIso (ULift.{u} (Fin (n + 2))) (Discrete A)).inv ≫ nerveMap Hfun
  have hH_inr : simplicialJoinInr Δ[n + 1] (nerve (Discrete A)) ≫ H = p := by
    dsimp only [H]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
    apply nerve_preorder_hom_ext
    intro x
    have hx : x = nervePt (P := Discrete A) (x.obj 0) := nerve_zero_ext rfl
    conv_rhs => rw [hx]
    rfl
  refine ⟨(simplicialOvercategoryHomEquiv p Δ[n + 1]).symm ⟨H, hH_inr⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv p (boundary (n + 1))).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  apply nerve_preorder_join_hom_ext
  · intro z
    have h1 : simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 _) ≫ H =
        (boundary (n + 1)).ι ≫ (stdSimplex.isoNerve (n + 1)).hom ≫
          nerveMap (Join.inclLeft (ULift.{u} (Fin (n + 2))) (Discrete A)) ≫ nerveMap Hfun := by
      dsimp only [H]
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    rw [h1]
    have hz : z = vtx (stdSimplex.asOrderHom z.1 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [hz]
    rfl
  · intro x
    have h1 : simplicialJoinInr _ _ ≫
        simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 _) ≫ H = p := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hH_inr]
    rw [h1, hgm_inr]

/-- In `nerve P` for any preorder `P`, the constant left cone at `x : P` is a limit of the point
diagram `x : Δ⁰ ⟶ nerve P` with cone object `x`. -/
private theorem exists_isInfinityLimit_const_point {P : Type u} [Preorder P] (x : P) :
    let px : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.yonedaEquiv.symm (nervePt x)
    ∃ c : (simplicialOvercategory px) _⦋0⦌,
      IsInfinityLimit px c ∧
      (simplicialOvercategoryProjection px).app (op ⦋0⦌) c = nervePt x := by
  intro px
  let pBar : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve P :=
    stdSimplex.isTerminalObj₀.from _ ≫ px
  have hrest : simplicialJoinInr Δ[0] Δ[0] ≫ pBar = px := by
    dsimp only [pBar]
    rw [← Category.assoc]
    have ht : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
        stdSimplex.isTerminalObj₀.from (simplicialJoin Δ[0] Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
  have hpt : SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ pBar) = nervePt x := by
    dsimp only [pBar]
    rw [← Category.assoc]
    have ht : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        stdSimplex.isTerminalObj₀.from (simplicialJoin Δ[0] Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [ht, Category.id_comp]
    dsimp only [px]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv (nervePt x)
  let e := stdZeroIsoPUnit.{u}
  let qBar : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete PUnit.{u + 1})) ⟶ nerve P :=
    simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ e.inv) ≫ pBar
  have hq : IsInfinityLimit (simplicialJoinInr Δ[0] (nerve (Discrete PUnit.{u + 1})) ≫ qBar)
      (SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv _ Δ[0]).symm ⟨qBar, rfl⟩)) := by
    apply isInfinityLimit_discrete_of_isGLB
    intro z hz
    have hqpt : (SSet.yonedaEquiv
        (simplicialJoinInl Δ[0] (nerve (Discrete PUnit.{u + 1})) ≫ qBar)).obj 0 = x := by
      dsimp only [qBar]
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hpt]
      rfl
    rw [hqpt]
    have hz0 := hz PUnit.unit
    have hval : ((simplicialJoinInr Δ[0] (nerve (Discrete PUnit.{u + 1})) ≫ qBar).app (op ⦋0⦌)
        (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩)).obj 0 = x := by
      dsimp only [qBar]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hrest,
        NatTrans.comp_app, CategoryTheory.types_comp_apply]
      have h0 : e.inv.app (op ⦋0⦌) (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      rw [h0]
      exact congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
        (Equiv.apply_symm_apply SSet.yonedaEquiv (nervePt x))
    rwa [hval] at hz0
  let q := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete PUnit.{u + 1})) ≫ qBar
  have hpq : e.hom ≫ q = px := by
    dsimp only [q, qBar]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      ← Category.assoc, Iso.hom_inv_id_assoc, hrest]
  let eOver : simplicialOvercategory q ≅ simplicialOvercategory px :=
    { hom := simplicialOvercategoryChange (r := px) q e.hom (𝟙 _) (by rw [Category.comp_id, hpq])
      inv := simplicialOvercategoryChange (r := q) px e.inv (𝟙 _) (by
        rw [Category.comp_id, ← hpq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
      hom_inv_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T u
        change (u ≫ _) ≫ _ = u
        apply (simplicialOvercategoryHomEquiv q T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          Category.comp_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Iso.inv_hom_id, Category.id_comp]
        have hid : simplicialJoinBifunctor.map
            (𝟙 T.unop ×ₘ 𝟙 (nerve (Discrete PUnit.{u + 1}))) = 𝟙 _ :=
          simplicialJoinBifunctor.map_id (_, _)
        rw [hid, Category.id_comp]
      inv_hom_id := by
        apply Yoneda.fullyFaithful.map_injective; ext T u
        change (u ≫ _) ≫ _ = u
        apply (simplicialOvercategoryHomEquiv px T.unop).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change,
          Category.comp_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp,
          prod_comp, Iso.hom_inv_id, Category.id_comp]
        have hid : simplicialJoinBifunctor.map (𝟙 T.unop ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ :=
          simplicialJoinBifunctor.map_id (_, _)
        rw [hid, Category.id_comp] }
  let cq : (simplicialOvercategory q) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv q Δ[0]).symm ⟨qBar, rfl⟩)
  let c : (simplicialOvercategory px) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv px Δ[0]).symm ⟨pBar, hrest⟩)
  have hmap : eOver.hom.app (op ⦋0⦌) cq = c := by
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv px Δ[0]).injective
    apply Subtype.ext
    have hcomp : SSet.yonedaEquiv.symm (eOver.hom.app (op ⦋0⦌) cq) =
        SSet.yonedaEquiv.symm cq ≫ eOver.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hq1 : SSet.yonedaEquiv.symm cq =
        (simplicialOvercategoryHomEquiv q Δ[0]).symm ⟨qBar, rfl⟩ :=
      Equiv.symm_apply_apply SSet.yonedaEquiv _
    have hp1 : SSet.yonedaEquiv.symm c =
        (simplicialOvercategoryHomEquiv px Δ[0]).symm ⟨pBar, hrest⟩ :=
      Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hcomp, hp1, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_change,
      Category.comp_id, hq1, Equiv.apply_symm_apply]
    dsimp only [qBar]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Iso.hom_inv_id, Category.id_comp]
    have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (_, _)
    rw [hid, Category.id_comp]
  refine ⟨c, ?_, ?_⟩
  · rw [← hmap]
    exact IsFinal.map_iso hq eOver
  · have hc1 : SSet.yonedaEquiv.symm c =
        (simplicialOvercategoryHomEquiv px Δ[0]).symm ⟨pBar, hrest⟩ :=
      Equiv.symm_apply_apply SSet.yonedaEquiv _
    have h1 := simplicialOvercategoryProjection_homEquiv px (SSet.yonedaEquiv.symm c)
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hc1, Equiv.apply_symm_apply] at h2
    exact h2.trans hpt

/-- In `nerve P`, any cone `c` over `discreteDiagram X` satisfies `(proj c).obj 0 ≤ X a` for
every `a : A`. -/
private theorem le_discreteDiagram_of_cone {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (c : (simplicialOvercategory (discreteDiagram X)) _⦋0⦌) (a : A) :
    ((simplicialOvercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) c).obj 0 ≤ (X a).obj 0 := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ nerve P :=
    (simplicialOvercategoryHomEquiv (discreteDiagram X) Δ[0] (SSet.yonedaEquiv.symm c)).val
  have hf_inr : simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ f = discreteDiagram X :=
    (simplicialOvercategoryHomEquiv (discreteDiagram X) Δ[0] (SSet.yonedaEquiv.symm c)).property
  have hf_inl : simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫ f =
      SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryProjection (discreteDiagram X) :=
    (simplicialOvercategoryProjection_homEquiv (discreteDiagram X) (SSet.yonedaEquiv.symm c)).symm
  let eJoin : (Δ[1] : SSet.{u}) ⟶ nerve (Join (Discrete PUnit.{u + 1}) (Discrete A)) :=
    (stdSimplex.isoNerve 1).hom ≫ nerveMap
      { obj := fun t ↦ if t.down.val = 0 then .left ⟨PUnit.unit⟩ else .right ⟨a⟩
        map := fun {i j} hij ↦
          match i, j, (leOfHom hij : i ≤ j) with
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => ULift.up (𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}))
          | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => PUnit.unit
          | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, h =>
            have h' : (1 : ℕ) ≤ 0 := h; absurd h' (by omega)
          | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => ULift.up (𝟙 (⟨a⟩ : Discrete A))
          | ⟨⟨_ + 2, hi⟩⟩, _, _ => absurd hi (by omega)
          | _, ⟨⟨_ + 2, hj⟩⟩, _ => absurd hj (by omega)
        map_id := fun i ↦ by
          match i with
          | ⟨⟨0, _⟩⟩ => rfl
          | ⟨⟨1, _⟩⟩ => rfl
          | ⟨⟨_ + 2, hi⟩⟩ => exact absurd hi (by omega)
        map_comp := fun {i j l} f₁ f₂ ↦ by
          match i, j, l, f₁, f₂ with
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _ => rfl
          | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
          | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
          | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _ => rfl
          | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
            have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
          | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₁, _ =>
            have hle := leOfHom f₁; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
          | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _, f₂ =>
            have hle := leOfHom f₂; change (1 : ℕ) ≤ 0 at hle; exact absurd hle (by omega)
          | ⟨⟨_ + 2, hi⟩⟩, _, _, _, _ => exact absurd hi (by omega)
          | _, ⟨⟨_ + 2, hj⟩⟩, _, _, _ => exact absurd hj (by omega)
          | _, _, ⟨⟨_ + 2, hl⟩⟩, _, _ => exact absurd hl (by omega) }
  let edge : (Δ[1] : SSet.{u}) ⟶ nerve P :=
    eJoin ≫ (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).hom ≫
      simplicialJoinBifunctor.map (stdZeroIsoPUnit.inv ×ₘ 𝟙 (nerve (Discrete A))) ≫ f
  let E := edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hle : E.obj 0 ≤ E.obj 1 := leOfHom (E.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have hE0 : E.obj 0 =
      ((simplicialOvercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) c).obj 0 := by
    have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
      (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    simp only [CategoryTheory.types_comp_apply] at hnat
    have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [harg] at hnat
    have he0 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) (Discrete A))).app (op ⦋0⦌)
          (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) := nerve_zero_ext rfl
    have h1 : nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) (Discrete A)) ≫
        (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).hom ≫
        simplicialJoinBifunctor.map (stdZeroIsoPUnit.inv ×ₘ 𝟙 (nerve (Discrete A))) ≫ f =
        stdZeroIsoPUnit.inv ≫ SSet.yonedaEquiv.symm c ≫
          simplicialOvercategoryProjection (discreteDiagram X) := by
      rw [← Category.assoc, ← nerveJoinIso_inl', Category.assoc (simplicialJoinInl _ _),
        Iso.inv_hom_id, Category.comp_id, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, hf_inl]
    have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (stdZeroIsoPUnit.inv ≫ SSet.yonedaEquiv.symm c ≫
          simplicialOvercategoryProjection (discreteDiagram X)).app (op ⦋0⦌)
          (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) := by
      dsimp only [edge]
      rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, he0]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
    rw [hpt] at hnat
    have hinv0 : stdZeroIsoPUnit.inv.app (op ⦋0⦌)
        (nervePt (P := Discrete PUnit.{u + 1}) ⟨PUnit.unit⟩) =
        stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    have hc0 : (SSet.yonedaEquiv.symm c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = c := by
      have hid : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌) =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
      rw [hid]
      exact Equiv.apply_symm_apply SSet.yonedaEquiv c
    rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, hinv0,
      NatTrans.comp_app, CategoryTheory.types_comp_apply, hc0] at hnat
    exact hnat.symm
  have hE1 : E.obj 1 = (X a).obj 0 := by
    have hnat := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
      (ConcreteCategory.congr_hom (edge.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    simp only [CategoryTheory.types_comp_apply] at hnat
    have harg : Δ[1].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.ext; intro t; fin_cases t; rfl
    rw [harg] at hnat
    have he1 : eJoin.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) (Discrete A))).app (op ⦋0⦌)
          (nervePt (P := Discrete A) ⟨a⟩) := nerve_zero_ext rfl
    have h1 : nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) (Discrete A)) ≫
        (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).hom ≫
        simplicialJoinBifunctor.map (stdZeroIsoPUnit.inv ×ₘ 𝟙 (nerve (Discrete A))) ≫ f =
        discreteDiagram X := by
      rw [← Category.assoc, ← nerveJoinIso_inr', Category.assoc (simplicialJoinInr _ _),
        Iso.inv_hom_id, Category.comp_id, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, hf_inr]
    have hpt : edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (discreteDiagram X).app (op ⦋0⦌) ((Functor.const _).obj ⟨a⟩) := by
      dsimp only [edge]
      rw [NatTrans.comp_app, CategoryTheory.types_comp_apply, he1]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _
    rw [hpt, discreteDiagram_app_zero] at hnat
    exact hnat.symm
  rwa [hE0, hE1] at hle

/-- If `y : P` is the greatest lower bound of `X : A → (nerve P) _⦋0⦌`, then `y` is the cone
object of a product of `X` in `nerve P`. -/
private theorem exists_isProduct_nerve_of_isGLB {A P : Type u} [Preorder P]
    (X : A → (nerve P) _⦋0⦌) (y : P)
    (hy : ∀ a : A, y ≤ (X a).obj 0)
    (hGLB : ∀ z : P, (∀ a : A, z ≤ (X a).obj 0) → z ≤ y) :
    ∃ d, IsProduct X d ∧
      ((simplicialOvercategoryProjection (discreteDiagram X)).app (op ⦋0⦌) d).obj 0 = y := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ nerve P :=
    simplicialJoinBifunctor.map (stdZeroIsoPUnit.hom ×ₘ 𝟙 (nerve (Discrete A))) ≫
      (nerveJoinIso (Discrete PUnit.{u + 1}) (Discrete A)).inv ≫
      nerveMap
        { obj := fun t ↦ match t with
            | .left _ => y
            | .right ⟨a⟩ => (X a).obj 0
          map := fun {x₁ x₂} h ↦
            match x₁, x₂, h with
            | .left _, .left _, _ => homOfLE le_rfl
            | .left _, .right ⟨a⟩, _ => homOfLE (hy a)
            | .right _, .left _, h => (h : PEmpty).elim
            | .right ⟨a⟩, .right ⟨b⟩, h => by
              obtain rfl : a = b := Discrete.eq_of_hom h.down
              exact homOfLE le_rfl }
  have hf_inr : simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ f = discreteDiagram X := by
    dsimp only [f]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
    apply nerve_preorder_hom_ext
    intro x
    have hx : x = (Functor.const _).obj (x.obj 0) := nerve_zero_ext rfl
    conv_rhs => rw [hx]
    rw [discreteDiagram_app_zero]
    rfl
  have hf_pt : (SSet.yonedaEquiv (simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫ f)).obj 0 = y := by
    dsimp only [f]
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    rfl
  have hlim : IsInfinityLimit (simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ f)
      (SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv _ Δ[0]).symm ⟨f, rfl⟩)) := by
    apply isInfinityLimit_discrete_of_isGLB
    intro z hz
    rw [hf_pt]
    refine hGLB z fun a ↦ ?_
    have hza := hz a
    rw [hf_inr] at hza
    dsimp only [nervePt] at hza
    rwa [discreteDiagram_app_zero] at hza
  let d : (simplicialOvercategory (discreteDiagram X)) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv (discreteDiagram X) Δ[0]).symm ⟨f, hf_inr⟩)
  have hd_eq : SSet.yonedaEquiv.symm d =
      (simplicialOvercategoryHomEquiv (discreteDiagram X) Δ[0]).symm ⟨f, hf_inr⟩ :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hd_lim : IsProduct X d := by
    rw [IsProduct]
    have hcast : ∀ {q₁ q₂ : nerve (Discrete A) ⟶ nerve P} (hq : q₁ = q₂)
        (h₁ : simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ f = q₁)
        (h₂ : simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫ f = q₂),
        IsInfinityLimit q₁ (SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv q₁ Δ[0]).symm ⟨f, h₁⟩)) →
        IsInfinityLimit q₂ (SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv q₂ Δ[0]).symm ⟨f, h₂⟩)) := by
      intro q₁ q₂ hq _ _ h; subst hq; exact h
    exact hcast hf_inr rfl hf_inr hlim
  refine ⟨d, hd_lim, ?_⟩
  have h1 := simplicialOvercategoryProjection_homEquiv (discreteDiagram X) (SSet.yonedaEquiv.symm d)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hd_eq, Equiv.apply_symm_apply] at h2
  rw [h2, hf_pt]

/-! ### Example 4: Dual product decomposition of limits (positive, negative, and empty controls) -/

/-- **Positive dual product decomposition witness.** In `N(Fin 2)`, let `p₀, p₁ : Δ⁰ ⟶ N(Fin 2)`
pick `1` and `0`. Each has a limit (`1` and `0`), and their product `{1, 0}` in `N(Fin 2)` has
cone object `0` (and NOT `1`), so `exists_isInfinityLimit_sigma_with_vertex_iff` deduces that
`p₀ ∐ p₁` has a limit with cone object `0` and has NO limit with cone object `1`. -/
example :
    let K : ULift.{u} (Fin 2) → SSet.{u} := fun _ ↦ (Δ[0] : SSet.{u})
    let p : ∀ α : ULift.{u} (Fin 2), K α ⟶ Two.{u} := fun α ↦
      SSet.yonedaEquiv.symm (nervePt (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩)
    (∃ d, IsInfinityLimit (Sigma.desc p) d ∧
        (simplicialOvercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d =
          nervePt (P := TwoPoset.{u}) ⟨0⟩) ∧
      ¬ (∃ d, IsInfinityLimit (Sigma.desc p) d ∧
        (simplicialOvercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d =
          nervePt (P := TwoPoset.{u}) ⟨1⟩) := by
  intro K p
  have hex : ∀ α : ULift.{u} (Fin 2),
      ∃ c : (simplicialOvercategory (p α)) _⦋0⦌,
        IsInfinityLimit (p α) c ∧
        (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) c =
          nervePt (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩ :=
    fun α ↦ exists_isInfinityLimit_const_point (P := TwoPoset.{u}) ⟨if α.down = 0 then 1 else 0⟩
  choose c hlim hproj using hex
  constructor
  · rw [exists_isInfinityLimit_sigma_with_vertex_iff p c hlim]
    obtain ⟨d, hd, hdy⟩ := exists_isProduct_nerve_of_isGLB (P := TwoPoset.{u})
      (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) ⟨0⟩
      (fun α ↦ by rw [hproj α]; exact show (0 : Fin 2) ≤ _ from Fin.zero_le _)
      (fun z hz ↦ by
        have h1 := hz ⟨1⟩
        rw [hproj ⟨1⟩] at h1
        exact h1)
    exact ⟨d, hd, nerve_zero_ext hdy⟩
  · rw [exists_isInfinityLimit_sigma_with_vertex_iff p c hlim]
    rintro ⟨d, _, hd1⟩
    have hle := le_discreteDiagram_of_cone (P := TwoPoset.{u})
      (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d ⟨1⟩
    rw [hd1, hproj ⟨1⟩] at hle
    exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)

/-- The 3-element inverted-V poset `{(1,0), (0,1), (1,1)}` with no bottom element. -/
abbrev CospanPoset : Type u := ULift.{u} { p : Fin 2 × Fin 2 // p ≠ (0, 0) }

/-- **Negative control for dual product decomposition.** In `N(CospanPoset)`, take
`p₀, p₁ : Δ⁰ ⟶ N(CospanPoset)` picking `(1,0)` and `(0,1)`. Each `p_α` has a limit, yet
`{(1,0), (0,1)}` has NO product (missing bottom `(0,0)`). By `exists_isInfinityLimit_sigma_iff`,
`p₀ ∐ p₁` has NO limit in `N(CospanPoset)`. -/
example :
    let K : ULift.{u} (Fin 2) → SSet.{u} := fun _ ↦ (Δ[0] : SSet.{u})
    let v : ULift.{u} (Fin 2) → CospanPoset.{u} := fun α ↦
      if α.down = 0 then ⟨⟨(1, 0), by decide⟩⟩ else ⟨⟨(0, 1), by decide⟩⟩
    let p : ∀ α : ULift.{u} (Fin 2), K α ⟶ nerve CospanPoset.{u} := fun α ↦
      SSet.yonedaEquiv.symm (nervePt (P := CospanPoset.{u}) (v α))
    (∀ α, ∃ c, IsInfinityLimit (p α) c) ∧
      ¬ (∃ d, IsInfinityLimit (Sigma.desc p) d) := by
  intro K v p
  have hex : ∀ α : ULift.{u} (Fin 2),
      ∃ c : (simplicialOvercategory (p α)) _⦋0⦌,
        IsInfinityLimit (p α) c ∧
        (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) c =
          nervePt (P := CospanPoset.{u}) (v α) :=
    fun α ↦ exists_isInfinityLimit_const_point (P := CospanPoset.{u}) (v α)
  choose c hlim hproj using hex
  refine ⟨fun α ↦ ⟨c α, hlim α⟩, ?_⟩
  rw [exists_isInfinityLimit_sigma_iff p c hlim]
  rintro ⟨d, _⟩
  let y : CospanPoset.{u} :=
    ((simplicialOvercategoryProjection
      (discreteDiagram (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)))).app
        (op ⦋0⦌) d).obj 0
  have h0 : y ≤ v ⟨0⟩ := by
    have h := le_discreteDiagram_of_cone (P := CospanPoset.{u})
      (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d ⟨0⟩
    rwa [hproj ⟨0⟩] at h
  have h1 : y ≤ v ⟨1⟩ := by
    have h := le_discreteDiagram_of_cone (P := CospanPoset.{u})
      (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d ⟨1⟩
    rwa [hproj ⟨1⟩] at h
  have h10 : y.down.1.2 ≤ (0 : Fin 2) := h0.2
  have h01 : y.down.1.1 ≤ (0 : Fin 2) := h1.1
  have hy00 : y.down.1 = (0, 0) := by
    rcases y with ⟨⟨⟨a, b⟩, _⟩⟩
    change b ≤ (0 : Fin 2) at h10
    change a ≤ (0 : Fin 2) at h01
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exact absurd h10 (by decide))
      | (exact absurd h01 (by decide))
  exact y.down.2 hy00

/-- **Empty dual product witness (empty product = terminal object in `N(Fin 2)`).** Exercises
`exists_isInfinityLimit_sigma_with_vertex_iff` on `A = PEmpty`, showing the empty product
in `N(Fin 2)` has cone object `1`. -/
example :
    let K : PEmpty.{u + 1} → SSet.{u} := PEmpty.elim
    let p : ∀ α : PEmpty.{u + 1}, K α ⟶ Two.{u} := fun α ↦ α.elim
    ∃ d, IsInfinityLimit (Sigma.desc p) d ∧
      (simplicialOvercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d =
        nervePt (P := TwoPoset.{u}) ⟨1⟩ := by
  intro K p
  let c : ∀ α : PEmpty.{u + 1}, (simplicialOvercategory (p α)) _⦋0⦌ := fun α ↦ α.elim
  rw [exists_isInfinityLimit_sigma_with_vertex_iff p c (fun α ↦ α.elim)]
  obtain ⟨d, hd, hdy⟩ := exists_isProduct_nerve_of_isGLB (P := TwoPoset.{u})
    (fun α : PEmpty.{u + 1} ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) ⟨1⟩
    (fun α ↦ α.elim)
    (fun ⟨z⟩ _ ↦ show z ≤ (1 : Fin 2) by fin_cases z <;> decide)
  exact ⟨d, hd, nerve_zero_ext hdy⟩

end

end HigherToposTheory.Examples.CoproductColimits
