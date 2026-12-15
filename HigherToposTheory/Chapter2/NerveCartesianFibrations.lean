/-
The private `lastOuterHornFinalEdge_one` restates the private lemma `lastOuterHornFinalEdge_one'`
of LeanFormalizations/Quasicategories/CartesianInverseEdges.lean and follows its proof, at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.NerveLeftFibrations
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Cartesian fibrations of ordinary nerves

HTT Remark 2.4.2.2 (April 9, 2017, printed p. 121,
[PDF p. 139](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=139)) concerns a functor
`F : C ⥤ D` of ordinary categories. Its nerve is an inner fibration, which the Book proves as
`innerFibration_nerveMap`. The remark also says that the nerve is a Cartesian fibration
(Definition 2.4.2.1) exactly when `F` is a Grothendieck fibration.

We use the last outer horn criterion of Remark 2.4.1.4. Let `φ : a ⟶ b` be a morphism of `C`.
A two-dimensional last horn whose final edge is `φ`, lying over a triangle of `D`, consists of
an arrow `φ' : a' ⟶ b` and an arrow `g : F a' ⟶ F a` with `g ≫ F φ = F φ'`. A filler is a
factorization `φ' = χ ≫ φ` with `F χ = g`. The three-dimensional last horns force any two such
factorizations to agree. Horns of dimension at least four always fill, since the nerves are
2-coskeletal (`nerveMap_hasLiftingProperty_horn_of_three_lt`). So the Cartesian edges of the
nerve are exactly the strongly Cartesian morphisms of Mathlib
(`Functor.IsStronglyCartesian`): the factorization is required over every arrow `g` of the base,
not only over identities.

Mathlib's `Functor.IsCartesian` asks for factorizations over identities only, and
`Functor.IsPreFibered` only provides such lifts. A Cartesian fibration of nerves gives strongly
Cartesian lifts of every arrow ending at a given object, which is Mathlib's `Functor.IsFibered`
by `Functor.IsFibered.of_exists_isStronglyCartesian`. The statements are for
`C D : Type u` with `[Category.{v} C] [Category.{v} D]`, the universes of Mathlib's `nerveMap`.

The private simplex helpers follow those of `NerveTriangleLifts`, adapted to last horns.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-! ### Simplices of an ordinary nerve -/

private def point (x : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C :=
  (yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm (ComposableArrows.mk₀ x)

private def edgeEquiv : Arrow C ≃ ((Δ[1] : SSet.{max u v}) ⟶ nerve C) :=
  ComposableArrows.arrowEquiv.symm.trans (yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm

private abbrev edge {x y : C} (f : x ⟶ y) : (Δ[1] : SSet.{max u v}) ⟶ nerve C :=
  edgeEquiv (Arrow.mk f)

private def triangleEquiv : ComposableArrows C 2 ≃ ((Δ[2] : SSet.{max u v}) ⟶ nerve C) :=
  (yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm

private abbrev triangle {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (Δ[2] : SSet.{max u v}) ⟶ nerve C :=
  triangleEquiv (ComposableArrows.mk₂ f g)

private def tetrahedronEquiv : ComposableArrows C 3 ≃ ((Δ[3] : SSet.{max u v}) ⟶ nerve C) :=
  (yonedaEquiv (X := nerve C) (n := ⦋3⦌)).symm

private abbrev tetrahedron {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (Δ[3] : SSet.{max u v}) ⟶ nerve C :=
  tetrahedronEquiv (ComposableArrows.mk₃ f g h)

private theorem point_injective : Function.Injective (point (C := C)) :=
  fun _ _ h => nerveEquiv.symm.injective
    ((yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm.injective h)

private theorem point_surjective (y : (Δ[0] : SSet.{max u v}) ⟶ nerve C) :
    ∃ x : C, point x = y := by
  obtain ⟨x, hx⟩ := (yonedaEquiv (X := nerve C) (n := ⦋0⦌) y).mk₀_surjective
  exact ⟨x, ((yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm.congr_arg hx).symm.trans
    ((yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm_apply_apply y)⟩

private theorem point_map (F : C ⥤ D) (x : C) :
    point x ≫ nerveMap F = point (F.obj x) :=
  (yonedaEquiv_symm_comp (ComposableArrows.mk₀ x) (nerveMap F)).trans
    (congrArg (yonedaEquiv (X := nerve D) (n := ⦋0⦌)).symm (nerveMap_app_mk₀ F x))

private theorem edge_surjective (e : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y : C) (f : x ⟶ y), edge f = e := by
  obtain ⟨⟨x, y, f⟩, hf⟩ := edgeEquiv.surjective e
  exact ⟨x, y, f, hf⟩

private theorem edge_target {x y : C} (f : x ⟶ y) :
    stdSimplex.δ (0 : Fin 2) ≫ edge f = point y :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0)
    (ComposableArrows.mk₁ f) 0).trans
    (congrArg (yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm (ComposableArrows.ext₀ rfl))

private theorem edge_map (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    edge f ≫ nerveMap F = edge (F.map f) :=
  (yonedaEquiv_symm_comp (ComposableArrows.mk₁ f) (nerveMap F)).trans
    (congrArg (yonedaEquiv (X := nerve D) (n := ⦋1⦌)).symm (nerveMap_app_mk₁ F f))

private theorem arrow_eq_of_edge_eq {x y x' y' : C} {f : x ⟶ y} {f' : x' ⟶ y'}
    (h : edge f = edge f') : Arrow.mk f = Arrow.mk f' :=
  edgeEquiv.injective h

private theorem eq_of_edge_eq {x y : C} {f f' : x ⟶ y} (h : edge f = edge f') : f = f' :=
  (Arrow.mk_inj _ _).mp (arrow_eq_of_edge_eq h)

private theorem triangle_face01 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (2 : Fin 3) ≫ triangle f g = edge f :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 2).trans
    (congrArg (yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (nerve.δ₂_mk₂_eq f g))

private theorem triangle_face02 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (1 : Fin 3) ≫ triangle f g = edge (f ≫ g) :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 1).trans
    (congrArg (yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (nerve.δ₁_mk₂_eq f g))

private theorem triangle_face12 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (0 : Fin 3) ≫ triangle f g = edge g :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 0).trans
    (congrArg (yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (nerve.δ₀_mk₂_eq f g))

private theorem triangle_map (F : C ⥤ D) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    triangle f g ≫ nerveMap F = triangle (F.map f) (F.map g) := by
  refine (yonedaEquiv_symm_comp (ComposableArrows.mk₂ f g) (nerveMap F)).trans
    (triangleEquiv.congr_arg ?_)
  change ComposableArrows.mk₂ f g ⋙ F = ComposableArrows.mk₂ (F.map f) (F.map g)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;> simp

private theorem triangle_exists (t : (Δ[2] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y z : C) (f : x ⟶ y) (g : y ⟶ z), triangle f g = t := by
  obtain ⟨x, y, z, f, g, he⟩ := (triangleEquiv.symm t).mk₂_surjective
  exact ⟨x, y, z, f, g, (triangleEquiv.congr_arg he).symm.trans
    (triangleEquiv.apply_symm_apply t)⟩

private theorem tetrahedron_face123 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    stdSimplex.δ (0 : Fin 4) ≫ tetrahedron f g h = triangle g h := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 0).trans (triangleEquiv.congr_arg ?_)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change g = 𝟙 _ ≫ g ≫ 𝟙 _
    simp
  · change h = 𝟙 _ ≫ h ≫ 𝟙 _
    simp

private theorem tetrahedron_face023 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    stdSimplex.δ (1 : Fin 4) ≫ tetrahedron f g h = triangle (f ≫ g) h := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 1).trans (triangleEquiv.congr_arg ?_)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change (f ≫ g) = 𝟙 _ ≫ (f ≫ g) ≫ 𝟙 _
    simp
  · change h = 𝟙 _ ≫ h ≫ 𝟙 _
    simp

private theorem tetrahedron_face013 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    stdSimplex.δ (2 : Fin 4) ≫ tetrahedron f g h = triangle f (g ≫ h) := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 2).trans (triangleEquiv.congr_arg ?_)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change f = 𝟙 _ ≫ f ≫ 𝟙 _
    simp
  · change (g ≫ h) = 𝟙 _ ≫ (g ≫ h) ≫ 𝟙 _
    simp

private theorem tetrahedron_exists (t : (Δ[3] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (w x y z : C) (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z), tetrahedron f g h = t := by
  obtain ⟨w, x, y, z, f, g, h, ht⟩ := (tetrahedronEquiv.symm t).mk₃_surjective
  exact ⟨w, x, y, z, f, g, h, (tetrahedronEquiv.congr_arg ht).symm.trans
    (tetrahedronEquiv.apply_symm_apply t)⟩

/-- A 3-simplex of a nerve is determined by its faces opposite the vertices `0` and `2`,
which together contain the spine. Both faces lie in the last 3-horn. -/
private theorem tetrahedron_ext {s t : (Δ[3] : SSet.{max u v}) ⟶ nerve C}
    (h₀ : stdSimplex.δ (0 : Fin 4) ≫ s = stdSimplex.δ (0 : Fin 4) ≫ t)
    (h₂ : stdSimplex.δ (2 : Fin 4) ≫ s = stdSimplex.δ (2 : Fin 4) ≫ t) : s = t := by
  obtain ⟨w, x, y, z, f, g, h, rfl⟩ := tetrahedron_exists s
  obtain ⟨w', x', y', z', f', g', h', rfl⟩ := tetrahedron_exists t
  rw [tetrahedron_face123, tetrahedron_face123] at h₀
  rw [tetrahedron_face013, tetrahedron_face013] at h₂
  have e₀₁ : Arrow.mk f = Arrow.mk f' := arrow_eq_of_edge_eq (by
    have e := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) h₂
    simpa only [triangle_face01] using e)
  have e₁₂ : Arrow.mk g = Arrow.mk g' := arrow_eq_of_edge_eq (by
    have e := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) h₀
    simpa only [triangle_face01] using e)
  have e₂₃ : Arrow.mk h = Arrow.mk h' := arrow_eq_of_edge_eq (by
    have e := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h₀
    simpa only [triangle_face12] using e)
  obtain rfl : w = w' := congrArg Arrow.left e₀₁
  obtain rfl : x = x' := congrArg Arrow.right e₀₁
  obtain rfl : y = y' := congrArg Arrow.right e₁₂
  obtain rfl : z = z' := congrArg Arrow.right e₂₃
  obtain rfl : f = f' := (Arrow.mk_inj _ _).mp e₀₁
  obtain rfl : g = g' := (Arrow.mk_inj _ _).mp e₁₂
  obtain rfl : h = h' := (Arrow.mk_inj _ _).mp e₂₃
  rfl

/-! ### The last 2-horn -/

open horn₂₂ in
private noncomputable def lastTwoHorn {x y z : C} (f : x ⟶ z) (g : y ⟶ z) :
    (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C :=
  isPushout.desc (edge f) (edge g) ((edge_target f).trans (edge_target g).symm)

open horn₂₂ in
private theorem lastTwoHorn_long {x y z : C} (f : x ⟶ z) (g : y ⟶ z) :
    ι₀₂ ≫ lastTwoHorn f g = edge f :=
  isPushout.inl_desc _ _ _

open horn₂₂ in
private theorem lastTwoHorn_final {x y z : C} (f : x ⟶ z) (g : y ⟶ z) :
    ι₁₂ ≫ lastTwoHorn f g = edge g :=
  isPushout.inr_desc _ _ _

open horn₂₂ in
private theorem ι₀₂_ι : (ι₀₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) ≫ Λ[2, 2].ι =
    stdSimplex.δ (1 : Fin 3) :=
  horn.ι_ι _ _ _

open horn₂₂ in
private theorem ι₁₂_ι : (ι₁₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) ≫ Λ[2, 2].ι =
    stdSimplex.δ (0 : Fin 3) :=
  horn.ι_ι _ _ _

/-- In dimension two, a last horn with final edge `φ` over a triangle of `D` is a lift of an
arrow `φ'` into the target of `φ` together with a prescribed image of the missing edge. The
fillers are the factorizations of `φ'` through `φ` with that image. -/
private theorem hasLift_lastTwoHorn_iff (F : C ⥤ D) {a b : C} (φ : a ⟶ b) :
    (∀ {d : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C} {c : Δ[2] ⟶ nerve D}
        (sq : CommSq d Λ[2, 2].ι (nerveMap F) c), horn₂₂.ι₁₂ ≫ d = edge φ → sq.HasLift) ↔
      ∀ (a' : C) (g : F.obj a' ⟶ F.obj a) (φ' : a' ⟶ b), g ≫ F.map φ = F.map φ' →
        ∃ χ : a' ⟶ a, χ ≫ φ = φ' ∧ F.map χ = g := by
  constructor
  · intro lift a' g φ' hg
    have sq : CommSq (lastTwoHorn φ' φ) Λ[2, 2].ι (nerveMap F) (triangle g (F.map φ)) :=
      ⟨horn₂₂.isPushout.hom_ext
        (by rw [← Category.assoc, lastTwoHorn_long, edge_map, ← Category.assoc, ι₀₂_ι,
          triangle_face02, hg])
        (by rw [← Category.assoc, lastTwoHorn_final, edge_map, ← Category.assoc, ι₁₂_ι,
          triangle_face12])⟩
    have := lift sq (lastTwoHorn_final φ' φ)
    obtain ⟨x, y, z, p, q, hl⟩ := triangle_exists sq.lift
    have e₁₂ : Arrow.mk φ = Arrow.mk q := arrow_eq_of_edge_eq (by
      rw [← triangle_face12 p q, hl, ← ι₁₂_ι, Category.assoc, sq.fac_left, lastTwoHorn_final])
    obtain rfl : a = y := congrArg Arrow.left e₁₂
    obtain rfl : b = z := congrArg Arrow.right e₁₂
    obtain rfl : φ = q := (Arrow.mk_inj _ _).mp e₁₂
    have e₀₂ : Arrow.mk φ' = Arrow.mk (p ≫ φ) := arrow_eq_of_edge_eq (by
      rw [← triangle_face02 p φ, hl, ← ι₀₂_ι, Category.assoc, sq.fac_left, lastTwoHorn_long])
    obtain rfl : a' = x := congrArg Arrow.left e₀₂
    refine ⟨p, ((Arrow.mk_inj _ _).mp e₀₂).symm, eq_of_edge_eq ?_⟩
    rw [← triangle_face01 (F.map p) (F.map φ), ← triangle_map, hl, sq.fac_right,
      triangle_face01]
  · intro factor d c sq hd
    obtain ⟨a', b', φ', hφ'⟩ := edge_surjective (horn₂₂.ι₀₂ ≫ d)
    have hb : b = b' := point_injective (by
      rw [← edge_target φ', hφ', ← edge_target φ, ← hd, ← Category.assoc, ← Category.assoc,
        horn₂₂.isPushout.w])
    subst hb
    have hd' : d = lastTwoHorn φ' φ := horn₂₂.isPushout.hom_ext
      (by rw [lastTwoHorn_long, hφ']) (by rw [lastTwoHorn_final, hd])
    subst hd'
    obtain ⟨x, y, z, g, h, rfl⟩ := triangle_exists c
    have e₁₂ : Arrow.mk h = Arrow.mk (F.map φ) := arrow_eq_of_edge_eq (by
      rw [← triangle_face12 g h, ← ι₁₂_ι, Category.assoc, ← sq.w, ← Category.assoc,
        lastTwoHorn_final, edge_map])
    obtain rfl : y = F.obj a := congrArg Arrow.left e₁₂
    obtain rfl : z = F.obj b := congrArg Arrow.right e₁₂
    obtain rfl : h = F.map φ := (Arrow.mk_inj _ _).mp e₁₂
    have e₀₂ : Arrow.mk (g ≫ F.map φ) = Arrow.mk (F.map φ') := arrow_eq_of_edge_eq (by
      rw [← triangle_face02 g (F.map φ), ← ι₀₂_ι, Category.assoc, ← sq.w, ← Category.assoc,
        lastTwoHorn_long, edge_map])
    obtain rfl : x = F.obj a' := congrArg Arrow.left e₀₂
    obtain ⟨χ, hχ, hFχ⟩ := factor _ g φ' ((Arrow.mk_inj _ _).mp e₀₂)
    refine CommSq.HasLift.mk' ⟨triangle χ φ, ?_, by rw [triangle_map, hFχ]⟩
    exact horn₂₂.isPushout.hom_ext
      (by rw [← Category.assoc, ι₀₂_ι, triangle_face02, hχ, lastTwoHorn_long])
      (by rw [← Category.assoc, ι₁₂_ι, triangle_face12, lastTwoHorn_final])

/-! ### The last 3-horn -/

private theorem lastOuterHornFinalEdge_one :
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 1 =
      stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
  apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
  refine (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
  rw [Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
  rw [← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private abbrev lastThreeFace (j : Fin 4) (hj : j ≠ 3 := by decide) :
    (Δ[2] : SSet.{u}) ⟶ Λ[3, 3] :=
  horn.ι 3 j hj

private theorem lastThreeFace_ι (j : Fin 4) (hj : j ≠ 3) :
    lastThreeFace.{u} j hj ≫ Λ[3, 3].ι = stdSimplex.δ j :=
  horn.ι_ι _ _ _

/-- The faces of the last 3-horn with vertices `w, x, y, z`, spine `p, q, r` and long edge
`s : w ⟶ y`, opposite the vertices `0`, `1` and `2`. -/
private def lastThreeFaces {w x y z : C} (p : w ⟶ x) (q : x ⟶ y) (s : w ⟶ y) (r : y ⟶ z)
    (j : Fin 4) (_ : j ≠ 3) : (Δ[2] : SSet.{max u v}) ⟶ nerve C :=
  if j = 0 then triangle q r else if j = 1 then triangle s r else triangle p (q ≫ r)

private theorem lastThreeFaces_compatible {w x y z : C} (p : w ⟶ x) (q : x ⟶ y) (s : w ⟶ y)
    (r : y ⟶ z) (hs : p ≫ q ≫ r = s ≫ r) :
    horn.IsCompatible (lastThreeFaces p q s r) := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;>
    try (exfalso; first | exact hi rfl | exact hj rfl | exact (show ¬ _ by decide) hij)
  · change stdSimplex.δ (0 : Fin 3) ≫ triangle q r = stdSimplex.δ (0 : Fin 3) ≫ triangle s r
    rw [triangle_face12, triangle_face12]
  · change stdSimplex.δ (1 : Fin 3) ≫ triangle q r =
      stdSimplex.δ (0 : Fin 3) ≫ triangle p (q ≫ r)
    rw [triangle_face02, triangle_face12]
  · change stdSimplex.δ (1 : Fin 3) ≫ triangle s r =
      stdSimplex.δ (1 : Fin 3) ≫ triangle p (q ≫ r)
    rw [triangle_face02, triangle_face02, hs]

private noncomputable def lastThreeHorn {w x y z : C} (p : w ⟶ x) (q : x ⟶ y) (s : w ⟶ y)
    (r : y ⟶ z) (hs : p ≫ q ≫ r = s ≫ r) : (Λ[3, 3] : SSet.{max u v}) ⟶ nerve C :=
  (lastThreeFaces_compatible p q s r hs).desc

private theorem lastThreeHorn_face {w x y z : C} (p : w ⟶ x) (q : x ⟶ y) (s : w ⟶ y)
    (r : y ⟶ z) (hs : p ≫ q ≫ r = s ≫ r) (j : Fin 4) (hj : j ≠ 3) :
    lastThreeFace j hj ≫ lastThreeHorn p q s r hs = lastThreeFaces p q s r j hj :=
  (lastThreeFaces_compatible p q s r hs).ι_desc _ _

private theorem lastThreeHorn_finalEdge {w x y z : C} (p : w ⟶ x) (q : x ⟶ y) (s : w ⟶ y)
    (r : y ⟶ z) (hs : p ≫ q ≫ r = s ≫ r) :
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 1 ≫ lastThreeHorn p q s r hs =
      edge r := by
  rw [lastOuterHornFinalEdge_one, Category.assoc]
  change stdSimplex.δ (0 : Fin 3) ≫ (lastThreeFace 0 ≫ lastThreeHorn p q s r hs) = edge r
  rw [lastThreeHorn_face]
  exact triangle_face12 q r

/-- Every last 3-horn of a nerve is one of the horns `lastThreeHorn`. -/
private theorem lastThreeHorn_faces (top : (Λ[3, 3] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (w x y z : C) (p : w ⟶ x) (q : x ⟶ y) (s : w ⟶ y) (r : y ⟶ z),
      p ≫ q ≫ r = s ≫ r ∧
      lastThreeFace 0 ≫ top = triangle q r ∧
      lastThreeFace 1 ≫ top = triangle s r ∧
      lastThreeFace 2 ≫ top = triangle p (q ≫ r) := by
  obtain ⟨x, y, z, q, r, h₁₂₃⟩ := triangle_exists (lastThreeFace 0 ≫ top)
  obtain ⟨w, y', z', s, r', h₀₂₃⟩ := triangle_exists (lastThreeFace 1 ≫ top)
  obtain ⟨w', x', z'', p, t, h₀₁₃⟩ := triangle_exists (lastThreeFace 2 ≫ top)
  have compatible := horn.IsCompatible.of_hom (i := (3 : Fin 4)) top
  have e₂₃ : Arrow.mk r = Arrow.mk r' := arrow_eq_of_edge_eq (by
    have e := compatible.δ_pred_comp 0 1 (by decide) (by decide) (by decide)
    change stdSimplex.δ (0 : Fin 3) ≫ (lastThreeFace 0 ≫ top) =
      stdSimplex.δ (0 : Fin 3) ≫ (lastThreeFace 1 ≫ top) at e
    simpa only [← h₁₂₃, ← h₀₂₃, triangle_face12] using e)
  have e₁₃ : Arrow.mk (q ≫ r) = Arrow.mk t := arrow_eq_of_edge_eq (by
    have e := compatible.δ_pred_comp 0 2 (by decide) (by decide) (by decide)
    change stdSimplex.δ (1 : Fin 3) ≫ (lastThreeFace 0 ≫ top) =
      stdSimplex.δ (0 : Fin 3) ≫ (lastThreeFace 2 ≫ top) at e
    simpa only [← h₁₂₃, ← h₀₁₃, triangle_face02, triangle_face12] using e)
  obtain rfl : y = y' := congrArg Arrow.left e₂₃
  obtain rfl : z = z' := congrArg Arrow.right e₂₃
  obtain rfl : r = r' := (Arrow.mk_inj _ _).mp e₂₃
  obtain rfl : x = x' := congrArg Arrow.left e₁₃
  obtain rfl : z = z'' := congrArg Arrow.right e₁₃
  obtain rfl : q ≫ r = t := (Arrow.mk_inj _ _).mp e₁₃
  have e₀₃ : Arrow.mk (s ≫ r) = Arrow.mk (p ≫ q ≫ r) := arrow_eq_of_edge_eq (by
    have e := compatible.δ_pred_comp 1 2 (by decide) (by decide) (by decide)
    change stdSimplex.δ (1 : Fin 3) ≫ (lastThreeFace 1 ≫ top) =
      stdSimplex.δ (1 : Fin 3) ≫ (lastThreeFace 2 ≫ top) at e
    simpa only [← h₀₂₃, ← h₀₁₃, triangle_face02] using e)
  obtain rfl : w = w' := congrArg Arrow.left e₀₃
  exact ⟨w, x, y, z, p, q, s, r, ((Arrow.mk_inj _ _).mp e₀₃).symm, h₁₂₃.symm, h₀₂₃.symm,
    h₀₁₃.symm⟩

/-- In dimension three, last horns with final edge `φ` fill exactly when factorizations
through `φ` are unique once their image is fixed. -/
private theorem hasLift_lastThreeHorn_iff (F : C ⥤ D) {a b : C} (φ : a ⟶ b) :
    (∀ {d : (Λ[3, 3] : SSet.{max u v}) ⟶ nerve C} {c : Δ[3] ⟶ nerve D}
        (sq : CommSq d Λ[3, 3].ι (nerveMap F) c),
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 1 ≫ d = edge φ →
          sq.HasLift) ↔
      ∀ (a' : C) (χ χ' : a' ⟶ a), χ ≫ φ = χ' ≫ φ → F.map χ = F.map χ' → χ = χ' := by
  constructor
  · intro lift a' χ χ' hcomp hmap
    have hs : χ ≫ 𝟙 a ≫ φ = χ' ≫ φ := by rw [Category.id_comp, hcomp]
    have sq : CommSq (lastThreeHorn χ (𝟙 a) χ' φ hs) Λ[3, 3].ι (nerveMap F)
        (tetrahedron χ (𝟙 a) φ ≫ nerveMap F) := ⟨by
      apply horn.hom_ext'
      intro j hj
      change lastThreeFace j hj ≫ (_ ≫ nerveMap F) =
        lastThreeFace j hj ≫ (Λ[3, 3].ι ≫ _)
      simp only [← Category.assoc, lastThreeHorn_face, lastThreeFace_ι]
      fin_cases j
      · change triangle (𝟙 a) φ ≫ nerveMap F =
          (stdSimplex.δ (0 : Fin 4) ≫ tetrahedron χ (𝟙 a) φ) ≫ nerveMap F
        rw [tetrahedron_face123]
      · change triangle χ' φ ≫ nerveMap F =
          (stdSimplex.δ (1 : Fin 4) ≫ tetrahedron χ (𝟙 a) φ) ≫ nerveMap F
        rw [tetrahedron_face023, triangle_map, triangle_map, Category.comp_id, hmap]
      · change triangle χ (𝟙 a ≫ φ) ≫ nerveMap F =
          (stdSimplex.δ (2 : Fin 4) ≫ tetrahedron χ (𝟙 a) φ) ≫ nerveMap F
        rw [tetrahedron_face013]
      · exact (hj rfl).elim⟩
    have := lift sq (lastThreeHorn_finalEdge χ (𝟙 a) χ' φ hs)
    have restrict (j : Fin 4) (hj : j ≠ 3) :
        stdSimplex.δ j ≫ sq.lift = lastThreeFaces χ (𝟙 a) χ' φ j hj := by
      rw [← lastThreeFace_ι j hj, Category.assoc, sq.fac_left, lastThreeHorn_face]
    have filled : sq.lift = tetrahedron χ (𝟙 a) φ := tetrahedron_ext
      ((restrict 0 (by decide)).trans (tetrahedron_face123 χ (𝟙 a) φ).symm)
      ((restrict 2 (by decide)).trans (tetrahedron_face013 χ (𝟙 a) φ).symm)
    have e : triangle (χ ≫ 𝟙 a) φ = triangle χ' φ :=
      (tetrahedron_face023 χ (𝟙 a) φ).symm.trans (by
        rw [← filled]
        exact restrict 1 (by decide))
    have e₀₁ := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) e
    simp only [triangle_face01] at e₀₁
    exact (Category.comp_id χ).symm.trans (eq_of_edge_eq e₀₁)
  · intro unique d c sq hd
    obtain ⟨w, x, y, z, p, q, s, r, hs, h₀, h₁, h₂⟩ := lastThreeHorn_faces d
    have hr : Arrow.mk φ = Arrow.mk r := arrow_eq_of_edge_eq (by
      rw [← hd, lastOuterHornFinalEdge_one, Category.assoc, h₀, triangle_face12])
    obtain rfl : a = y := congrArg Arrow.left hr
    obtain rfl : b = z := congrArg Arrow.right hr
    obtain rfl : φ = r := (Arrow.mk_inj _ _).mp hr
    have face (j : Fin 4) (hj : j ≠ 3) :
        stdSimplex.δ j ≫ c = (lastThreeFace j hj ≫ d) ≫ nerveMap F := by
      rw [← lastThreeFace_ι j hj, Category.assoc, ← sq.w, Category.assoc]
    have hc : c = tetrahedron p q φ ≫ nerveMap F := tetrahedron_ext
      (by rw [face 0 (by decide), h₀, ← Category.assoc, tetrahedron_face123])
      (by rw [face 2 (by decide), h₂, ← Category.assoc, tetrahedron_face013])
    have e : triangle (F.map s) (F.map φ) = triangle (F.map (p ≫ q)) (F.map φ) := by
      rw [← triangle_map, ← triangle_map, ← h₁, ← face 1 (by decide), hc, ← Category.assoc,
        tetrahedron_face023]
    have e₀₂ := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) e
    simp only [triangle_face01] at e₀₂
    have hpq : p ≫ q = s :=
      unique _ (p ≫ q) s (by rw [Category.assoc, hs]) (eq_of_edge_eq e₀₂).symm
    refine CommSq.HasLift.mk' ⟨tetrahedron p q φ, ?_, hc.symm⟩
    apply horn.hom_ext'
    intro j hj
    change lastThreeFace j hj ≫ (Λ[3, 3].ι ≫ _) = lastThreeFace j hj ≫ d
    rw [← Category.assoc, lastThreeFace_ι]
    fin_cases j
    · exact (tetrahedron_face123 p q φ).trans h₀.symm
    · exact (tetrahedron_face023 p q φ).trans (by rw [hpq]; exact h₁.symm)
    · exact (tetrahedron_face013 p q φ).trans h₂.symm
    · exact (hj rfl).elim

/-! ### Cartesian edges and Cartesian fibrations -/

/-- HTT Definition 2.4.1.1 for the nerve of a functor `F : C ⥤ D`. The edge of `N(C)` given
by `φ : a ⟶ b` is Cartesian for `N(F)` exactly when `φ` is a strongly Cartesian morphism over
`F φ` in Mathlib's sense. The last horns of dimension two give the factorizations through `φ`
over every arrow of `D`, those of dimension three their uniqueness, and the others fill
automatically because nerves are 2-coskeletal. -/
theorem isCartesianEdge_nerveMap_iff_isStronglyCartesian (F : C ⥤ D) {a b : C} (φ : a ⟶ b) :
    IsCartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ)) ↔
      F.IsStronglyCartesian (F.map φ) φ := by
  change IsCartesianEdge (nerveMap F) (edge φ) ↔ _
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  constructor
  · intro lift
    have factor := (hasLift_lastTwoHorn_iff F φ).1 (fun sq hd => lift 0 sq (by
      rwa [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq]))
    have unique := (hasLift_lastThreeHorn_iff F φ).1 (fun sq hd => lift 1 sq hd)
    refine ⟨fun {a'} g φ' _ => ?_⟩
    have hg : g ≫ F.map φ = F.map φ' := IsHomLift.eq_of_isHomLift F _ φ'
    obtain ⟨χ, hχ, hFχ⟩ := factor _ g φ' hg
    refine ⟨χ, ⟨hFχ ▸ IsHomLift.map F χ, hχ⟩, fun χ' ⟨_, hχ'⟩ => ?_⟩
    exact unique _ χ' χ (hχ'.trans hχ.symm)
      ((IsHomLift.eq_of_isHomLift F g χ').symm.trans hFχ.symm)
  · intro hφ n
    match n with
    | 0 =>
      intro d c sq hd
      refine (hasLift_lastTwoHorn_iff F φ).2 (fun a' g φ' hg => ?_) sq (by
        rwa [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq] at hd)
      have : F.IsHomLift (g ≫ F.map φ) φ' := hg ▸ IsHomLift.map F φ'
      obtain ⟨χ, ⟨_, hχ⟩, _⟩ := Functor.IsStronglyCartesian.universal_property'
        (p := F) (f := F.map φ) (φ := φ) g φ'
      exact ⟨χ, hχ, (IsHomLift.eq_of_isHomLift F g χ).symm⟩
    | 1 =>
      intro d c sq hd
      refine (hasLift_lastThreeHorn_iff F φ).2 (fun a' χ χ' hcomp hmap => ?_) sq hd
      have : F.IsHomLift (F.map χ) χ := IsHomLift.map F χ
      have : F.IsHomLift (F.map χ) χ' := hmap ▸ IsHomLift.map F χ'
      exact Functor.IsStronglyCartesian.ext F (F.map φ) φ (F.map χ) hcomp
    | n + 2 =>
      intro d c sq _
      have := nerveMap_hasLiftingProperty_horn_of_three_lt F
        (show 3 < 0 + (n + 2) + 2 by omega) (Fin.last _)
      exact HasLiftingProperty.sq_hasLift sq

/-- The same characterization for an arbitrary edge `e` of `N(C)`, written through the
morphism of `C` that it classifies. -/
theorem isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom (F : C ⥤ D)
    (e : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    IsCartesianEdge (nerveMap F) e ↔
      F.IsStronglyCartesian (F.map (yonedaEquiv e).hom) (yonedaEquiv e).hom := by
  have he : yonedaEquiv.symm (ComposableArrows.mk₁ (yonedaEquiv e).hom) = e :=
    (congrArg yonedaEquiv.symm
      (ComposableArrows.arrowEquiv.symm_apply_apply (yonedaEquiv e))).trans
      (yonedaEquiv.symm_apply_apply e)
  rw [← isCartesianEdge_nerveMap_iff_isStronglyCartesian, he]

/-- HTT Remark 2.4.2.2. For a functor `F : C ⥤ D` of ordinary categories, the nerve
`N(F)` is a Cartesian fibration (Definition 2.4.2.1) if and only if `F` is a Grothendieck
fibration, Mathlib's `Functor.IsFibered`. A Cartesian lift of an edge ending at an object is a
strongly Cartesian lift of the corresponding arrow, and such lifts are exactly what
`Functor.IsFibered.of_exists_isStronglyCartesian` asks for. That `N(F)` is an inner fibration
is `innerFibration_nerveMap`. -/
theorem isCartesianFibration_nerveMap_iff_isFibered (F : C ⥤ D) :
    IsCartesianFibration (nerveMap F) ↔ F.IsFibered := by
  constructor
  · intro hF
    refine Functor.IsFibered.of_exists_isStronglyCartesian (fun a R f => ?_)
    obtain ⟨f', hf'a, hf'F, hf'⟩ := hF.2 (edge f) (point a) (by
      rw [point_map, edge_target])
    obtain ⟨b, a', ψ, rfl⟩ := edge_surjective f'
    obtain rfl : a = a' := point_injective ((edge_target ψ).symm.trans hf'a).symm
    have harrow : Arrow.mk (F.map ψ) = Arrow.mk f := arrow_eq_of_edge_eq
      ((edge_map F ψ).symm.trans hf'F)
    obtain rfl : F.obj b = R := congrArg Arrow.left harrow
    obtain rfl : F.map ψ = f := (Arrow.mk_inj _ _).mp harrow
    exact ⟨b, ψ, (isCartesianEdge_nerveMap_iff_isStronglyCartesian F ψ).1 hf'⟩
  · intro _
    refine ⟨innerFibration_nerveMap F, fun f y hy => ?_⟩
    obtain ⟨R, S, k, rfl⟩ := edge_surjective f
    obtain ⟨a, rfl⟩ := point_surjective y
    have ha : F.obj a = S := point_injective (by rw [← point_map, hy, edge_target])
    obtain ⟨b, φ, _⟩ := IsPreFibered.exists_isCartesian F ha k
    subst ha
    obtain rfl : F.obj b = R := IsHomLift.domain_eq F k φ
    obtain rfl : k = F.map φ := IsHomLift.eq_of_isHomLift F k φ
    exact ⟨edge φ, edge_target φ, edge_map F φ,
      (isCartesianEdge_nerveMap_iff_isStronglyCartesian F φ).2 inferInstance⟩

/-- The nerve of a Grothendieck fibration is a Cartesian fibration (HTT Remark 2.4.2.2). -/
theorem isCartesianFibration_nerveMap (F : C ⥤ D) [F.IsFibered] :
    IsCartesianFibration (nerveMap F) :=
  (isCartesianFibration_nerveMap_iff_isFibered F).2 inferInstance

end Nerve

end HigherToposTheory
