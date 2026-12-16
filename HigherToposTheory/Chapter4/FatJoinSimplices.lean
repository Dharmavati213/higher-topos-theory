/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The following pieces follow Keima Akasaka's files in lean-formalizations at revision
261fbe0d5ea05b761b6a225f94ef5c19ac00d99f.
* `fatJoinStdCylinderOrdinal`, `sectionOrdinal`, `lowerMap` and `upperMap` build simplicial maps
  from ordinal maps vertex by vertex, as `cylinderToOrdinalBlocks` and `prefixCylinderDeformation`
  do in `LeanFormalizations/Quasicategories/StandardCylinderPointJoin.lean`.
* `fatJoinDeformation` descends a cylinder homotopy through the pushouts tensored with `Δ¹`, as
  `pointFatJoinStdDeformation` does in
  `LeanFormalizations/Quasicategories/PointFatJoinDeformation.lean`.
* The end of `categoricalEquivalences_fatJoinComparison_stdSimplex` is the bijectivity argument
  of `categoricalEquivalences_of_vertex_constant_deformation` in
  `LeanFormalizations/Quasicategories/StandardFatPointJoinEquivalence.lean`.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import HigherToposTheory.Chapter4.FatJoin
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# The fat join of two standard simplices

[HTT Proposition 4.2.1.2, printed p. 240](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=258)
says that the comparison `φ : X ⋄ Y ⟶ X ⋆ Y` is a categorical equivalence. The printed proof
reduces to `X = Δ⁰, Δ¹` and `Y = Δ⁰, Δ¹` and leaves an explicit calculation. Here we prove the
case of two standard simplices directly.

`fatJoinCylinderComparison_stdSimplex` computes the comparison on the cylinder
`Δᵐ × Δⁿ × Δ¹`: under `Δᵐ ⋆ Δⁿ ≅ Δᵐ⁺ⁿ⁺¹` it is the ordinal map `fatJoinStdCylinderOrdinal`,
which sends `(i, j, 0)` to `i` and `(i, j, 1)` to `m + 1 + j`. The map `fatJoinStdSection`
sends `i ≤ m` to `(i, 0, 0)` and `m + 1 + j` to `(m, j, 1)`; it is a section of `φ`.

Write `c = φ ≫ s` and let `r` be the identity on `t = 1` and `c` on `t = 0`. On vertices of the
cylinder `r ≤ 1` and `r ≤ c`, so there are ordinal homotopies from `r` to `1` and from `r` to
`c`. The maps `c` and `1` themselves are not comparable: `c ≤ 1` at `t = 0` but `1 ≤ c` at
`t = 1`. Both homotopies are stationary on `Δᵐ` and `Δⁿ`, so they descend to `Δᵐ ⋄ Δⁿ`
(`fatJoinDeformation`), and their edge at each vertex is degenerate.
`isomorphismClasses_pre_eq_of_cylinder` turns each of them into an equality on isomorphism
classes of function ∞-categories, by `functionSpaceIsoClass_eq_of_cylinder`. Hence restriction
along `φ` is a bijection on these classes, which is the shared test
`SSet.categoricalEquivalences` (`categoricalEquivalences_fatJoinComparison_stdSimplex`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Restriction to function ∞-categories along the two ends of a cylinder `H : A × Δ¹ ⟶ B` is
the same on isomorphism classes, when the edge of `H` at every vertex of `A` is degenerate. -/
theorem isomorphismClasses_pre_eq_of_cylinder {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B)
    (hH : ∀ a : A _⦋0⦌, ∃ b : B _⦋0⦌, cylinderEdge H a = B.σ 0 b)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor ⋙ isomorphismClasses).map ((pre (SSet.ι₀ ≫ H)).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre (SSet.ι₁ ≫ H)).app Q) := by
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective B Q z
  rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, Category.assoc, Category.assoc]
  refine functionSpaceIsoClass_eq_of_cylinder (H ≫ k) fun a ↦ ?_
  obtain ⟨b, hb⟩ := hH a
  exact ⟨((Edge.InvStruct.invStructId b).map k).ofEq (by
    rw [Edge.map_edge, Edge.id_edge, Edge.mk'_edge, cylinderEdge_comp, hb])⟩

section Cylinder

variable {X Y : SSet.{u}}

/-- When `X` and `Y` have vertices, a map out of `X ⋄ Y` is determined by its restriction to the
cylinder: `X` and `Y` are its two ends. -/
theorem fatJoin.hom_ext_of_cylinder (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) {Z : SSet.{u}}
    {φ ψ : fatJoin X Y ⟶ Z} (h : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ) :
    φ = ψ := by
  have hl : fatJoinInl X Y = lift (𝟙 X) (SSet.const y₀) ≫ SSet.ι₀ ≫ fatJoinCylinder X Y := by
    rw [ι₀_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.id_comp]
  have hr : fatJoinInr X Y = lift (SSet.const x₀) (𝟙 Y) ≫ SSet.ι₁ ≫ fatJoinCylinder X Y := by
    rw [ι₁_fatJoinCylinder, ← Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp]
  refine fatJoin.hom_ext ?_ h ?_ <;> [rw [hl]; rw [hr]] <;> simp only [Category.assoc, h]

/-- Every vertex of `X ⋄ Y` comes from `X` or from `Y`, when both have vertices. -/
theorem fatJoin.vertex_cases (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) (a : (fatJoin X Y) _⦋0⦌) :
    (∃ x, (fatJoinInl X Y).app _ x = a) ∨ ∃ y, (fatJoinInr X Y).app _ y = a := by
  have : Epi (fatJoinCylinder X Y) := ⟨fun _ _ h ↦ fatJoin.hom_ext_of_cylinder x₀ y₀ h⟩
  obtain ⟨⟨⟨x, y⟩, t⟩, rfl⟩ :=
    CategoryTheory.surjective_of_epi ((fatJoinCylinder X Y).app (op ⦋0⦌)) a
  have hv (i : Fin 2) (hi : t 0 = i) : (fatJoinCylinder X Y).app _ ((x, y), t) =
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ fatJoinCylinder X Y).app _
        (show (X ⊗ Y) _⦋0⦌ from (x, y)) :=
    congrArg ((fatJoinCylinder X Y).app _) (Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ by
      fin_cases j
      exact hi))
  obtain h | h : t 0 = 0 ∨ t 0 = 1 := by
    generalize t 0 = k
    fin_cases k <;> simp
  · exact Or.inl ⟨x, ((hv 0 h).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ι₀_fatJoinCylinder X Y) _) _)).symm⟩
  · exact Or.inr ⟨y, ((hv 1 h).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ι₁_fatJoinCylinder X Y) _) _)).symm⟩

/-- A map into the cylinder that stays at time `0` ends in `X`. -/
private theorem comp_fatJoinCylinder_of_zero {W : SSet.{u}} (g : W ⟶ (X ⊗ Y) ⊗ Δ[1])
    (hg : g ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    g ≫ fatJoinCylinder X Y = g ≫ fst _ _ ≫ fst X Y ≫ fatJoinInl X Y := by
  have h : g = (g ≫ fst _ _) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [hg, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
  conv_lhs => rw [h, Category.assoc, ι₀_fatJoinCylinder]
  simp only [Category.assoc]

/-- A map into the cylinder that stays at time `1` ends in `Y`. -/
private theorem comp_fatJoinCylinder_of_one {W : SSet.{u}} (g : W ⟶ (X ⊗ Y) ⊗ Δ[1])
    (hg : g ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    g ≫ fatJoinCylinder X Y = g ≫ fst _ _ ≫ snd X Y ≫ fatJoinInr X Y := by
  have h : g = (g ≫ fst _ _) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [hg, Category.assoc, SSet.ι₁_snd, SSet.comp_const]
  conv_lhs => rw [h, Category.assoc, ι₁_fatJoinCylinder]
  simp only [Category.assoc]

end Cylinder

section Deformation

variable {X Y : SSet.{u}}

private theorem fatJoinLower_whiskerRight_isPushout (X Y : SSet.{u}) :
    IsPushout ((SSet.ι₀ : X ⊗ Y ⟶ _) ▷ Δ[1]) (fst X Y ▷ Δ[1])
      (pushout.inl (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y) ▷ Δ[1])
      (pushout.inr (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y) ▷ Δ[1]) :=
  (tensorRight (Δ[1] : SSet.{u})).map_isPushout (IsPushout.of_hasPushout _ _)

private theorem fatJoin_whiskerRight_isPushout (X Y : SSet.{u}) :
    IsPushout (fatJoinUpperEnd X Y ▷ Δ[1]) (snd X Y ▷ Δ[1])
      (pushout.inl (fatJoinUpperEnd X Y) (snd X Y) ▷ Δ[1])
      (pushout.inr (fatJoinUpperEnd X Y) (snd X Y) ▷ Δ[1]) :=
  (tensorRight (Δ[1] : SSet.{u})).map_isPushout (IsPushout.of_hasPushout _ _)

variable (K : ((X ⊗ Y) ⊗ Δ[1]) ⊗ Δ[1] ⟶ fatJoin X Y)
  (h₀ : (SSet.ι₀ ▷ Δ[1]) ≫ K = fst _ _ ≫ fst X Y ≫ fatJoinInl X Y)
  (h₁ : (SSet.ι₁ ▷ Δ[1]) ≫ K = fst _ _ ≫ snd X Y ≫ fatJoinInr X Y)

/-- A homotopy `(X ⋄ Y) × Δ¹ ⟶ X ⋄ Y` that is stationary on `X` and on `Y`, glued from a
homotopy `K` of the cylinder whose two ends stay over `X` and `Y`. -/
def fatJoinDeformation : fatJoin X Y ⊗ Δ[1] ⟶ fatJoin X Y :=
  (fatJoin_whiskerRight_isPushout X Y).desc
    ((fatJoinLower_whiskerRight_isPushout X Y).desc K (fst _ _ ≫ fatJoinInl X Y)
      (by rw [h₀, CartesianMonoidalCategory.whiskerRight_fst_assoc]))
    (fst _ _ ≫ fatJoinInr X Y)
    (by rw [fatJoinUpperEnd, comp_whiskerRight, Category.assoc, IsPushout.inl_desc, h₁,
      CartesianMonoidalCategory.whiskerRight_fst_assoc])

/-- On the cylinder, the deformation is `K`. -/
@[reassoc]
theorem fatJoinCylinder_whiskerRight_fatJoinDeformation :
    (fatJoinCylinder X Y ▷ Δ[1]) ≫ fatJoinDeformation K h₀ h₁ = K := by
  rw [fatJoinCylinder, comp_whiskerRight, Category.assoc, fatJoinDeformation,
    IsPushout.inl_desc, IsPushout.inl_desc]

/-- On `X`, the deformation is constant in time. -/
theorem fatJoinInl_whiskerRight_fatJoinDeformation :
    (fatJoinInl X Y ▷ Δ[1]) ≫ fatJoinDeformation K h₀ h₁ = fst _ _ ≫ fatJoinInl X Y := by
  rw [fatJoinInl, comp_whiskerRight, Category.assoc, fatJoinDeformation,
    IsPushout.inl_desc, IsPushout.inr_desc]
  rfl

/-- On `Y`, the deformation is constant in time. -/
theorem fatJoinInr_whiskerRight_fatJoinDeformation :
    (fatJoinInr X Y ▷ Δ[1]) ≫ fatJoinDeformation K h₀ h₁ = fst _ _ ≫ fatJoinInr X Y :=
  IsPushout.inr_desc _ _ _ _

/-- The deformation is constant at each vertex, when `X` and `Y` have vertices. -/
theorem cylinderEdge_fatJoinDeformation (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌)
    (a : (fatJoin X Y) _⦋0⦌) :
    ∃ b, cylinderEdge (fatJoinDeformation K h₀ h₁) a = (fatJoin X Y).σ 0 b := by
  rcases fatJoin.vertex_cases x₀ y₀ a with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨_, by rw [← cylinderEdge_whiskerRight, fatJoinInl_whiskerRight_fatJoinDeformation,
      cylinderEdge_fst]⟩
  · exact ⟨_, by rw [← cylinderEdge_whiskerRight, fatJoinInr_whiskerRight_fatJoinDeformation,
      cylinderEdge_fst]⟩

end Deformation

section Simplices

/-- Maps into a standard simplex agree when they agree at every vertex of every simplex. -/
private theorem stdSimplex_hom_ext_of_apply {W : SSet.{u}} {N : ℕ} {f g : W ⟶ Δ[N]}
    (h : ∀ (k : ℕ) (z : W _⦋k⦌) (i : Fin (k + 1)), f.app _ z i = g.app _ z i) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  exact fun z ↦ stdSimplex.ext _ _ (h k z)

variable (m n : ℕ)

/-- `(i, j, 0) ↦ i` and `(i, j, 1) ↦ m + 1 + j`. -/
private def cylinderBlocks : (Fin (m + 1) × Fin (n + 1)) × Fin 2 →o Fin (m + n + 2) where
  toFun p := if p.2 = 0 then ⟨p.1.1, by omega⟩ else ⟨m + 1 + p.1.2, by omega⟩
  monotone' p q h := by
    obtain ⟨⟨ha, hb⟩, ht⟩ := h
    dsimp only
    split_ifs <;> simp only [Fin.mk_le_mk] <;> omega

/-- **The comparison on the cylinder of two standard simplices**, as an ordinal map
`Δᵐ × Δⁿ × Δ¹ ⟶ Δᵐ⁺ⁿ⁺¹`. A simplex `(a, b, t)` goes to the simplex whose vertex `i` is `a i`
when `t i = 0` and `m + 1 + b i` when `t i = 1`. -/
def fatJoinStdCylinderOrdinal : ((Δ[m] ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + n + 1] where
  app d := ↾fun z ↦ stdSimplex.objMk ((cylinderBlocks m n).comp
    (((stdSimplex.asOrderHom z.1.1).prod (stdSimplex.asOrderHom z.1.2)).prod
      (stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

/-- Vertex `i` of the image of a simplex `(a, b, t)` under `fatJoinStdCylinderOrdinal`. -/
theorem fatJoinStdCylinderOrdinal_apply {k : ℕ}
    (z : ((Δ[m] ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (i : Fin (k + 1)) :
    (((fatJoinStdCylinderOrdinal m n).app _ z) i : ℕ) =
      if z.2 i = 0 then (z.1.1 i : ℕ) else m + 1 + z.1.2 i := by
  change ((if z.2 i = 0 then (⟨z.1.1 i, by omega⟩ : Fin (m + n + 2))
    else ⟨m + 1 + z.1.2 i, by omega⟩ : Fin (m + n + 2)) : ℕ) = _
  split_ifs <;> rfl

/-- **The comparison on two standard simplices.** Under `Δᵐ ⋆ Δⁿ ≅ Δᵐ⁺ⁿ⁺¹`, the cylinder
comparison is the ordinal map `fatJoinStdCylinderOrdinal`. This is the analogue of the shared
`cylinderToPrefixJoin_stdSimplex`; it is read off the vertices. -/
theorem fatJoinCylinderComparison_stdSimplex :
    fatJoinCylinderComparison (Δ[m] : SSet.{u}) Δ[n] ≫ (simplicialJoinStdIso m n).hom =
      fatJoinStdCylinderOrdinal m n := by
  refine stdSimplex_hom_ext_of_apply fun k z i ↦ Fin.ext ?_
  rw [fatJoinStdCylinderOrdinal_apply]
  obtain ⟨⟨x, y⟩, t⟩ := z
  let v := (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op
  let e := (simplicialJoinStdIso.{u} m n).hom
  change ((Δ[m + n + 1] : SSet.{u}).map v
    (e.app _ ((fatJoinCylinderComparison _ _).app _ ((x, y), t))) 0 : ℕ) = _
  rw [← NatTrans.naturality_apply]
  by_cases ht : t i = 0
  · rw [fatJoinCylinderComparison_vertex_of_eq_zero x y t i ht, ite_eq_left ht]
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinStdIso_inl.{u} m n) (op ⦋0⦌)) ((Δ[m]).map v x)
    change e.app _ ((simplicialJoinInl _ _).app _ _) = _ at h
    rw [h]
    change ((AugmentedSimplexCategory.inl' ⦋m⦌ ⦋n⦌).toOrderHom (x i) : ℕ) = x i
    simp [AugmentedSimplexCategory.inl'_eval]
  · rw [fatJoinCylinderComparison_vertex_of_eq_one x y t i (Fin.eq_one_of_ne_zero _ ht),
      ite_eq_right ht]
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialJoinStdIso_inr.{u} m n) (op ⦋0⦌)) ((Δ[n]).map v y)
    change e.app _ ((simplicialJoinInr _ _).app _ _) = _ at h
    rw [h]
    change ((AugmentedSimplexCategory.inr' ⦋m⦌ ⦋n⦌).toOrderHom (y i) : ℕ) = m + 1 + y i
    simp [AugmentedSimplexCategory.inr'_eval]

/-- `i ↦ min i m`. -/
private def sectionFirst : Fin (m + n + 2) →o Fin (m + 1) where
  toFun i := ⟨min i m, by omega⟩
  monotone' i j h := by dsimp only; simp only [Fin.mk_le_mk]; omega

/-- `i ↦ i - (m + 1)`, truncated at `0`. -/
private def sectionSecond : Fin (m + n + 2) →o Fin (n + 1) where
  toFun i := ⟨i - (m + 1), by omega⟩
  monotone' i j h := by dsimp only; simp only [Fin.mk_le_mk]; omega

/-- `i ↦ 0` for `i ≤ m` and `i ↦ 1` otherwise. -/
private def sectionTime : Fin (m + n + 2) →o Fin 2 where
  toFun i := if (i : ℕ) ≤ m then 0 else 1
  monotone' i j h := by
    dsimp only
    split_ifs <;> (first | (exact le_rfl) | (exact Fin.zero_le _) | omega)

/-- The ordinal section `Δᵐ⁺ⁿ⁺¹ ⟶ Δᵐ × Δⁿ × Δ¹`: `i ↦ (i, 0, 0)` for `i ≤ m` and
`m + 1 + j ↦ (m, j, 1)`. -/
private def sectionOrdinal : (Δ[m + n + 1] : SSet.{u}) ⟶ (Δ[m] ⊗ Δ[n]) ⊗ Δ[1] where
  app d := ↾fun z ↦ ((stdSimplex.objMk ((sectionFirst m n).comp (stdSimplex.asOrderHom z)),
    stdSimplex.objMk ((sectionSecond m n).comp (stdSimplex.asOrderHom z))),
    stdSimplex.objMk ((sectionTime m n).comp (stdSimplex.asOrderHom z)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> apply stdSimplex.ext <;> intro i <;> rfl

private theorem sectionOrdinal_comp :
    sectionOrdinal.{u} m n ≫ fatJoinStdCylinderOrdinal m n = 𝟙 _ := by
  refine stdSimplex_hom_ext_of_apply fun k z i ↦ Fin.ext ?_
  change ((fatJoinStdCylinderOrdinal m n).app _ ((sectionOrdinal m n).app _ z) i : ℕ) = z i
  rw [fatJoinStdCylinderOrdinal_apply]
  change (if (if (z i : ℕ) ≤ m then (0 : Fin 2) else 1) = 0 then min (z i : ℕ) m
    else m + 1 + ((z i : ℕ) - (m + 1))) = z i
  split_ifs <;> omega

/-- **The section of the comparison** for two standard simplices: `i ↦ (i, 0, 0)` for `i ≤ m`
and `m + 1 + j ↦ (m, j, 1)` on the cylinder. -/
def fatJoinStdSection : simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ fatJoin Δ[m] Δ[n] :=
  (simplicialJoinStdIso m n).hom ≫ sectionOrdinal m n ≫ fatJoinCylinder _ _

private theorem fatJoinCylinderComparison_eq :
    fatJoinCylinderComparison (Δ[m] : SSet.{u}) Δ[n] =
      fatJoinStdCylinderOrdinal m n ≫ (simplicialJoinStdIso m n).inv := by
  rw [← fatJoinCylinderComparison_stdSimplex, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The section is a section: `s ≫ φ = 1`. -/
@[reassoc (attr := simp)]
theorem fatJoinStdSection_comp :
    fatJoinStdSection.{u} m n ≫ fatJoinComparison Δ[m] Δ[n] = 𝟙 _ := by
  rw [fatJoinStdSection, Category.assoc, Category.assoc, fatJoinCylinder_comparison,
    fatJoinCylinderComparison_eq, reassoc_of% sectionOrdinal_comp, Iso.hom_inv_id]

/-- At time `u`, the vertex `(b, t)` stays at `b`, except that it is `0` when `t = u = 0`. -/
private def lowerOrd : ((Fin (n + 1) × Fin 2) × Fin 2) →o Fin (n + 1) where
  toFun p := if p.1.2 = 0 ∧ p.2 = 0 then 0 else p.1.1
  monotone' p q h := by
    obtain ⟨⟨hb, ht⟩, hu⟩ := h
    dsimp only
    split_ifs with hp hq hq
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd ⟨le_antisymm (hq.1 ▸ ht) (Fin.zero_le _),
        le_antisymm (hq.2 ▸ hu) (Fin.zero_le _)⟩ hp
    · exact hb

/-- At time `u`, the vertex `(a, t)` stays at `a`, except that it is `m` when `t = u = 1`. -/
private def upperOrd : ((Fin (m + 1) × Fin 2) × Fin 2) →o Fin (m + 1) where
  toFun p := if p.1.2 = 1 ∧ p.2 = 1 then Fin.last m else p.1.1
  monotone' p q h := by
    have up : ∀ c d : Fin 2, c = 1 → c ≤ d → d = 1 := by decide
    obtain ⟨⟨ha, ht⟩, hu⟩ := h
    dsimp only
    split_ifs with hp hq hq
    · exact le_rfl
    · exact absurd ⟨up _ _ hp.1 ht, up _ _ hp.2 hu⟩ hq
    · exact Fin.le_last _
    · exact ha

/-- The `Δⁿ` coordinate of the homotopy from `r` to the identity. -/
private def lowerMap : (((Δ[m] ⊗ Δ[n]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun z ↦ stdSimplex.objMk ((lowerOrd n).comp
    (((stdSimplex.asOrderHom z.1.1.2).prod (stdSimplex.asOrderHom z.1.2)).prod
      (stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

/-- The `Δᵐ` coordinate of the homotopy from `r` to `c`. -/
private def upperMap : (((Δ[m] ⊗ Δ[n]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m] where
  app d := ↾fun z ↦ stdSimplex.objMk ((upperOrd m).comp
    (((stdSimplex.asOrderHom z.1.1.1).prod (stdSimplex.asOrderHom z.1.2)).prod
      (stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

@[reassoc (attr := simp)]
private theorem ι₁_lowerMap : SSet.ι₁ ≫ lowerMap.{u} m n = fst _ _ ≫ snd _ _ := by
  refine stdSimplex_hom_ext_of_apply fun _ z i ↦ ?_
  change (if z.2 i = 0 ∧ (1 : Fin 2) = 0 then 0 else z.1.2 i) = z.1.2 i
  simp

@[reassoc (attr := simp)]
private theorem whiskerRight_ι₁_lowerMap :
    (SSet.ι₁ ▷ Δ[1]) ≫ lowerMap.{u} m n = fst _ _ ≫ snd _ _ := by
  refine stdSimplex_hom_ext_of_apply fun _ z i ↦ ?_
  change (if (1 : Fin 2) = 0 ∧ z.2 i = 0 then 0 else z.1.2 i) = z.1.2 i
  simp

@[reassoc (attr := simp)]
private theorem ι₁_ι₀_lowerMap : SSet.ι₁ ≫ SSet.ι₀ ≫ lowerMap.{u} m n = snd _ _ := by
  rw [← SSet.ι₀_comp_assoc, whiskerRight_ι₁_lowerMap, SSet.ι₀_fst_assoc]

@[reassoc (attr := simp)]
private theorem ι₀_upperMap : SSet.ι₀ ≫ upperMap.{u} m n = fst _ _ ≫ fst _ _ := by
  refine stdSimplex_hom_ext_of_apply fun _ z i ↦ ?_
  change (if z.2 i = 1 ∧ (0 : Fin 2) = 1 then Fin.last m else z.1.1 i) = z.1.1 i
  simp

@[reassoc (attr := simp)]
private theorem whiskerRight_ι₀_upperMap :
    (SSet.ι₀ ▷ Δ[1]) ≫ upperMap.{u} m n = fst _ _ ≫ fst _ _ := by
  refine stdSimplex_hom_ext_of_apply fun _ z i ↦ ?_
  change (if (0 : Fin 2) = 1 ∧ z.2 i = 1 then Fin.last m else z.1.1 i) = z.1.1 i
  simp

/-- The homotopy on the cylinder from `r` to the identity: it moves `(i, 0, 0)` to `(i, j, 0)`. -/
private def lowerDeformation :
    (((Δ[m] ⊗ Δ[n]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) ⟶ (Δ[m] ⊗ Δ[n]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (lowerMap m n)) (fst _ _ ≫ snd _ _)

/-- The homotopy on the cylinder from `r` to `c`: it moves `(i, j, 1)` to `(m, j, 1)`. -/
private def upperDeformation :
    (((Δ[m] ⊗ Δ[n]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) ⟶ (Δ[m] ⊗ Δ[n]) ⊗ Δ[1] :=
  lift (lift (upperMap m n) (fst _ _ ≫ SSet.ι₀ ≫ lowerMap m n)) (fst _ _ ≫ snd _ _)

private theorem lowerDeformation_zero : (SSet.ι₀ ▷ Δ[1]) ≫ lowerDeformation.{u} m n ≫
    fatJoinCylinder _ _ = fst _ _ ≫ fst _ _ ≫ fatJoinInl _ _ := by
  rw [← Category.assoc, comp_fatJoinCylinder_of_zero] <;> simp [lowerDeformation]

private theorem lowerDeformation_one : (SSet.ι₁ ▷ Δ[1]) ≫ lowerDeformation.{u} m n ≫
    fatJoinCylinder _ _ = fst _ _ ≫ snd _ _ ≫ fatJoinInr _ _ := by
  rw [← Category.assoc, comp_fatJoinCylinder_of_one] <;> simp [lowerDeformation]

private theorem upperDeformation_zero : (SSet.ι₀ ▷ Δ[1]) ≫ upperDeformation.{u} m n ≫
    fatJoinCylinder _ _ = fst _ _ ≫ fst _ _ ≫ fatJoinInl _ _ := by
  rw [← Category.assoc, comp_fatJoinCylinder_of_zero] <;> simp [upperDeformation]

private theorem upperDeformation_one : (SSet.ι₁ ▷ Δ[1]) ≫ upperDeformation.{u} m n ≫
    fatJoinCylinder _ _ = fst _ _ ≫ snd _ _ ≫ fatJoinInr _ _ := by
  rw [← Category.assoc, comp_fatJoinCylinder_of_one] <;> simp [upperDeformation]

/-- Both homotopies start at `r`. -/
private theorem ι₀_lowerDeformation :
    SSet.ι₀ ≫ lowerDeformation.{u} m n = SSet.ι₀ ≫ upperDeformation m n := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [lowerDeformation, upperDeformation]
  · simp [lowerDeformation, upperDeformation]

private theorem ι₁_lowerDeformation : SSet.ι₁ ≫ lowerDeformation.{u} m n = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [lowerDeformation]
  · simp [lowerDeformation]

private theorem ι₁_upperDeformation :
    SSet.ι₁ ≫ upperDeformation.{u} m n = fatJoinStdCylinderOrdinal m n ≫ sectionOrdinal m n := by
  apply SSet.hom_ext
  rintro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  have ht (i : Fin (k + 1)) : z.2 i = 0 ∨ z.2 i = 1 := by
    generalize z.2 i = c
    fin_cases c <;> simp
  have ha (i : Fin (k + 1)) : ((z.1.1 i : Fin (m + 1)) : ℕ) ≤ m := Fin.is_le _
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> apply stdSimplex.ext <;> intro i <;> apply Fin.ext <;>
    have hv := fatJoinStdCylinderOrdinal_apply.{u} m n z i
  · change ((if z.2 i = 1 ∧ (1 : Fin 2) = 1 then Fin.last m else z.1.1 i : Fin (m + 1)) : ℕ) =
      min ((fatJoinStdCylinderOrdinal m n).app _ z i : ℕ) m
    rcases ht i with h | h <;> simp [h] at hv ⊢ <;> omega
  · change ((if z.2 i = 0 ∧ (0 : Fin 2) = 0 then 0 else z.1.2 i : Fin (n + 1)) : ℕ) =
      ((fatJoinStdCylinderOrdinal m n).app _ z i : ℕ) - (m + 1)
    rcases ht i with h | h <;> simp [h] at hv ⊢ <;> omega
  · change (z.2 i : ℕ) =
      ((if ((fatJoinStdCylinderOrdinal m n).app _ z i : ℕ) ≤ m then 0 else 1 : Fin 2) : ℕ)
    rcases ht i with h | h <;> simp [h] at hv
    · simp [h, hv, ha]
    · have hm : ¬m + 1 + ((z.1.2 i : Fin (n + 1)) : ℕ) ≤ m := by omega
      simp [h, hv, hm]

/-- **HTT Proposition 4.2.1.2 for two standard simplices**, for the shared test: the
comparison `Δᵐ ⋄ Δⁿ ⟶ Δᵐ ⋆ Δⁿ` lies in `SSet.categoricalEquivalences`. The section `s` is a strict
right inverse. Two homotopies from `r`, constant at each vertex, join `φ ≫ s` and the identity,
so restriction along `s` inverts restriction along `φ` on isomorphism classes. -/
theorem categoricalEquivalences_fatJoinComparison_stdSimplex :
    SSet.categoricalEquivalences (fatJoinComparison (Δ[m] : SSet.{u}) Δ[n]) := by
  let x₀ : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let y₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let H₁ := fatJoinDeformation _ (lowerDeformation_zero.{u} m n) (lowerDeformation_one m n)
  let H₂ := fatJoinDeformation _ (upperDeformation_zero.{u} m n) (upperDeformation_one m n)
  have start : SSet.ι₀ ≫ H₁ = SSet.ι₀ ≫ H₂ := by
    apply fatJoin.hom_ext_of_cylinder x₀ y₀
    rw [← SSet.ι₀_comp_assoc, ← SSet.ι₀_comp_assoc,
      fatJoinCylinder_whiskerRight_fatJoinDeformation,
      fatJoinCylinder_whiskerRight_fatJoinDeformation, reassoc_of% ι₀_lowerDeformation]
  have end₁ : SSet.ι₁ ≫ H₁ = 𝟙 _ := by
    apply fatJoin.hom_ext_of_cylinder x₀ y₀
    rw [← SSet.ι₁_comp_assoc, fatJoinCylinder_whiskerRight_fatJoinDeformation,
      reassoc_of% ι₁_lowerDeformation, Category.comp_id]
  have end₂ : SSet.ι₁ ≫ H₂ = fatJoinComparison _ _ ≫ fatJoinStdSection m n := by
    apply fatJoin.hom_ext_of_cylinder x₀ y₀
    rw [← SSet.ι₁_comp_assoc, fatJoinCylinder_whiskerRight_fatJoinDeformation,
      reassoc_of% ι₁_upperDeformation, fatJoinCylinder_comparison_assoc,
      fatJoinCylinderComparison_eq, fatJoinStdSection, Category.assoc, Iso.inv_hom_id_assoc]
  intro Q _
  let F := hoFunctor ⋙ isomorphismClasses
  have e₁ := isomorphismClasses_pre_eq_of_cylinder H₁
    (cylinderEdge_fatJoinDeformation _ _ _ x₀ y₀) Q
  have e₂ := isomorphismClasses_pre_eq_of_cylinder H₂
    (cylinderEdge_fatJoinDeformation _ _ _ x₀ y₀) Q
  rw [start, end₁] at e₁
  rw [end₂] at e₂
  have left : F.map ((pre (fatJoinComparison _ _)).app Q) ≫
      F.map ((pre (fatJoinStdSection m n)).app Q) = 𝟙 _ := by
    rw [← F.map_comp, ← NatTrans.comp_app, ← pre_map, fatJoinStdSection_comp, pre_id]
    exact F.map_id _
  have right : F.map ((pre (fatJoinStdSection m n)).app Q) ≫
      F.map ((pre (fatJoinComparison _ _)).app Q) = 𝟙 _ := by
    rw [← F.map_comp, ← NatTrans.comp_app, ← pre_map, ← e₂, e₁, pre_id]
    exact F.map_id _
  have L : Function.LeftInverse (F.map ((pre (fatJoinStdSection m n)).app Q))
      (F.map ((pre (fatJoinComparison _ _)).app Q)) := fun x ↦ ConcreteCategory.congr_hom left x
  have R : Function.RightInverse (F.map ((pre (fatJoinStdSection m n)).app Q))
      (F.map ((pre (fatJoinComparison _ _)).app Q)) := fun x ↦ ConcreteCategory.congr_hom right x
  exact ⟨L.injective, R.surjective⟩

/-- The conclusion of `categoricalEquivalences_fatJoinComparison_stdSimplex` in the sense of HTT
Definition 1.1.5.14, through one direction of HTT Proposition 2.2.5.8. -/
theorem isCategoricalEquivalence_fatJoinComparison_stdSimplex :
    SimplicialMap.IsCategoricalEquivalence (fatJoinComparison (Δ[m] : SSet.{u}) Δ[n]) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_fatJoinComparison_stdSimplex m n)

end Simplices

end

end HigherToposTheory
