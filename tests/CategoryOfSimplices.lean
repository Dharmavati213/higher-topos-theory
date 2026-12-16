import HigherToposTheory

/-!
Root-import regressions for categories of simplices. If `K ⟶ Δ[0]` lifts against every
monomorphism, then the nerve of the category of simplices `Δ/K` is weakly contractible.
Run with `lake env lean -DwarningAsError=true tests/CategoryOfSimplices.lean`
after building the Book.

The lifting hypothesis holds for the point and for the walking coherent isomorphism. It fails
for the standard simplex `Δ[1]`, which is not a Kan complex. The conclusion still holds there:
the last degeneracy retracts `Δ[n]` from its right cone, and `Δ/Δ[n]` has a terminal object.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite HomotopicalAlgebra
open HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace CategoryOfSimplicesTests
noncomputable section

/-! ### Trivially fibrant simplicial sets -/

-- The point lifts against every map.
example : IsWeaklyContractible (nerve (CategoryOfSimplices (Δ[0] : SSet.{u}))) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  exact isWeaklyContractible_nerve_categoryOfSimplices_of_rlp _ (rlp_of_isIso _ _)

-- The walking coherent isomorphism is a contractible Kan complex that lifts against every
-- monomorphism over the point.
example : IsWeaklyContractible (nerve (CategoryOfSimplices coherentIso.{u})) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_rlp _ coherentIso.rlp_terminal_from

/-! ### Standard simplices -/

/-- The standard 1-simplex is not a Kan complex: its nondegenerate edge has no inverse. This
repeats the proof of `not_kanComplex_stdSimplex_one` in `tests/GeometricKanComparison.lean`. -/
theorem not_kanComplex_stdSimplex_one : ¬ (Δ[1] : SSet.{u}).KanComplex := by
  intro h
  let Q := nerve (ULift.{u} (Fin 2))
  have : Q.KanComplex := isFibrant_of_fibration (stdSimplex.isoNerve.{u} 1).inv
  let e := nerve.edgeMk (homOfLE (show (ULift.up 0 : ULift.{u} (Fin 2)) ≤ ULift.up 1 by decide))
  have hm : e.edge ∈ (equivalenceCore Q).obj (op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 Q) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (ULift.up_le.mp (leOfHom (nerve.homEquiv ei.inv)))

/-- So `Δ[1] ⟶ Δ[0]` does not lift against all monomorphisms: horn inclusions are
monomorphisms, and lifting against them makes `Δ[1]` a Kan complex. -/
theorem not_rlp_monomorphisms_stdSimplex_one :
    ¬ (monomorphisms SSet.{u}).rlp (terminal.from (Δ[1] : SSet.{u})) := fun h ↦
  not_kanComplex_stdSimplex_one ((modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ h))

/-- The face of `⦋n + 1⦌` opposite the last vertex is a section of the last degeneracy. -/
theorem inl'_comp_σ_last (n : ℕ) :
    AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ ≫ SimplexCategory.σ (Fin.last n) = 𝟙 _ := by
  ext i : 3
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    AugmentedSimplexCategory.inl'_eval, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
  exact Fin.predAbove_last_castSucc

/-- The last degeneracy `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1] ⟶ Δ[n]`. -/
abbrev lastDegeneracy (n : ℕ) : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ Δ[n] :=
  (simplicialJoinStdIso n 0).hom ≫ stdSimplex.map (SimplexCategory.σ (Fin.last n))

/-- The last degeneracy retracts `Δ[n]` from its right cone. -/
theorem inl_lastDegeneracy (n : ℕ) :
    simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ lastDegeneracy n = 𝟙 _ := by
  rw [lastDegeneracy, ← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp,
    inl'_comp_σ_last, CategoryTheory.Functor.map_id]

-- The retraction form applies to `Δ[n]`, which is not covered by the lifting hypothesis.
example (n : ℕ) : IsWeaklyContractible (nerve (CategoryOfSimplices (Δ[n] : SSet.{u}))) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_retraction _ (inl_lastDegeneracy n)

-- Directly: the identity of `Δ[n]` is a terminal object of `Δ/Δ[n]`.
example (n : ℕ) : IsWeaklyContractible (nerve (CategoryOfSimplices (Δ[n] : SSet.{u}))) :=
  isWeaklyContractible_nerve_of_isTerminal (c := CategoryOfSimplices.mk (𝟙 (Δ[n] : SSet.{u})))
    (IsTerminal.ofUniqueHom (fun x ↦ CategoryOfSimplices.homMk x.simplex (Category.comp_id _))
      fun _ m ↦ CategoryOfSimplices.hom_ext ((Category.comp_id _).symm.trans
        (CategoryOfSimplices.w m)))

/-! ### The cone construction -/

section Cone

variable {K : SSet.{u}} (h : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ K)
  (hh : simplicialJoinInl K Δ[0] ≫ h = 𝟙 K)

-- The cone functor sends an `n`-simplex to an `(n + 1)`-simplex, and the maps of standard
-- simplices of morphisms to their joins with `Δ[0]`.
example (x : CategoryOfSimplices K) : ((CategoryOfSimplices.cone h).obj x).dim = x.dim + 1 :=
  CategoryOfSimplices.cone_obj_dim h x

example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    ((CategoryOfSimplices.cone h).map f).hom.left = CategoryOfSimplices.coneMap f.hom.left :=
  CategoryOfSimplices.cone_map_hom_left h f

-- The cone simplex restricts to `σ` on its base face and to the apex at its cone point.
example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) :
    CategoryOfSimplices.baseFace n ≫ CategoryOfSimplices.coneSimplex h σ = σ :=
  CategoryOfSimplices.baseFace_coneSimplex h hh σ

example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) :
    CategoryOfSimplices.conePoint n ≫ CategoryOfSimplices.coneSimplex h σ =
      (CategoryOfSimplices.apex h).simplex :=
  CategoryOfSimplices.conePoint_coneSimplex h σ

-- The two natural transformations into the cone functor.
example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.toCone h hh).app x).hom.left = CategoryOfSimplices.baseFace x.dim :=
  CategoryOfSimplices.toCone_app_hom_left h hh x

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.apexToCone h).app x).hom.left =
      CategoryOfSimplices.conePoint x.dim :=
  CategoryOfSimplices.apexToCone_app_hom_left h x

-- After `ext : 1`, the simp set computes the maps of standard simplices.
example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    (CategoryOfSimplices.toCone h hh).app x ≫ (CategoryOfSimplices.cone h).map f =
      f ≫ (CategoryOfSimplices.toCone h hh).app y := by
  ext : 1
  simp

example {x y : CategoryOfSimplices K} (f : x ⟶ y) :
    (CategoryOfSimplices.apexToCone h).app x ≫ (CategoryOfSimplices.cone h).map f =
      (CategoryOfSimplices.apexToCone h).app y := by
  ext : 1
  simp

-- The cone functor preserves identities and composites, by the simp lemmas `coneMap_id` and
-- `coneMap_comp` on the maps of standard simplices.
example (x : CategoryOfSimplices K) : (CategoryOfSimplices.cone h).map (𝟙 x) = 𝟙 _ := by
  ext : 1
  simp

example {x y z : CategoryOfSimplices K} (f : x ⟶ y) (g : y ⟶ z) :
    (CategoryOfSimplices.cone h).map (f ≫ g) =
      (CategoryOfSimplices.cone h).map f ≫ (CategoryOfSimplices.cone h).map g := by
  ext : 1
  simp

end Cone

/-! ### Functoriality in the simplicial set -/

section Map

variable {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M)

-- A map `f : K ⟶ L` sends `σ : Δ[n] ⟶ K` to `σ ≫ f` and keeps the maps of standard simplices.
example {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ K) :
    (CategoryOfSimplices.map f).obj (CategoryOfSimplices.mk σ) =
      CategoryOfSimplices.mk (σ ≫ f) := by
  simp

example (x : CategoryOfSimplices K) : ((CategoryOfSimplices.map f).obj x).dim = x.dim := by
  simp

example (x : CategoryOfSimplices K) :
    ((CategoryOfSimplices.map f).obj x).simplex = x.simplex ≫ f := by
  simp

example {x y : CategoryOfSimplices K} (φ : x ⟶ y) :
    ((CategoryOfSimplices.map f).map φ).hom.left = φ.hom.left := by
  simp

-- The construction is functorial on the nose.
example : CategoryOfSimplices.map (𝟙 K) = 𝟭 _ :=
  CategoryOfSimplices.map_id

example : CategoryOfSimplices.map (f ≫ g) = CategoryOfSimplices.map f ⋙ CategoryOfSimplices.map g :=
  CategoryOfSimplices.map_comp f g

end Map

/-! ### The zigzag criterion -/

-- The identity of `[1]` maps to the constant functor at its top element.
example : IsWeaklyContractible (nerve (ULift.{u} (Fin 2))) :=
  isWeaklyContractible_nerve_of_zigzag_const ⟨1⟩
    (Zigzag.of_hom { app := fun x ↦ homOfLE (ULift.up_le.mpr (Fin.le_last x.down)) })

end
end CategoryOfSimplicesTests
