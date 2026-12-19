module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
import HigherToposTheory.Chapter4.CofinalComposition

/-!
# The opposite of the simplex category is sifted

HTT Lemma 5.5.8.4 (April 9, 2017, printed p. 506,
[PDF p. 524](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=524)).

## Sifted nerves

For a small category `C`, the comparison `N(C) × N(C) ⟶ N(C × C)` is an isomorphism
(`isIso_nerveProdComparison`), and it carries the diagonal of `N(C)` to the nerve of the
diagonal functor `C ⥤ C × C`. By the form of HTT Theorem 4.1.3.1 for nerves
(`isCofinal_nerveMap_iff`), `N(C)` is therefore sifted exactly when `C` is nonempty and each
comma category `StructuredArrow d (Functor.diag C)` has a weakly contractible nerve
(`isSifted_nerve_iff`). This is the reduction made at the start of HTT's proof.

## The comma categories of `Δᵒᵖ`

For `d = ([m], [n])`, an object of the comma category is an object `[k]` of `Δ` with maps
`[k] ⟶ [m]` and `[k] ⟶ [n]`, and a morphism is a map of `Δ` in the opposite direction
compatible with both. The comma category is the opposite of the category of simplices of
`Δ[m] × Δ[n]`, the category `Δ/[m] ×_Δ Δ/[n]` of HTT.

HTT passes to the full subcategory of injective simplices, which has a left adjoint inclusion,
and identifies its nerve with the barycentric subdivision of `Δ[m] × Δ[n]`. We argue directly
instead (a non-source route). Appending the last vertex of `[m]` and of `[n]` to a simplex
`[k] ⟶ [m]`, `[k] ⟶ [n]` gives a simplex of dimension `k + 1`, functorially. The face of
`[k + 1]` opposite the new vertex and the new vertex itself give natural transformations from
this functor to the identity and to the constant functor at the vertex `(m, n)`. The identity
is thus joined to a constant functor by a zigzag of natural transformations, so the nerve is
weakly contractible (`isWeaklyContractible_nerve_of_zigzag_const`).

HTT writes `N(Δ)ᵒᵖ` for the opposite of the simplicial set `N(Δ)`. It is isomorphic to the
nerve of `Δᵒᵖ` (`nerveOpIso`), and siftedness is invariant under isomorphism
(`IsSifted.of_iso`). Both forms are stated. Since `SimplexCategory` lies in `Type`, both
simplicial sets lie in `SSet.{0}`.
-/

public section

open CategoryTheory Opposite MonoidalCategory SimplexCategory
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Siftedness is invariant under isomorphism of simplicial sets. -/
theorem IsSifted.of_iso {K L : SSet.{u}} (e : K ≅ L) (hK : IsSifted K) : IsSifted L where
  nonempty := hK.nonempty.map (e.hom.app _)
  isCofinal_diag := by
    have h : lift (𝟙 L) (𝟙 L) = e.inv ≫ lift (𝟙 K) (𝟙 K) ≫ (e.hom ⊗ₘ e.hom) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h]
    exact (isCofinal_of_isIso _).comp (hK.isCofinal_diag.comp (isCofinal_of_isIso _))

/-! ### Sifted nerves -/

section Nerve

variable (C : Type u) [Category.{u} C]

/-- The comparison `N(C) × N(E) ⟶ N(C × E)` is an isomorphism. Its inverse composes a chain of
`C × E` with the two projections. -/
instance isIso_nerveProdComparison (E : Type u) [Category.{u} E] :
    IsIso (nerveProdComparison C E) := by
  refine ⟨{ app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst C E, x ⋙ CategoryTheory.Prod.snd C E)
            naturality _ _ _ := rfl }, ?_, ?_⟩ <;>
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app,
      NatTrans.id_app, ConcreteCategory.id_apply]
    rfl

/-- The diagonal of `N(C)` followed by the comparison `N(C) × N(C) ⟶ N(C × C)` is the nerve of
the diagonal functor. -/
theorem lift_id_id_comp_nerveProdComparison :
    lift (𝟙 (nerve C)) (𝟙 (nerve C)) ≫ nerveProdComparison C C = nerveMap (Functor.diag C) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  rfl

/-- The diagonal of `N(C)` is cofinal exactly when the nerve of the diagonal functor is. -/
theorem isCofinal_lift_id_id_nerve_iff :
    IsCofinal (lift (𝟙 (nerve C)) (𝟙 (nerve C))) ↔ IsCofinal (nerveMap (Functor.diag C)) := by
  rw [← lift_id_id_comp_nerveProdComparison]
  refine ⟨fun h ↦ h.comp (isCofinal_of_isIso _), fun h ↦ ?_⟩
  simpa using h.comp (isCofinal_of_isIso (inv (nerveProdComparison C C)))

/-- The nerve of a small category `C` is sifted (HTT Definition 5.5.8.1) exactly when `C` is
nonempty and, for every pair `d` of objects, the comma category
`StructuredArrow d (Functor.diag C)` has a weakly contractible nerve. This comma category is the
fiber product `C ×_{C × C} (C × C)_{d/}` of HTT Theorem 4.1.3.1. -/
theorem isSifted_nerve_iff :
    IsSifted (nerve C) ↔ Nonempty C ∧
      ∀ d : C × C, IsWeaklyContractible (nerve (StructuredArrow d (Functor.diag C))) := by
  rw [← isCofinal_nerveMap_iff, ← isCofinal_lift_id_id_nerve_iff]
  exact ⟨fun h ↦ ⟨nerveEquiv.nonempty_congr.1 h.nonempty, h.isCofinal_diag⟩,
    fun h ↦ ⟨nerveEquiv.nonempty_congr.2 h.1, h.2⟩⟩

end Nerve

/-! ### The comma categories of the diagonal of `Δᵒᵖ` -/

namespace SiftedSimplexCategory

/-- The extension of `a : X ⟶ Y` to `[X.len + 1]` that sends the new last vertex to the last
vertex of `Y`. -/
private def snocLast {X Y : SimplexCategory} (a : X ⟶ Y) : ⦋X.len + 1⦌ ⟶ Y :=
  Hom.mk ⟨Fin.snoc (α := fun _ ↦ Fin (Y.len + 1)) a.toOrderHom (Fin.last _), fun i j hij ↦ by
    cases j using Fin.lastCases with
    | last => simpa using Fin.le_last _
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => simpa using a.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hij)⟩

private theorem snocLast_castSucc {X Y : SimplexCategory} (a : X ⟶ Y) (i : Fin (X.len + 1)) :
    (snocLast a).toOrderHom i.castSucc = a.toOrderHom i :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin (Y.len + 1)) ..

private theorem snocLast_last {X Y : SimplexCategory} (a : X ⟶ Y) :
    (snocLast a).toOrderHom (Fin.last (X.len + 1)) = Fin.last Y.len :=
  Fin.snoc_last (α := fun _ ↦ Fin (Y.len + 1)) ..

/-- The extension `[X.len + 1] ⟶ [Y.len + 1]` of `h : X ⟶ Y` that fixes the last vertex. -/
private def extend {X Y : SimplexCategory} (h : X ⟶ Y) : ⦋X.len + 1⦌ ⟶ ⦋Y.len + 1⦌ :=
  snocLast (h ≫ δ (Fin.last (Y.len + 1)))

private theorem δ_last_apply (k : ℕ) (j : Fin (k + 1)) :
    (δ (Fin.last (k + 1))).toOrderHom j = j.castSucc :=
  Fin.succAbove_last_apply j

/-- The face opposite the new vertex restricts `snocLast a` to `a`. -/
private theorem δ_last_comp_snocLast {X Y : SimplexCategory} (a : X ⟶ Y) :
    δ (Fin.last (X.len + 1)) ≫ snocLast a = a := by
  ext i : 3
  simp [δ_last_apply, snocLast_castSucc]

/-- The new vertex of `snocLast a` is the last vertex of the target. -/
private theorem const_last_comp_snocLast {X Y : SimplexCategory} (a : X ⟶ Y) :
    const ⦋0⦌ ⦋X.len + 1⦌ (Fin.last (X.len + 1)) ≫ snocLast a = const ⦋0⦌ Y (Fin.last Y.len) := by
  rw [const_comp, snocLast_last]

private theorem extend_comp_snocLast {X Y Z : SimplexCategory} (h : X ⟶ Y) (a : Y ⟶ Z) :
    extend h ≫ snocLast a = snocLast (h ≫ a) := by
  ext i : 3
  cases i using Fin.lastCases <;> simp [extend, δ_last_apply, snocLast_castSucc, snocLast_last]

private theorem extend_id (X : SimplexCategory) : extend (𝟙 X) = 𝟙 ⦋X.len + 1⦌ := by
  ext i : 3
  cases i using Fin.lastCases <;> simp [extend, δ_last_apply, snocLast_castSucc, snocLast_last]

private theorem extend_comp {X Y Z : SimplexCategory} (h : X ⟶ Y) (h' : Y ⟶ Z) :
    extend (h ≫ h') = extend h ≫ extend h' := by
  ext i : 3
  cases i using Fin.lastCases <;> simp [extend, δ_last_apply, snocLast_castSucc, snocLast_last]

variable {d : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

/-- The object of the comma category given by maps `[k] ⟶ [m]` and `[k] ⟶ [n]`. -/
private def mkObj {k : ℕ} (a : ⦋k⦌ ⟶ d.1.unop) (b : ⦋k⦌ ⟶ d.2.unop) :
    StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ) :=
  StructuredArrow.mk (Y := op ⦋k⦌) (⟨a.op, b.op⟩ : d ⟶ (op ⦋k⦌, op ⦋k⦌))

private theorem unop_right_comp_fst {x y : StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ)}
    (g : x ⟶ y) : g.right.unop ≫ x.hom.1.unop = y.hom.1.unop := by
  rw [← StructuredArrow.w g]
  rfl

private theorem unop_right_comp_snd {x y : StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ)}
    (g : x ⟶ y) : g.right.unop ≫ x.hom.2.unop = y.hom.2.unop := by
  rw [← StructuredArrow.w g]
  rfl

/-- The cone functor appends the last vertices of `[m]` and `[n]` to a simplex. -/
private def cone :
    StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ) ⥤
      StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ) where
  obj x := mkObj (snocLast x.hom.1.unop) (snocLast x.hom.2.unop)
  map g := StructuredArrow.homMk (extend g.right.unop).op <| Prod.hom_ext
    (Quiver.Hom.unop_inj ((extend_comp_snocLast _ _).trans
      (congrArg snocLast (unop_right_comp_fst g))))
    (Quiver.Hom.unop_inj ((extend_comp_snocLast _ _).trans
      (congrArg snocLast (unop_right_comp_snd g))))
  map_id x := StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (extend_id x.right.unop))
  map_comp f g := StructuredArrow.hom_ext _ _
    (Quiver.Hom.unop_inj (extend_comp g.right.unop f.right.unop))

/-- The faces opposite the appended vertex, from the cone functor to the identity. -/
private def coneToId : cone (d := d) ⟶ 𝟭 _ where
  app x := StructuredArrow.homMk (δ (Fin.last (x.right.unop.len + 1))).op <| Prod.hom_ext
    (Quiver.Hom.unop_inj (δ_last_comp_snocLast _)) (Quiver.Hom.unop_inj (δ_last_comp_snocLast _))
  naturality _ _ g := StructuredArrow.hom_ext _ _
    (Quiver.Hom.unop_inj (δ_last_comp_snocLast (g.right.unop ≫ δ (Fin.last _))))

variable (d) in
/-- The vertex `(m, n)` of `Δ[m] × Δ[n]`, as an object of the comma category. -/
private def apex : StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ) :=
  mkObj (const ⦋0⦌ d.1.unop (Fin.last d.1.unop.len))
    (const ⦋0⦌ d.2.unop (Fin.last d.2.unop.len))

/-- The appended vertices, from the cone functor to the constant functor at `apex d`. -/
private def coneToApex : cone (d := d) ⟶ (Functor.const _).obj (apex d) where
  app x := StructuredArrow.homMk
    (const ⦋0⦌ ⦋x.right.unop.len + 1⦌ (Fin.last (x.right.unop.len + 1))).op <| Prod.hom_ext
      (Quiver.Hom.unop_inj (const_last_comp_snocLast _))
      (Quiver.Hom.unop_inj (const_last_comp_snocLast _))
  naturality _ _ g := StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
    ((const_last_comp_snocLast (g.right.unop ≫ δ (Fin.last _))).trans (Category.id_comp _).symm))

end SiftedSimplexCategory

open SiftedSimplexCategory in
/-- Each comma category `StructuredArrow d (Functor.diag Δᵒᵖ)`, the category `Δ/[m] ×_Δ Δ/[n]`
of HTT for `d = ([m], [n])`, has a weakly contractible nerve. Its identity functor is joined to
the constant functor at the vertex `(m, n)` through the functor appending that vertex. -/
theorem isWeaklyContractible_nerve_structuredArrow_diag_simplexCategory_op
    (d : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    IsWeaklyContractible (nerve (StructuredArrow d (Functor.diag SimplexCategoryᵒᵖ))) :=
  isWeaklyContractible_nerve_of_zigzag_const (apex d)
    ((Zigzag.of_inv coneToId).trans (Zigzag.of_hom coneToApex))

/-- **HTT Lemma 5.5.8.4.** The nerve of `Δᵒᵖ` is sifted. -/
theorem isSifted_nerve_simplexCategory_op : IsSifted (nerve SimplexCategoryᵒᵖ) :=
  (isSifted_nerve_iff _).2
    ⟨⟨op ⦋0⦌⟩, isWeaklyContractible_nerve_structuredArrow_diag_simplexCategory_op⟩

/-- **HTT Lemma 5.5.8.4**, as printed: the opposite `N(Δ)ᵒᵖ` of the simplicial set `N(Δ)` is
sifted. -/
theorem isSifted_op_nerve_simplexCategory : IsSifted (nerve SimplexCategory).op :=
  isSifted_nerve_simplexCategory_op.of_iso (nerveOpIso _)

end HigherToposTheory
