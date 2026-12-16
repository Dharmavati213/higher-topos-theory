import HigherToposTheory

/-!
Root-import regressions for HTT §2.3.4, Proposition 2.3.4.7 to Corollary 2.3.4.10.
Run with `lake env lean -DwarningAsError=true tests/NCategoryCharacterizations.lean` after
building the Book.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NCategoryCharacterizationsTests
noncomputable section

/-! ### Proposition 2.3.4.7 -/

-- In the nerve of a category, maps whose restrictions to the `1`-skeleton are homotopic relative
-- to the `0`-skeleton are equal.
example (E : Type u) [SmallCategory E] {K : SSet.{u}} (f f' : K ⟶ nerve E)
    (hf : IsHomotopicRelSkeleton 1 f f') : f = f' :=
  (isNCategory_one_nerve E).eq_of_isHomotopicRelSkeleton hf

-- The characterization, for the nerve of a partial order at `n = 0`.
example : ∀ (K : SSet.{0}) (f f' : K ⟶ nerve (Fin 3)), IsHomotopicRelSkeleton 0 f f' → f = f' :=
  (isNCategory_iff_forall_isHomotopicRelSkeleton (by norm_num)).1 (isNCategory_zero_nerve _)

-- A non-example: in the nerve of the walking isomorphism two distinct maps have homotopic
-- restrictions to the `0`-skeleton.
example : ¬ ∀ (K : SSet.{u}) (f f' : K ⟶ coherentIso.{u}), IsHomotopicRelSkeleton 0 f f' → f = f' :=
  fun H ↦ not_isNCategory_zero_coherentIso
    ((isNCategory_iff_forall_isHomotopicRelSkeleton (by norm_num)).2 H)

-- For `n = -1` both skeleta in `IsHomotopicRelSkeleton (-1)` are empty.
example (K : SSet.{u}) : K.skeleton ((-1 : ℤ) + 1).toNat = ⊥ := by simp
example (K : SSet.{u}) : K.skeleton (-1 : ℤ).toNat = ⊥ := by simp

-- In a `(−1)`-category any two maps are equal, as no simplex has dimension at most `-1`.
example {C : SSet.{u}} (h : IsNCategory (-1) C) {K : SSet.{u}} (f f' : K ⟶ C) : f = f' :=
  h.hom_ext_of_le fun d hd ↦ absurd hd (by omega)

/-! ### Corollary 2.3.4.8 -/

-- Functor simplicial sets into nerves of categories and of partial orders.
example (E : Type u) [SmallCategory E] (X : SSet.{u}) :
    IsNCategory 1 (functorSimplicialSet X (nerve E)) :=
  isNCategory_functorSimplicialSet (isNCategory_one_nerve E) X
example (X : SSet.{0}) : IsNCategory 0 (functorSimplicialSet X (nerve (Fin 3))) :=
  isNCategory_functorSimplicialSet (isNCategory_zero_nerve _) X

-- Iterated, as the statement holds for every `n`.
example {C : SSet.{u}} (h : IsNCategory 2 C) (X Y : SSet.{u}) :
    IsNCategory 2 (functorSimplicialSet X (functorSimplicialSet Y C)) :=
  isNCategory_functorSimplicialSet (isNCategory_functorSimplicialSet h Y) X

/-! ### Proposition 2.3.4.9 -/

-- The converse direction recovers that nerves are `1`-categories from unique inner horn fillers.
example (E : Type u) [SmallCategory E] : IsNCategory 1 (nerve E) :=
  (isNCategory_iff_existsUnique_innerHornFiller le_rfl).2 fun _ _ _ h₀ hₙ f₀ ↦
    strictSegal_existsUnique_innerHornFiller (Nerve.strictSegal E) h₀ hₙ f₀

-- In a `2`-category inner horns of dimension `3` have unique fillers.
example {C : SSet.{u}} (h : IsNCategory 2 C) (f₀ : (Λ[3, 1] : SSet.{u}) ⟶ C) :
    ∃! f : Δ[3] ⟶ C, Λ[3, 1].ι ≫ f = f₀ :=
  have := h.quasicategory
  (isNCategory_iff_existsUnique_innerHornFiller (by norm_num)).1 h 3 (by norm_num) 1
    (by decide) (by decide) f₀

-- Maps into an ∞-category agreeing on an inner horn are homotopic relative to it.
example {C : SSet.{u}} [C.Quasicategory] {f f' : Δ[2] ⟶ C} (h : Λ[2, 1].ι ≫ f = Λ[2, 1].ι ≫ f') :
    IsHomotopicRelOver (terminal.from C) Λ[2, 1].ι (Λ[2, 1].ι ≫ f) (f ≫ terminal.from C) f f' :=
  isHomotopicRelOver_of_innerAnodyne _ (innerAnodyneExtensions.horn_ι (by decide) (by decide))
    (fun _ ↦ by simp) h

/-! ### Corollary 2.3.4.10 -/

-- Overcategories of diagrams in nerves of categories and of partial orders.
example (E : Type u) [SmallCategory E] {K : SSet.{u}} (p : K ⟶ nerve E) :
    IsNCategory 1 (simplicialOvercategory p) :=
  isNCategory_simplicialOvercategory (isNCategory_one_nerve E) p
example {K : SSet.{0}} (p : K ⟶ nerve (Fin 3)) : IsNCategory 0 (simplicialOvercategory p) :=
  isNCategory_simplicialOvercategory (isNCategory_zero_nerve _) p

-- The overcategory of a `(−2)`-category is again isomorphic to `Δ⁰`.
example {K : SSet.{u}} (p : K ⟶ Δ[0]) : Nonempty (simplicialOvercategory p ≅ Δ[0]) :=
  isNCategory_neg_two_iff.1 (isNCategory_simplicialOvercategory (isNCategory_stdSimplex_zero _) p)

end
end NCategoryCharacterizationsTests
