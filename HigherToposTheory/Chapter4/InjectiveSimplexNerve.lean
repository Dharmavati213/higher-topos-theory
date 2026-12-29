module

public import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# The injective simplex category and its nonsingular nerve

In [HTT Variant 4.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273),
the simplices of a simplicial set and the injective maps over it form a wide subcategory
of the category of simplices. Its projection to the simplex category factors through the
semisimplex category. An injective map in equal dimensions identifies its source and target
simplices and is their identity after transport. Thus a nondegenerate chain has distinct
vertex dimensions. Its nerve and the nerve of its opposite are nonsingular, as needed
when restricting to nondegenerate faces in step (5) of the Variant.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The maps of simplices whose corresponding ordinal maps are injective. -/
abbrev injectiveSimplexMaps (K : SSet.{u}) : MorphismProperty (CategoryOfSimplices K) :=
  (MorphismProperty.monomorphisms SimplexCategory).inverseImage
    (CategoryOfSimplices.toComma K ⋙ CostructuredArrow.proj stdSimplex K)

/-- The wide subcategory of the category of simplices consisting of injective simplex maps. -/
abbrev InjectiveSimplexCategory (K : SSet.{u}) := WideSubcategory (injectiveSimplexMaps K)

namespace InjectiveSimplexCategory

variable {K : SSet.{u}}

/-- The dimension of the underlying simplex. -/
abbrev dim (X : InjectiveSimplexCategory K) : ℕ := X.obj.dim

/-- The underlying ordinal map in the simplex category. -/
abbrev ordinalMap {X Y : InjectiveSimplexCategory K} (f : X ⟶ Y) :
    ⦋X.dim⦌ ⟶ ⦋Y.dim⦌ :=
  ((CategoryOfSimplices.toComma K).map f.hom).left

/-- The underlying injective ordinal map in the semisimplex category. -/
abbrev semiSimplexMap {X Y : InjectiveSimplexCategory K} (f : X ⟶ Y) :
    ⦋X.dim⦌ₛ ⟶ ⦋Y.dim⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋X.dim⦌ₛ ⦋Y.dim⦌ₛ (ordinalMap f) f.property

/-- The semisimplex inclusion recovers the underlying ordinal map. -/
theorem semiSimplexMap_projection {X Y : InjectiveSimplexCategory K} (f : X ⟶ Y) :
    SemiSimplexCategory.toSimplexCategory.map (semiSimplexMap f) = ordinalMap f :=
  @SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋X.dim⦌ₛ ⦋Y.dim⦌ₛ
    (ordinalMap f) f.property

/-- The projection remembers the ordinal and its injective ordinal maps. -/
@[expose, implicit_reducible]
def toSemiSimplexCategory (K : SSet.{u}) : InjectiveSimplexCategory K ⥤ SemiSimplexCategory where
  obj X := ⦋X.dim⦌ₛ
  map f := semiSimplexMap f
  map_id X := SemiSimplexCategory.toSimplexCategory.map_injective <|
    (semiSimplexMap_projection (𝟙 X)).trans <|
      ((CategoryOfSimplices.toComma K ⋙ CostructuredArrow.proj stdSimplex K).map_id X.obj).trans
        (SemiSimplexCategory.toSimplexCategory.map_id ⦋X.dim⦌ₛ).symm
  map_comp f g := SemiSimplexCategory.toSimplexCategory.map_injective <|
    (semiSimplexMap_projection (f ≫ g)).trans <|
      ((CategoryOfSimplices.toComma K ⋙ CostructuredArrow.proj stdSimplex K).map_comp
        f.hom g.hom).trans <|
        (congrArg₂ (· ≫ ·) (semiSimplexMap_projection f).symm
          (semiSimplexMap_projection g).symm).trans
            (SemiSimplexCategory.toSimplexCategory.map_comp (semiSimplexMap f) (semiSimplexMap g)).symm

/-- The projection of a face map recovers its actual ordinal map. -/
@[simp]
theorem toSimplexCategory_map {X Y : InjectiveSimplexCategory K} (f : X ⟶ Y) :
    SemiSimplexCategory.toSimplexCategory.map ((toSemiSimplexCategory K).map f) =
      ((CategoryOfSimplices.toComma K).map f.hom).left :=
  semiSimplexMap_projection f

/-- Projection to the semisimplex category factors the existing simplex-category projection. -/
theorem toSemiSimplexCategory_comp (K : SSet.{u}) :
    toSemiSimplexCategory K ⋙ SemiSimplexCategory.toSimplexCategory =
      wideSubcategoryInclusion (injectiveSimplexMaps K) ⋙ CategoryOfSimplices.toComma K ⋙
        CostructuredArrow.proj stdSimplex K :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ by
    change SemiSimplexCategory.toSimplexCategory.map ((toSemiSimplexCategory K).map f) =
      eqToHom (rfl : ⦋X.dim⦌ = _) ≫ ((CategoryOfSimplices.toComma K).map f.hom).left ≫
        eqToHom (rfl : ⦋Y.dim⦌ = _)
    rw [toSimplexCategory_map, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp])

/-- An injective simplex map can only increase dimension. -/
theorem dim_le {X Y : InjectiveSimplexCategory K} (f : X ⟶ Y) : X.dim ≤ Y.dim := by
  have : Mono (ordinalMap f) := f.property
  exact SimplexCategory.le_of_mono (ordinalMap f)

/-- In equal dimensions an injective simplex map is an identity after identifying the
source and target simplices. -/
theorem eqToHom_of_dim_eq {X Y : InjectiveSimplexCategory K} (f : X ⟶ Y) (h : X.dim = Y.dim) :
    ∃ e : X = Y, f = eqToHom e := by
  obtain ⟨⟨m, x⟩⟩ := X
  obtain ⟨⟨n, y⟩⟩ := Y
  change m = n at h
  subst n
  have : Mono ((CategoryOfSimplices.toComma K).map f.hom).left := f.property
  have h₁ := SimplexCategory.eq_id_of_mono ((CategoryOfSimplices.toComma K).map f.hom).left
  have h₂ : f.hom.hom.left = 𝟙 (Δ[m] : SSet.{u}) := by
    rw [← CategoryOfSimplices.stdSimplex_map_toComma_map_left f.hom, h₁]
    exact stdSimplex.{u}.map_id ⦋m⦌
  have h₃ : y = x := by
    have hw := CategoryOfSimplices.w f.hom
    change f.hom.hom.left ≫ y = x at hw
    rw [h₂] at hw
    exact (Category.id_comp y).symm.trans hw
  subst y
  refine ⟨rfl, WideSubcategory.hom_ext _ (CategoryOfSimplices.hom_ext ?_)⟩
  exact h₂

private theorem strictMono_rank_of_nonDegenerate {C : Type*} [Category C] {R : Type*}
    [PartialOrder R] (rank : C → R)
    (rank_le : ∀ {X Y : C}, (X ⟶ Y) → rank X ≤ rank Y)
    (rank_eq : ∀ {X Y : C} (f : X ⟶ Y), rank X = rank Y → ∃ h : X = Y, f = eqToHom h)
    {n : ℕ} (c : (nerve C) _⦋n⦌) (hc : c ∈ (nerve C).nonDegenerate n) :
    StrictMono (rank ∘ c.obj) := by
  change ComposableArrows C n at c
  obtain _ | n := n
  · change StrictMono (fun i : Fin 1 ↦ rank (c.obj i))
    exact Subsingleton.strictMono _
  rw [Fin.strictMono_iff_lt_succ]
  intro (i : Fin (n + 1))
  have e := rank_le (c.map (homOfLE i.castSucc_le_succ))
  refine lt_of_le_of_ne e ?_
  intro hrank
  apply ((SSet.mem_degenerate_iff_notMem_nonDegenerate (nerve C) c).mp ?_) hc
  rw [SSet.degenerate_eq_iUnion_range_σ]
  refine Set.mem_iUnion.mpr ⟨i, (nerve C).δ i.castSucc c, ?_⟩
  let d : ComposableArrows C (n + 1) := (nerve C).σ i ((nerve C).δ i.castSucc c)
  let p (j : Fin (n + 2)) := i.castSucc.succAbove (i.predAbove j)
  have hp₀ : p i.castSucc = i.succ := by
    dsimp [p]
    rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
  have hp₁ (j) (h : j ≠ i.castSucc) : p j = j := Fin.succAbove_predAbove h
  have hp (j) : j ≤ p j := by
    by_cases h : j = i.castSucc
    · subst j
      rw [hp₀]
      exact i.castSucc_le_succ
    · rw [hp₁ j h]
  have hp_rank (j) : rank (c.obj j) = rank (c.obj (p j)) := by
    by_cases h : j = i.castSucc
    · subst j
      rwa [hp₀]
    · rw [hp₁ j h]
  -- The map to the collapsed chain moves only vertex `i.castSucc`.
  let τ : c ⟶ d := {
    app j := c.map (homOfLE (hp j))
    naturality a b f := by
      let pf : p a ⟶ p b :=
        (SimplexCategory.toCat.map (SimplexCategory.δ i.castSucc)).toFunctor.map
          ((SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor.map f)
      exact (c.map_comp f (homOfLE (hp b))).symm.trans
        ((congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp (homOfLE (hp a)) pf)) }
  choose hobj happ using fun j ↦ rank_eq (τ.app j) (hp_rank j)
  symm
  refine CategoryTheory.Functor.ext hobj (fun a b f ↦ ?_)
  rw [← cancel_mono (eqToHom (hobj b)), Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, ← happ a, ← happ b]
  exact τ.naturality f

private theorem nerve_nonsingular_of_rank {C : Type*} [Category C] {R : Type*}
    [PartialOrder R] (rank : C → R)
    (rank_le : ∀ {X Y : C}, (X ⟶ Y) → rank X ≤ rank Y)
    (rank_eq : ∀ {X Y : C} (f : X ⟶ Y), rank X = rank Y → ∃ h : X = Y, f = eqToHom h) :
    (nerve C).Nonsingular where
  mono := by
    intro n ⟨c, hc⟩
    have hinj := (strictMono_rank_of_nonDegenerate rank rank_le rank_eq c hc).injective
    simp only [NatTrans.mono_iff_mono_app, mono_iff_injective]
    intro ⟨⟨m⟩⟩ i j hij
    ext l : 1
    exact hinj (congrArg rank (Functor.congr_obj hij l))

/-- The vertices of a nondegenerate chain have strictly increasing dimensions. -/
theorem strictMono_dim_of_nonDegenerate {n : ℕ} (c : (nerve (InjectiveSimplexCategory K)) _⦋n⦌)
    (hc : c ∈ (nerve (InjectiveSimplexCategory K)).nonDegenerate n) :
    StrictMono (dim ∘ c.obj) :=
  strictMono_rank_of_nonDegenerate dim (fun f ↦ dim_le f) (fun f ↦ eqToHom_of_dim_eq f) c hc

instance : (nerve (InjectiveSimplexCategory K)).Nonsingular :=
  nerve_nonsingular_of_rank dim (fun f ↦ dim_le f) (fun f ↦ eqToHom_of_dim_eq f)

instance : (nerve (InjectiveSimplexCategory K)ᵒᵖ).Nonsingular :=
  nerve_nonsingular_of_rank (R := ℕᵒᵈ)
    (fun X : (InjectiveSimplexCategory K)ᵒᵖ ↦ OrderDual.toDual X.unop.dim)
    (fun f ↦ dim_le f.unop) (fun f h ↦ by
      obtain ⟨e, he⟩ := eqToHom_of_dim_eq f.unop h.symm
      exact ⟨congrArg op e.symm, (congrArg Quiver.Hom.op he).trans (eqToHom_op e)⟩)

/-- The simplicial opposite model of the injective simplex nerve is also nonsingular. -/
instance : ((nerve (InjectiveSimplexCategory K)).op).Nonsingular :=
  Nonsingular.of_iso (nerveOpIso (InjectiveSimplexCategory K))

end InjectiveSimplexCategory

end

end HigherToposTheory
