import HigherToposTheory

/-!
Witnesses for HTT Proposition 2.3.1.5, Proposition 2.3.2.1 and Corollaries
2.3.2.2, 2.3.2.4 and 2.3.2.5. Run with
`lake env lean -DwarningAsError=true tests/InnerFibrationsJoyal.lean`
after building the Book.

* Every map from a quasicategory into a nerve or into `Δ¹` is an inner
  fibration. This recovers the earlier theorem for nerves of functors.
* The middle horn `Λ²₁` is not a quasicategory. So no map from it into any
  nerve or into `Δ¹` is an inner fibration, and its restriction map
  `Fun(Δ², Λ²₁) ⟶ Fun(Λ²₁, Λ²₁)` is not a trivial Kan fibration.
* The restriction map of Corollary 2.3.2.2 for a nerve is a trivial Kan
  fibration, and Corollary 2.3.2.5 applies to the nerve of a functor.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace InnerFibrationsJoyalTests

/-! ### Proposition 2.3.1.5 -/

-- The identity of a nerve.
example (C : Type u) [Category.{u} C] : InnerFibration (𝟙 (nerve C)) :=
  (innerFibration_nerve_iff_quasicategory _).2 inferInstance

-- The nerve of a functor, recovering `innerFibration_nerveMap`.
example {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    InnerFibration (nerveMap F) :=
  (innerFibration_nerve_iff_quasicategory _).2 inferInstance

-- Any map from a function complex of a nerve into a nerve.
example (K : SSet.{u}) (C D : Type u) [Category.{u} C] [Category.{u} D]
    (p : (ihom K).obj (nerve C) ⟶ nerve D) : InnerFibration p :=
  (innerFibration_nerve_iff_quasicategory p).2 (quasicategory_ihom _ _)

/-- The middle horn of `Δ²` is not a quasicategory: a filler of its identity
would make the horn inclusion a split epimorphism, but the top simplex of
`Δ²` does not lie in the horn. -/
theorem middleHorn_not_quasicategory : ¬ Quasicategory (Λ[2, 1] : SSet.{u}) := by
  intro _
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (𝟙 (Λ[2, 1] : SSet.{u}))
  have split : g ≫ Λ[2, 1].ι = 𝟙 _ :=
    (existsUnique_innerHornFiller_of_iso_nerve (stdSimplex.isoNerve.{u} 2) (n := 2) (i := 1)
      (by decide) (by decide) Λ[2, 1].ι).unique
      (by rw [← Category.assoc, ← hg, Category.id_comp]) (Category.comp_id _)
  have mem : yonedaEquiv (𝟙 (Δ[2] : SSet.{u})) ∈ (horn.{u} 2 1).obj (op ⦋2⦌) := by
    rw [← split, yonedaEquiv_comp]
    exact (yonedaEquiv g).property
  obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range _ _).1 mem
  exact hj ⟨j, rfl⟩

example (C : Type u) [Category.{u} C] (p : (Λ[2, 1] : SSet.{u}) ⟶ nerve C) :
    ¬ InnerFibration p :=
  fun h => middleHorn_not_quasicategory ((innerFibration_nerve_iff_quasicategory p).1 h)

-- Maps into `Δ[1]`, which Mathlib's `stdSimplex.isoNerve` identifies with a nerve.
example (C : Type u) [Category.{u} C] (p : nerve C ⟶ Δ[1]) : InnerFibration p :=
  (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) p).2 inferInstance

example (p : (Λ[2, 1] : SSet.{u}) ⟶ Δ[1]) : ¬ InnerFibration p := fun h =>
  middleHorn_not_quasicategory
    ((innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) p).1 h)

/-! ### Proposition 2.3.2.1 -/

-- An inner horn is a retract of the relative inner prism on it.
noncomputable example : RetractArrow Λ[3, 2].ι ((horn.{u} 3 2).unionProd (horn.{u} 2 1)).ι :=
  innerHornPrismRetract (by decide) (by decide)

-- The inner prisms belong to the relative family.
example (m : ℕ) : relativeInnerPrismInclusions.{u} (innerPrism m).ι :=
  ⟨(⟨Δ[m], boundary m⟩ : Σ X : SSet.{u}, X.Subcomplex)⟩

-- The inner prisms generate an inner horn.
example : (transfiniteCompositions.{u}
    (coproducts.{u} innerPrismInclusions.{u}).pushouts).retracts (horn.{u} 3 1).ι := by
  rw [← innerAnodyneExtensions_eq_saturation_innerPrismInclusions]
  exact innerAnodyneExtensions.horn_ι (by decide) (by decide)

-- The three families have the same right orthogonal.
example : innerHornInclusions.{u}.rlp = innerPrismInclusions.{u}.rlp :=
  innerFibrations_eq_rlp_innerPrismInclusions

example : innerPrismInclusions.{u}.rlp = relativeInnerPrismInclusions.{u}.rlp :=
  innerFibrations_eq_rlp_innerPrismInclusions.symm.trans
    innerFibrations_eq_rlp_relativeInnerPrismInclusions

/-! ### Corollary 2.3.2.2 -/

-- The nerve of a category.
example (C : Type u) [Category.{u} C] :
    trivialKanFibrations ((MonoidalClosed.pre (horn.{u} 2 1).ι).app (nerve C)) :=
  (quasicategory_iff_trivialKanFibrations_pre_horn _).1 inferInstance

-- The middle horn itself.
example : ¬ trivialKanFibrations ((MonoidalClosed.pre (horn.{u} 2 1).ι).app Λ[2, 1]) :=
  fun h => middleHorn_not_quasicategory ((quasicategory_iff_trivialKanFibrations_pre_horn _).2 h)

/-! ### Corollary 2.3.2.4 -/

example : innerAnodyneExtensions.{u} (Arrow.mk Λ[2, 1].ι □ Arrow.mk ∂Δ[1].ι).hom :=
  innerAnodyneExtensions_pushoutProduct (innerAnodyneExtensions.horn_ι (by decide) (by decide)) _

/-! ### Corollary 2.3.2.5 -/

section

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)

example : InnerFibration ((op (Arrow.mk ∂Δ[1].ι)) ⋔ Arrow.mk (nerveMap F)).hom :=
  have := innerFibration_nerveMap F
  innerFibration_pullbackHom _ _

example : trivialKanFibrations ((op (Arrow.mk Λ[2, 1].ι)) ⋔ Arrow.mk (nerveMap F)).hom :=
  have := innerFibration_nerveMap F
  trivialKanFibrations_pullbackHom_of_innerAnodyne
    (innerAnodyneExtensions.horn_ι (by decide) (by decide)) _

example : Quasicategory ((ihom Δ[1]).obj (nerve C)) :=
  quasicategory_ihom _ _

end

end InnerFibrationsJoyalTests
