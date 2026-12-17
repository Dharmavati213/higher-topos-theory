import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA

/-!
Examples for HTT Corollary 4.1.3.3 and the comparison of the nerve of
the fiber product category `C ×_D D_{d/}` with the simplicial fiber product.

Every comma category of a right adjoint has an initial object, so its nerve is weakly
contractible and Corollary 4.1.3.3 applies. This is checked on the inclusion of the
top element of `Fin 3` and on the halving map `Fin 4 ⟶ Fin 2`. The inclusion of the
bottom element of `Fin 2` has an empty comma category under `1`, so its nerve is not
cofinal.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace OrdinaryQuillenTheoremATests
noncomputable section

/-! ### The comparison -/

-- The nerve of `C ×_D D_{d/}` is the simplicial fiber product, and the first
-- projection is the nerve of the projection to `C`.
example {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (d : D) :
    nerve (StructuredArrow d F) ≅ pullback (nerveMap F)
      (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve D)) :=
  nerveStructuredArrowIso F d

example {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (d : D) :
    (nerveStructuredArrowIso F d).hom ≫ pullback.fst _ _ = nerveMap (StructuredArrow.proj d F) :=
  nerveStructuredArrowToPullback_fst F d

-- The orientation: a vertex `(c, d ⟶ F c)` of the comma category goes to the vertex of
-- `N(D)_{d/}` given by the arrow `d ⟶ F c`, with `d` at the initial end.
example {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (d : D)
    (X : StructuredArrow d F) :
    (nerveUndercategoryHomEquiv d 0 (yonedaEquiv.symm (ComposableArrows.mk₀ X) ≫
      (nerveStructuredArrowIso F d).hom ≫ pullback.snd _ _)).val = ComposableArrows.mk₁ X.hom := by
  refine (nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd F d _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp)

/-! ### Right adjoints -/

-- A right adjoint between categories that are small relative to `u` has weakly
-- contractible comma categories, so its nerve is cofinal and a weak homotopy
-- equivalence (Corollary 4.1.3.3).
theorem isWeaklyContractible_nerve_structuredArrow_of_adjunction {C D : Type u}
    [Category.{u} C] [Category.{u} D] {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) (d : D) :
    HigherToposTheory.IsWeaklyContractible (nerve (StructuredArrow d G)) :=
  isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint G adj d)

theorem simplicialGeometricWeakEquivalences_nerveMap_of_adjunction {C D : Type u}
    [Category.{u} C] [Category.{u} D] {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) :
    simplicialGeometricWeakEquivalences (nerveMap G) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow G
    (isWeaklyContractible_nerve_structuredArrow_of_adjunction adj)

example {C D : Type u} [Category.{u} C] [Category.{u} D] {L : D ⥤ C} {G : C ⥤ D}
    (adj : L ⊣ G) : IsCofinal (nerveMap G) :=
  (isCofinal_nerveMap_iff G).2 (isWeaklyContractible_nerve_structuredArrow_of_adjunction adj)

-- The initial-object lemma allows objects in a larger universe than the morphisms: the
-- nerve of `Type u`, with initial object `PEmpty`, is weakly contractible.
example : HigherToposTheory.IsWeaklyContractible (nerve (Type u)) :=
  isWeaklyContractible_nerve_of_isInitial Types.isInitialPEmpty

/-! ### The inclusion of a top element -/

/-- The top element `2` of `Fin 3`, with left adjoint the constant map. -/
theorem gc_top : GaloisConnection (fun _ : Fin 3 ↦ (0 : Fin 1)) (fun _ : Fin 1 ↦ (2 : Fin 3)) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

/-- The inclusion of the top element `2` of `Fin 3`. -/
abbrev topInclusion : Fin 1 ⥤ Fin 3 := gc_top.monotone_u.functor

-- Each comma category `Fin 1 ×_{Fin 3} (Fin 3)_{d/}` has the single object `d ≤ 2`.
example (d : Fin 3) : Nonempty (IsInitial (StructuredArrow.mk
    (homOfLE (Fin.le_last d) : d ⟶ topInclusion.obj 0))) :=
  ⟨mkInitialOfLeftAdjoint topInclusion gc_top.adjunction d⟩

example : simplicialGeometricWeakEquivalences (nerveMap topInclusion) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow _
    (isWeaklyContractible_nerve_structuredArrow_of_adjunction gc_top.adjunction)

/-! ### The halving map -/

/-- Halving `Fin 4 ⟶ Fin 2` is right adjoint to doubling. -/
theorem gc_halve : GaloisConnection (fun m : Fin 2 ↦ (⟨2 * m.val, by omega⟩ : Fin 4))
    (fun n : Fin 4 ↦ (⟨n.val / 2, by omega⟩ : Fin 2)) := by
  intro m n
  simp only [Fin.le_def]
  omega

/-- The halving map `Fin 4 ⟶ Fin 2`, which is surjective but not injective. -/
abbrev halve : Fin 4 ⥤ Fin 2 := gc_halve.monotone_u.functor

example : halve.obj 0 = halve.obj 1 ∧ halve.obj 2 = 1 := ⟨rfl, rfl⟩

example : simplicialGeometricWeakEquivalences (nerveMap halve) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow _
    (isWeaklyContractible_nerve_structuredArrow_of_adjunction gc_halve.adjunction)

/-! ### The inclusion of a bottom element -/

/-- A simplicial set without vertices is not weakly contractible. -/
private theorem not_isWeaklyContractible_of_isEmpty {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) :
    ¬ HigherToposTheory.IsWeaklyContractible X := by
  intro hX
  have hb := bijective_mapπ₀_of_localized_isIso
    LeanFormalizations.Quasicategories.toKanHomotopyCategory _
    ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map X).1 hX)
  obtain ⟨a, -⟩ := hb.2 (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
  induction a using π₀.rec with
  | mk x => exact h.false x

/-- The inclusion of the bottom element `0` of `Fin 2`. -/
abbrev bottomInclusion : Fin 1 ⥤ Fin 2 := (show Monotone (fun _ : Fin 1 ↦ (0 : Fin 2)) from
  fun _ _ _ ↦ le_rfl).functor

-- There is no arrow `1 ⟶ 0` in `Fin 2`, so the comma category under `1` is empty.
theorem isEmpty_structuredArrow_bottom : IsEmpty (StructuredArrow (1 : Fin 2) bottomInclusion) :=
  ⟨fun X ↦ absurd (leOfHom X.hom : (1 : Fin 2) ≤ 0) (by decide)⟩

-- Its nerve has no vertices, so `N(bottomInclusion)` is not cofinal.
example : ¬ IsCofinal (nerveMap bottomInclusion) := by
  rw [isCofinal_nerveMap_iff]
  intro h
  refine not_isWeaklyContractible_of_isEmpty ⟨fun x ↦ ?_⟩ (h 1)
  exact isEmpty_structuredArrow_bottom.false (nerveEquiv x)

end
end OrdinaryQuillenTheoremATests

/-!
Examples for HTT Corollary 4.1.3.3.

The chain description of undercategories of nerves takes categories with objects in
`Type v` and morphisms in `Type u`. It applies to the large category `Type u`, whose
nerve lies in universe `u + 1`. Corollary 4.1.3.3 is instantiated in universe `u` on the
inclusion of the top element of `ULift (Fin 3)`.
-/

open CategoryTheory Limits HigherToposTheory

namespace OrdinaryQuillenTheoremAImportTests
noncomputable section

/-! ### Undercategories of nerves of large categories -/

-- An `n`-simplex of the undercategory of `N(Type u)` at `PUnit` is a chain of `n + 1`
-- functions starting at `PUnit`.
example (n : ℕ) :
    ((Δ[n] : SSet.{u + 1}) ⟶ simplicialUndercategory
      (SSet.const (nerveVertex (PUnit : Type u)) : Δ[0] ⟶ nerve (Type u))) ≃
      { F : ComposableArrows (Type u) (n + 1) // F.obj 0 = PUnit } :=
  nerveUndercategoryHomEquiv _ n

-- The empty type is initial, so the undercategory projection at it is an isomorphism.
example : IsIso (simplicialUndercategoryProjection
    (SSet.const (nerveVertex (PEmpty : Type u)) : Δ[0] ⟶ nerve (Type u))) :=
  isIso_simplicialUndercategoryProjection_nerve_of_isInitial Types.isInitialPEmpty

/-! ### Corollary 4.1.3.3 in universe `u` -/

/-- The top element of `ULift (Fin 3)`, with left adjoint the constant map. -/
theorem gc_top : GaloisConnection (fun _ : ULift.{u} (Fin 3) ↦ (⟨0⟩ : ULift.{u} (Fin 1)))
    (fun _ : ULift.{u} (Fin 1) ↦ (⟨2⟩ : ULift.{u} (Fin 3))) := by
  rintro ⟨a⟩ ⟨b⟩
  change (0 : Fin 1) ≤ b ↔ a ≤ 2
  fin_cases a <;> fin_cases b <;> decide

/-- The inclusion of the top element of `ULift (Fin 3)`, a functor between categories
with objects and morphisms in `Type u`. -/
abbrev topInclusion : ULift.{u} (Fin 1) ⥤ ULift.{u} (Fin 3) := gc_top.monotone_u.functor

theorem isWeaklyContractible_nerve_structuredArrow (d : ULift.{u} (Fin 3)) :
    HigherToposTheory.IsWeaklyContractible (nerve (StructuredArrow d topInclusion.{u})) :=
  isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint _ gc_top.adjunction d)

example : simplicialGeometricWeakEquivalences (nerveMap topInclusion.{u}) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow _
    isWeaklyContractible_nerve_structuredArrow

example : IsCofinal (nerveMap topInclusion.{u}) :=
  (isCofinal_nerveMap_iff _).2 isWeaklyContractible_nerve_structuredArrow

-- The hypothesis of the simplicial form, obtained through the comparison.
example (d : ULift.{u} (Fin 3)) : HigherToposTheory.IsWeaklyContractible
    (pullback (nerveMap topInclusion.{u})
      (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve _))) :=
  (isWeaklyContractible_iff_of_iso (nerveStructuredArrowIso _ d)).1
    (isWeaklyContractible_nerve_structuredArrow d)

end
end OrdinaryQuillenTheoremAImportTests
