import HigherToposTheory

/-!
Root-import regressions for the dual of HTT Corollary 1.2.12.5 (Remark 1.2.12.6,
`HigherToposTheory.Chapter4.InitialObjectDuality`). Run with
`lake env lean -DwarningAsError=true tests/InitialObjectDuality.lean` after building the Book.

* **Signatures.** The converse needs a quasicategory. The first assertion and the comparison with
  the simplicial opposite are stated for every simplicial set.
* **Duality on `Δ[1]`.** The vertex `0` of `Δ[1]` is H-initial, so it is H-final in the simplicial
  opposite. The vertex `1` is not H-initial, so it is not H-final there.
* **The quasicategory hypothesis.** The inclusion `Λ[2, 1] ⟶ Δ[2]` is inner anodyne. It carries
  the vertices `0` and `2` of the horn to vertices that are strongly initial, respectively strongly
  final, in `Δ[2]`. So these vertices are H-initial, respectively H-final, in the horn. Neither is
  strongly initial or strongly final there, as no edge runs from `0` to `2`. So the converses of
  Corollary 1.2.12.5 and of its dual fail for a simplicial set that is not an ∞-category.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open scoped Simplicial

universe u

namespace InitialObjectDualityTests
noncomputable section

/-! ### Signatures -/

example {S : SSet.{u}} [S.Quasicategory] (x : S _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ IsInitial S x :=
  SimplicialMap.isHInitial_iff_isInitial x

example {S : SSet.{u}} [S.Quasicategory] {x : S _⦋0⦌} (hx : SimplicialMap.IsHInitial x) :
    IsInitial S x :=
  SimplicialMap.isInitial_of_isHInitial hx

-- The first assertion of the dual needs no quasicategory hypothesis.
example {C : SSet.{u}} {x : C _⦋0⦌} (hx : IsInitial C x) : SimplicialMap.IsHInitial x :=
  SimplicialMap.IsHInitial.of_isInitial hx

example {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ SimplicialMap.IsHFinal (X := X.op) (opObjEquiv.symm x) :=
  SimplicialMap.isHInitial_iff_isHFinal_op x

example {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ ∀ y : X _⦋0⦌, simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
          coherentRealization coherentRealizationObjectsIso x y)) :=
  SimplicialMap.isHInitial_iff_weakEquivalence x

example {C : Type u} [EnrichedCategory SSet.{u} C] (x : C) :
    IsHInitial x ↔ ∀ d : C,
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (x ⟶[SSet.{u}] d)) :=
  isHInitial_iff_weakEquivalence x

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : innerAnodyneExtensions f) (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) ↔ SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions hf x

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : innerAnodyneExtensions f) (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_iff_of_innerAnodyneExtensions hf y

/-! ### Duality on `Δ[1]` -/

example : SimplicialMap.IsHFinal (X := (Δ[1] : SSet.{u}).op)
    (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) :=
  (SimplicialMap.isHInitial_iff_isHFinal_op _).1 isHInitial_stdSimplex_zero

example : ¬ SimplicialMap.IsHFinal (X := (Δ[1] : SSet.{u}).op)
    (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) :=
  fun h ↦ not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_isHFinal_op _).2 h)

/-! ### The quasicategory hypothesis -/

private theorem innerAnodyne_horn_two_one :
    innerAnodyneExtensions (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
  innerAnodyneExtensions.horn_ι (by decide) (by decide)

-- The vertex `2` of the inner horn is H-final but not strongly final.
example : SimplicialMap.IsHFinal (innerHornTwoOneVertex.{u} 2) ∧
    ¬ IsFinal (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 2) :=
  ⟨(SimplicialMap.isHFinal_iff_of_innerAnodyneExtensions innerAnodyne_horn_two_one _).1
    (SimplicialMap.isHFinal_of_isFinal isFinal_stdSimplex_two_two),
    not_isFinal_horn_two_one_two⟩

-- The vertex `0` of `Δ[2]` is H-initial.
private theorem isHInitial_stdSimplex_two_zero :
    SimplicialMap.IsHInitial (stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[2] : SSet.{u}) _⦋0⦌) := by
  have h := SimplicialMap.isHInitial_nerve_of_forall_le.{u} (a := (ULift.up 0 : ULift.{u} (Fin 3)))
    fun b ↦ ULift.up_le.2 (Fin.zero_le b.down)
  have hv : (stdSimplex.isoNerve.{u} 2).hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm (ULift.up 0) := ComposableArrows.ext₀ rfl
  rw [← hv] at h
  exact (SimplicialMap.isHInitial_iff_of_iso (stdSimplex.isoNerve 2) _).1 h

-- The vertex `0` of the inner horn is not strongly initial: no edge runs from `0` to `2`.
private theorem not_isInitial_horn_two_one_zero :
    ¬ IsInitial (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 0) := by
  intro h
  obtain ⟨e, h₁, h₀⟩ := IsFinal.exists_hom h (opObjEquiv.symm (innerHornTwoOneVertex 2))
  let e' : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := opObjEquiv e
  have s₀ : e'.1 0 = 0 := congrArg (fun z : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ z.1 0) h₀
  have s₁ : e'.1 1 = 2 := congrArg (fun z : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ z.1 0) h₁
  obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range e'.1 1).1 e'.2
  fin_cases j
  · exact hr ⟨0, s₀⟩
  · exact hj rfl
  · exact hr ⟨1, s₁⟩

-- The vertex `0` of the inner horn is H-initial but not strongly initial.
example : SimplicialMap.IsHInitial (innerHornTwoOneVertex.{u} 0) ∧
    ¬ IsInitial (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 0) :=
  ⟨(SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions innerAnodyne_horn_two_one _).1
    isHInitial_stdSimplex_two_zero, not_isInitial_horn_two_one_zero⟩

-- So the inner horn is not an ∞-category, matching the hypothesis of the converse.
example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := fun _ ↦
  not_isInitial_horn_two_one_zero (SimplicialMap.isInitial_of_isHInitial
    ((SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions innerAnodyne_horn_two_one _).1
      isHInitial_stdSimplex_two_zero))

end

end InitialObjectDualityTests
