module

public import HigherToposTheory.Chapter6.GroupoidObjectsLocality
public import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
public import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Strong reflectivity of groupoid objects (HTT Proposition 6.1.2.9)

[HTT Proposition 6.1.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=559) (April 9,
2017, printed p. 541, §6.1.2): for a presentable ∞-category `C`, the full subcategory
`Gpd(C) ⊆ Fun(N(Δ)ᵒᵖ, C)` of groupoid objects is strongly reflective.

* `hasAccessibleSmallSetLocalizations_of_isPresentable`: HTT Proposition 5.5.4.15
  (`exists_smallSetLocalization`) discharges every clause of the interface
  `HasAccessibleSmallSetLocalizations` on a presentable quasicategory.
* `isStronglyReflectiveSubcategory_groupoidObjectProperty` (**HTT Proposition 6.1.2.9**): for
  presentable `C`, `groupoidObjectProperty C` is strongly reflective in
  `simplicialObjectCategory C` (`IsStronglyReflectiveSubcategory`).
* `groupoidObjects_stronglyReflective_of_isPresentable`: the same, with the full package of
  `groupoidObjects_stronglyReflective_of_smallSetLocalization` (coherent unit in the strongly
  saturated closure of a small set `W`, accessible inclusion, small colimits).
* `isPresentableQuasicategory_simplicialObjectCategory_spaces` and
  `isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces`: for `C = 𝒮` the presentability
  hypothesis is discharged, since `Fun(N(Δ)ᵒᵖ, 𝒮)` is isomorphic to `printedPresheaves N(Δ)`
  (HTT Example 5.5.1.8 / Proposition 5.5.1.1).

The printed proof uses that `Fun(N(Δ)ᵒᵖ, C)` is presentable (HTT Proposition 5.5.3.6), which is
not on `main`. It enters the general statements as the single explicit hypothesis
`hFun : IsPresentableQuasicategory (simplicialObjectCategory C)`, which states exactly the
presentability of `Fun(N(Δ)ᵒᵖ, C)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences HigherToposTheory.SmallSetLocality
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

universe u w a

namespace HigherToposTheory

noncomputable section

/-- **HTT Proposition 5.5.4.15 discharges `HasAccessibleSmallSetLocalizations`.** On a presentable
quasicategory `B`, for every small set `S` of edges, the `S`-local objects form a reflective,
presentable full subcategory with an accessible inclusion, a coherent unit in the strongly
saturated closure of `S`, and the closure equals both the `S`-local equivalences and the edges
inverted by the reflector. -/
theorem hasAccessibleSmallSetLocalizations_of_isPresentable {B : SSet.{max (w + 1) a}}
    [B.Quasicategory] (hB : IsPresentableQuasicategory.{w, max (w + 1) a} B) :
    HasAccessibleSmallSetLocalizations.{max (w + 1) a, w} B := by
  intro S hS
  let : Small.{w} S := hS
  obtain ⟨-, hD, L, hL, hη, κ, hκ, hEqv⟩ := exists_smallSetLocalization (S := S) hB
  exact ⟨L, hL, hD, hη, ⟨κ, hκ⟩, hEqv⟩

/-- **HTT Proposition 6.1.2.9.** Let `C` be a presentable quasicategory. Then the groupoid objects
form a strongly reflective subcategory of `simplicialObjectCategory C = Fun(N(Δ)ᵒᵖ, C)`.

The hypothesis `hFun`, the presentability of `Fun(N(Δ)ᵒᵖ, C)`, is HTT Proposition 5.5.3.6, which
is not on `main`; it is discharged for `C = 𝒮` in
`isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces`. -/
theorem isStronglyReflectiveSubcategory_groupoidObjectProperty {C : SSet.{max (w + 1) a}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    IsStronglyReflectiveSubcategory.{w, max (w + 1) a} (groupoidObjectProperty C) := by
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨-, κ, hκ⟩ := hC.1
  obtain ⟨W, hW, hProp, -⟩ := exists_small_local_set_groupoidObjects_of_isKappaAccessible hκ hC.2
  exact isStronglyReflectiveSubcategory_of_eq_localObjects hFun hW hProp

/-- **HTT Proposition 6.1.2.9, full package.** For presentable `C` (with `Fun(N(Δ)ᵒᵖ, C)`
presentable, HTT Proposition 5.5.3.6), `groupoidObjects C ⊆ simplicialObjectCategory C` is
reflective with a left adjoint `L`, presentable, admits small colimits, and is the `W`-local
subcategory for a small set `W` of edges. The unit of `L` lies in the strongly saturated closure
of `W`, the inclusion is accessible, and that closure is both the class of `W`-local
equivalences and the class of edges inverted by `L`. This is
`groupoidObjects_stronglyReflective_of_smallSetLocalization` with its 5.5.4.15 hypothesis
discharged by `hasAccessibleSmallSetLocalizations_of_isPresentable`. -/
theorem groupoidObjects_stronglyReflective_of_isPresentable {C : SSet.{max (w + 1) a}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max (w + 1) a} C)
    (hFun : IsPresentableQuasicategory.{w, max (w + 1) a} (simplicialObjectCategory C)) :
    letI : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsReflectiveSubcategory (groupoidObjectProperty C) ∧
    IsPresentableQuasicategory.{w, max (w + 1) a} (groupoidObjects C : SSet.{max (w + 1) a}) ∧
    PresheafAmbient.AdmitsSmallColimits.{w, max (w + 1) a}
      (groupoidObjects C : SSet.{max (w + 1) a}) ∧
    ∃ (W : Set ((Δ[1] : SSet.{max (w + 1) a}) ⟶ simplicialObjectCategory C)),
      Small.{w} W ∧
      groupoidObjectProperty C =
        (fun X ↦ LocalEquivalences.IsLocal W (SSet.HomotopyCategory.objEquiv X)) ∧
      ∃ (L : simplicialObjectCategory C ⟶ (groupoidObjects C : SSet.{max (w + 1) a})),
        IsQuasicategoryLeftAdjoint L (groupoidObjects C).ι ∧
        (∃ η : AdjunctionUnitTransformation L (groupoidObjects C).ι,
          η.IsUnit ∧ ∀ x : (simplicialObjectCategory C) _⦋0⦌,
            SSet.yonedaEquiv.symm (η.component x).edge ∈
              stronglySaturatedClosure.{max (w + 1) a, w} W) ∧
        (∃ κ : Cardinal.{w},
          IsSmallKappaContinuous.{max (w + 1) a, w, w} (groupoidObjects C).ι κ) ∧
        ∀ f : (Δ[1] : SSet.{max (w + 1) a}) ⟶ simplicialObjectCategory C,
          (IsLocalEquivalence W f ↔ f ∈ stronglySaturatedClosure.{max (w + 1) a, w} W) ∧
            (f ∈ stronglySaturatedClosure.{max (w + 1) a, w} W ↔
              IsEquivalenceEdge (f ≫ L)) := by
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨-, κ, hκ⟩ := hC.1
  exact groupoidObjects_stronglyReflective_of_smallSetLocalization hC.2
    (HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory hκ)
    (hasAccessibleSmallSetLocalizations_of_isPresentable hFun)

/-! ### The case `C = 𝒮` -/

/-- Lifting the nerve of `Δ` one universe up gives the nerve of `Δ` in the next universe. -/
def simplexCategoryNerveULiftIso :
    (SSet.uliftFunctor.{u + 1, u}).obj simplexCategoryNerve.{u} ≅ simplexCategoryNerve.{u + 1} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ c.down ⋙ AsSmall.down ⋙ AsSmall.up
      invFun := fun c ↦ ULift.up (c ⋙ AsSmall.down ⋙ AsSmall.up)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- `Fun(N(Δ)ᵒᵖ, 𝒮)` is the quasicategory of presheaves of spaces on `N(Δ)`. -/
def simplicialObjectCategorySpacesIso :
    simplicialObjectCategory spaces.{u} ≅ printedPresheaves simplexCategoryNerve.{u} :=
  (internalHom.mapIso (opFunctor.mapIso simplexCategoryNerveULiftIso.{u}).op).app spaces.{u}

/-- **`Fun(N(Δ)ᵒᵖ, 𝒮)` is presentable** (the case `C = 𝒮` of HTT Proposition 5.5.3.6, via HTT
Example 5.5.1.8). -/
theorem isPresentableQuasicategory_simplicialObjectCategory_spaces :
    IsPresentableQuasicategory.{u, u + 1} (simplicialObjectCategory spaces.{u}) := by
  let : (simplicialObjectCategory spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves simplexCategoryNerve.{u}).Quasicategory := quasicategory_ihom _ _
  exact IsPresentableQuasicategory.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso simplicialObjectCategorySpacesIso.inv)
    (isPresentableQuasicategory_printedPresheaves simplexCategoryNerve.{u})

/-- **HTT Proposition 6.1.2.9 for `C = 𝒮`.** The groupoid objects form a strongly reflective
subcategory of `Fun(N(Δ)ᵒᵖ, 𝒮)`, with no further hypothesis. -/
theorem isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces :
    IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidObjectProperty spaces.{u}) :=
  isStronglyReflectiveSubcategory_groupoidObjectProperty.{u, u + 1}
    isPresentableQuasicategory_spaces isPresentableQuasicategory_simplicialObjectCategory_spaces

end

end HigherToposTheory
