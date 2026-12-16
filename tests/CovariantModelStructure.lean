import HigherToposTheory
import LeanFormalizations.Quasicategories.StraighteningFactor

/-!
Witnesses for HTT Definition 2.1.4.2, Remark 2.1.4.3, Example 2.1.4.4,
Definition 2.1.4.5 and Lemma 2.1.4.6. Run with
`lake env lean -DwarningAsError=true tests/CovariantModelStructure.lean`
after building the Book.

* The horn inclusion `Λ[2, 0] ⊆ Δ[2]` over `Δ[2]` and over `Δ[0]` is a covariant
  equivalence by Lemma 2.1.4.6, both in the printed sense (`covariantHEquivalences`, with
  the categorical equivalences of Definition 1.1.5.14) and with the shared test. It is not an
  isomorphism over either base, since the nondegenerate 2-simplex misses the horn.
* The printed covariant equivalences contain the identities and are closed under
  composition, by the closure properties of Definition 1.1.5.14 on the maps of left cones.
* For `𝟙 : Δ[0] ⟶ Δ[0]` the left cone has two vertices: the point of `S` and
  the cone point.
* The relocated right cone is still the cone used by the straightening
  comparison.
-/

open CategoryTheory Limits MorphismProperty Opposite
open HigherToposTheory
open scoped Simplicial

universe u

namespace CovariantModelStructureTests

noncomputable section

/-! ### Remark 2.1.4.3 -/

example {X S : SSet.{u}} (f : X ⟶ S) : Mono (simplicialRelativeLeftConeBase f) :=
  inferInstance

example {X S : SSet.{u}} (f : X ⟶ S) :
    ∃! v : (simplicialRelativeLeftCone f) _⦋0⦌,
      v ∉ Set.range ((simplicialRelativeLeftConeBase f).app (op ⦋0⦌)) :=
  existsUnique_notMem_range_simplicialRelativeLeftConeBase f

/-- Over a point the left cone of the identity has a vertex from the base and the
cone point, and they differ. -/
theorem base_ne_apex :
    (simplicialRelativeLeftConeBase (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) ≠
      simplicialRelativeLeftConeApex (𝟙 (Δ[0] : SSet.{u})) :=
  fun h ↦ simplicialRelativeLeftConeApex_notMem_range _ ⟨_, h⟩

/-- Over a point every vertex of the left cone of the identity is the base vertex
or the cone point. -/
theorem eq_base_or_eq_apex (v : (simplicialRelativeLeftCone (𝟙 (Δ[0] : SSet.{u}))) _⦋0⦌) :
    v = (simplicialRelativeLeftConeBase (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) ∨
      v = simplicialRelativeLeftConeApex (𝟙 (Δ[0] : SSet.{u})) := by
  by_cases hv : v ∈ Set.range
      ((simplicialRelativeLeftConeBase (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌))
  · obtain ⟨s, rfl⟩ := hv
    exact Or.inl (congrArg _
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  · exact Or.inr (eq_simplicialRelativeLeftConeApex_of_notMem_range _ hv)

/-! ### Example 2.1.4.4 -/

example (S : SSet.{u}) : simplicialRelativeLeftCone (𝟙 S) ≅ simplicialLeftCone S :=
  simplicialRelativeLeftConeIdIso S

example (S : SSet.{u}) : simplicialRelativeRightCone (𝟙 S) ≅ simplicialRightCone S :=
  simplicialRelativeRightConeIdIso S

-- The identification fixes the base and sends the cone point to the cone vertex.
example (S : SSet.{u}) :
    simplicialRelativeLeftConeBase (𝟙 S) ≫ (simplicialRelativeLeftConeIdIso S).hom =
      simplicialLeftConeDiagram.app S :=
  simplicialRelativeLeftConeBase_idIso_hom S

example (S : SSet.{u}) :
    (simplicialRelativeLeftConeIdIso S).hom.app (op ⦋0⦌)
        (simplicialRelativeLeftConeApex (𝟙 S)) = simplicialLeftConeVertex S :=
  simplicialRelativeLeftConeIdIso_apex S

-- The right cone is the one used for the straightening comparison.
example {X S : SSet.{u}} (p : X ⟶ S) :
    simplicialJoin X (Δ[0] : SSet.{u}) ⟶ simplicialRelativeRightCone p :=
  simplicialRelativeJoinLeg p

example {X S : SSet.{u}} (p : X ⟶ S) :
    simplicialRelativeRightCone p = LeanFormalizations.Quasicategories.relativeRightCone p :=
  rfl

/-! ### Definition 2.1.4.5 -/

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    covariantHEquivalences S f ↔ SimplicialMap.IsCategoricalEquivalence
      ((simplicialRelativeLeftConeFunctor S).map f) :=
  Iff.rfl

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) :
    covariantHFibrations S p ↔ (covariantCofibrations S ⊓ covariantHEquivalences S).rlp p :=
  Iff.rfl

example {S : SSet.{u}} (X : Over S) : covariantHEquivalences S (𝟙 X) := by
  change SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor S).map _)
  rw [CategoryTheory.Functor.map_id]
  exact SimplicialMap.IsCategoricalEquivalence.id _

example {S : SSet.{u}} {X Y Z : Over S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : covariantHEquivalences S f) (hg : covariantHEquivalences S g) :
    covariantHEquivalences S (f ≫ g) := by
  change SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor S).map _)
  rw [CategoryTheory.Functor.map_comp]
  exact SimplicialMap.IsCategoricalEquivalence.comp hf hg

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    covariantEquivalences S f ↔ SSet.categoricalEquivalences
      ((simplicialRelativeLeftConeFunctor S).map f) :=
  Iff.rfl

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) :
    covariantFibrations S p ↔ (covariantCofibrations S ⊓ covariantEquivalences S).rlp p :=
  Iff.rfl

-- The induced map of left cones fixes the cone point.
example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    ((simplicialRelativeLeftConeFunctor S).map f).app (op ⦋0⦌)
        (simplicialRelativeLeftConeApex X.hom) = simplicialRelativeLeftConeApex Y.hom :=
  simplicialRelativeLeftConeMap_apex f.left (Over.w f)

/-! ### Lemma 2.1.4.6 on the horn `Λ[2, 0] ⊆ Δ[2]` -/

theorem isLeftAnodyne_horn_two_zero : IsLeftAnodyne (SSet.horn.{u} 2 0).ι :=
  fun _ _ _ hp ↦ hp 1 0 (by decide)

theorem not_isIso_horn_two_zero : ¬ IsIso (SSet.horn.{u} 2 0).ι := by
  intro h
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective ((SSet.horn.{u} 2 0).ι.app (op ⦋2⦌))).1
    inferInstance).2 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hm := y.2
  rw [show y.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) from hy] at hm
  exact SSet.objEquiv_symm_notMem_horn_of_isIso 0 (𝟙 ⦋2⦌) hm

/-- The horn inclusion over the standard simplex. -/
def hornOverSimplex : Over.mk (SSet.horn.{u} 2 0).ι ⟶ Over.mk (𝟙 (Δ[2] : SSet.{u})) :=
  Over.homMk (SSet.horn.{u} 2 0).ι (Category.comp_id _)

/-- The horn inclusion over the point. -/
def hornOverPoint :
    Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Λ[2, 0] : SSet.{u})) ⟶
      Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u})) :=
  Over.homMk (SSet.horn.{u} 2 0).ι (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

example : covariantHEquivalences (Δ[2] : SSet.{u}) hornOverSimplex :=
  covariantHEquivalences_of_isLeftAnodyne _ isLeftAnodyne_horn_two_zero

example : covariantHEquivalences (Δ[0] : SSet.{u}) hornOverPoint :=
  covariantHEquivalences_of_isLeftAnodyne _ isLeftAnodyne_horn_two_zero

-- The horn is a trivial cofibration for the printed classes, so every covariant fibration in
-- the printed sense lifts against it.
example {X Y : Over (Δ[2] : SSet.{u})} (p : X ⟶ Y)
    (hp : covariantHFibrations (Δ[2] : SSet.{u}) p) : HasLiftingProperty hornOverSimplex p :=
  (covariantHFibrations_iff p).1 hp hornOverSimplex
    ((covariantCofibrations_iff _).2 (inferInstanceAs (Mono (SSet.horn.{u} 2 0).ι)))
    (covariantHEquivalences_of_isLeftAnodyne _ isLeftAnodyne_horn_two_zero)

example : covariantEquivalences (Δ[2] : SSet.{u}) hornOverSimplex :=
  covariantEquivalences_of_isLeftAnodyne _ isLeftAnodyne_horn_two_zero

example : covariantEquivalences (Δ[0] : SSet.{u}) hornOverPoint :=
  covariantEquivalences_of_isLeftAnodyne _ isLeftAnodyne_horn_two_zero

example : ¬ IsIso (hornOverSimplex.{u}) := fun _ ↦
  not_isIso_horn_two_zero (inferInstanceAs (IsIso ((Over.forget _).map hornOverSimplex)))

example : ¬ IsIso (hornOverPoint.{u}) := fun _ ↦
  not_isIso_horn_two_zero (inferInstanceAs (IsIso ((Over.forget _).map hornOverPoint)))

-- The map of left cones is even inner anodyne.
example : SSet.innerAnodyneExtensions
    ((simplicialRelativeLeftConeFunctor (Δ[2] : SSet.{u})).map hornOverSimplex) :=
  innerAnodyneExtensions_simplicialRelativeLeftConeMap _ (Over.w hornOverSimplex)
    isLeftAnodyne_horn_two_zero

-- The horn is a covariant cofibration as well.
example : covariantCofibrations (Δ[2] : SSet.{u}) hornOverSimplex :=
  (covariantCofibrations_iff _).2 (inferInstanceAs (Mono (SSet.horn.{u} 2 0).ι))

end

end CovariantModelStructureTests
