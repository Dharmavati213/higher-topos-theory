import HigherToposTheory.Chapter3.MarkedMappingSpaces

/-!
Narrow-import regressions for the mapping spaces of HTT §3.1.3, Remark 3.1.3.1 and the first
assertion of Remark 3.1.3.4. Run with
`lake env lean -DwarningAsError=true tests/MarkedMappingSpacesImports.lean` after building the
Book.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedMappingSpacesImportTests

noncomputable section

/-! The marked core and the absolute mapping spaces. -/

example (Z : MarkedSSet.{u}) (s : Z.obj _⦋1⦌) :
    s ∈ (markedCore Z).obj (Opposite.op ⦋1⦌) ↔ SSet.yonedaEquiv.symm s ∈ Z.marked :=
  edge_mem_markedCore_iff Z s

example (K : SSet.{u}) (Z : MarkedSSet.{u}) :
    (sharp.obj K ⟶ Z) ≃ (K ⟶ (markedCore Z : SSet.{u})) :=
  sharpHomEquivMarkedCore K Z

example (X Y : MarkedSSet.{u}) : MarkedSSet.flatMap X Y = ((ihom X).obj Y).obj :=
  flatMap_eq X Y

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ MarkedSSet.flatMap X Y) ≃ (flat.obj K ⊗ X ⟶ Y) :=
  flatMapEquiv K X Y

example (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) ≃ (sharp.obj K ⊗ X ⟶ Y) :=
  sharpMapEquiv K X Y

/-! The mapping spaces over `S`. -/

example {S : SSet.{u}} (X Y : MarkedSSetOver S) {K : SSet.{u}}
    (g : K ⟶ MarkedSSet.flatMap X.left Y.left) :
    SSet.Subcomplex.range g ≤ flatMapOver X Y ↔
      uncurry (g ≫ (ihomSubcomplex X.left Y.left).ι) ≫ Y.hom.hom = fst _ _ ≫ X.hom.hom :=
  range_le_flatMapOver_iff g

example {S : SSet.{u}} (X Y : MarkedSSetOver S) (Z : MarkedSSet.{u}) :
    (Z ⟶ markedMapOver X Y) ≃ {φ : X.left ⊗ Z ⟶ Y.left // φ ≫ Y.hom = fst _ _ ≫ X.hom} :=
  markedMapOverEquiv X Y Z

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃
      {φ : flat.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  flatMapOverEquiv K X Y

example {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  sharpMapOverEquiv K X Y

example {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    sharpMapOver X Y = (MarkedSSet.sharpMap X.left Y.left).preimage (flatMapOver X Y).ι :=
  sharpMapOver_eq_preimage X Y

example {S : SSet.{u}} (hS : IsTerminal S) (X Y : MarkedSSetOver S) : flatMapOver X Y = ⊤ :=
  flatMapOver_eq_top_of_isTerminal hS X Y

/-! Remark 3.1.3.1. -/

example {S : SSet.{u}} (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) :
    markedAnodyne.rlp ((sharpHomEquiv (markedMapOver X Y) Δ[0]).symm
      (SSet.stdSimplex.isTerminalObj₀.from _)) :=
  rlp_markedAnodyne_markedMapOver X hY

example {S : SSet.{u}} (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) (s : (flatMapOver X Y : SSet.{u}) _⦋1⦌) :
    SSet.yonedaEquiv.symm s ∈ (markedMapOver X Y).marked ↔
      Nonempty (SSet.Edge.mk' s).InvStruct :=
  mem_markedMapOver_marked_iff X hY s

example {S Y : SSet.{u}} (X : MarkedSSetOver S) {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    (flatMapOver X (MarkedSSetOver.mk (natural p hp) p) : SSet.{u}).Quasicategory :=
  quasicategory_flatMapOver_natural X hp

example {S Y : SSet.{u}} (X : MarkedSSetOver S) {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    IsGreatest {A | SSet.KanComplex (SSet.Subcomplex.toSSet A)}
      (sharpMapOver X (MarkedSSetOver.mk (natural p hp) p)) :=
  isGreatest_kanSubcomplex_sharpMapOver_natural X hp

example {S Y : SSet.{u}} (X : MarkedSSetOver S) {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    sharpMapOver X (MarkedSSetOver.mk (natural p hp) p) =
      SSet.equivalenceCore (flatMapOver X (MarkedSSetOver.mk (natural p hp) p) : SSet.{u}) :=
  sharpMapOver_natural_eq_equivalenceCore X hp

/-! Remark 3.1.3.4, first assertion. -/

example {S : SSet.{u}} {X X' : MarkedSSetOver S} (f : X ⟶ X') (hf : markedAnodyne f.left)
    {Y : MarkedSSetOver S} (hY : markedAnodyne.rlp Y.hom) {A B : MarkedSSet.{u}} (g : A ⟶ B)
    (hg : cofibrations g) : HasLiftingProperty g (markedMapOverPrecomp f Y) :=
  hasLiftingProperty_markedMapOverPrecomp f hf hY g hg

example {S Z : SSet.{u}} {X X' : MarkedSSetOver S} (f : X ⟶ X') (hf : markedAnodyne f.left)
    {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    trivialKanFibrations (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  trivialKanFibrations_flatMapOverPrecomp_natural f hf hp

example {S Z : SSet.{u}} {X X' : MarkedSSetOver S} (f : X ⟶ X') (hf : markedAnodyne f.left)
    {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    SSet.categoricalEquivalences (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  categoricalEquivalences_flatMapOverPrecomp f hf hp

end

end MarkedMappingSpacesImportTests
