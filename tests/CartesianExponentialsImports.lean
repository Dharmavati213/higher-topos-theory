import HigherToposTheory.Chapter3.CartesianExponentials

/-!
Narrow-import regressions for HTT Proposition 3.1.2.1. Run with
`lake env lean -DwarningAsError=true tests/CartesianExponentialsImports.lean` after building the
Book.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace CartesianExponentialsImportTests

noncomputable section

/-! Evaluation at a vertex. -/

example {K X Z : SSet.{u}} (k : K _⦋0⦌) (e : Z ⟶ (ihom K).obj X) :
    e ≫ evalAtVertex k X = lift (SSet.const k) (𝟙 Z) ≫ uncurry e :=
  comp_evalAtVertex k e

example {K X S : SSet.{u}} (k : K _⦋0⦌) (p : X ⟶ S) :
    (ihom K).map p ≫ evalAtVertex k S = evalAtVertex k X ≫ p :=
  ihom_map_comp_evalAtVertex k p

/-! Proposition 3.1.2.1. -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (K : SSet.{u}) :
    IsCartesianFibration ((ihom K).map p) :=
  isCartesianFibration_ihom_map hp K

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (K : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X) :
    IsCartesianEdge ((ihom K).map p) e ↔ ∀ k : K _⦋0⦌, IsCartesianEdge p (e ≫ evalAtVertex k X) :=
  isCartesianEdge_ihom_map_iff hp K e

/-! The marked route. -/

example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) (K : SSet.{u}) :
    markedAnodyne.rlp
      ((sharpHomEquiv (flatExp K (natural p hp)) ((ihom K).obj S)).symm ((ihom K).map p)) :=
  rlp_markedAnodyne_flatExp_natural hp K

example (K : SSet.{u}) {Y Y' : MarkedSSet.{u}} {q : Y ⟶ Y'} (hq : markedAnodyne.rlp q) :
    markedAnodyne.rlp (flatExpMap K q) :=
  rlp_markedAnodyne_flatExpMap K hq

example (K : SSet.{u}) (Y : MarkedSSet.{u}) (f : K ⊗ Δ[1] ⟶ Y.obj) :
    IsMarkedTensorHom (flat.obj K) (sharp.obj Δ[1]) Y f ↔
      ∀ k : K _⦋0⦌, lift (SSet.const k) (𝟙 _) ≫ f ∈ Y.marked :=
  isMarkedTensorHom_flat_sharp_iff K Y f

example (K : SSet.{u}) {Y Y' : MarkedSSet.{u}} (q : Y ⟶ Y') :
    Arrow.mk ((ihom (flat.obj K)).map q) ≅ Arrow.mk (flatExpMap K q) :=
  ihomFlatArrowIso K q

example (K S : SSet.{u}) : flatExp K (sharp.obj S) ≅ sharp.obj ((ihom K).obj S) :=
  flatExpSharpIso K S

end

end CartesianExponentialsImportTests
