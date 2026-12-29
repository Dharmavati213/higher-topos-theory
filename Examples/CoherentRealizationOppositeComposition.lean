module

import HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-!
# Composition and the coherent realization of opposites

A normal import of the production module is enough to transport a fixed
enriched Hom point and the literal map of postcomposition by that point.
In the enriched opposite this map is precomposition, with the endpoints
in reverse order. This does not identify the point with any prescribed
marked edge.
-/

open CategoryTheory EnrichedCategory MonoidalCategory BraidedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.NativeCoherentOpposite

universe u
namespace HigherToposTheoryTests.CoherentRealizationOppositeComposition

private noncomputable def postcompose {C : SmallSimplicialCategory.{u}} (x y z : C)
    (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  (ρ_ _).inv ≫ (_ ◁ a) ≫ eComp SSet.{u} x y z

private noncomputable def precompose {C : SmallSimplicialCategory.{u}} (x y z : C)
    (a : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    (y ⟶[SSet.{u}] z) ⟶ (x ⟶[SSet.{u}] z) :=
  (λ_ _).inv ≫ (a ▷ _) ≫ eComp SSet.{u} x y z

private theorem map_postcompose {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (x y z : C) (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    postcompose x y z a ≫ F.map x z =
      F.map x y ≫ postcompose (F.obj x) (F.obj y) (F.obj z) (a ≫ F.map y z) := by
  simp only [postcompose, Category.assoc, F.map_comp, whiskerLeft_comp_tensorHom_assoc,
    rightUnitor_inv_comp_tensorHom_assoc]

private theorem postcompose_opposite {C : SmallSimplicialCategory.{u}} (x y z : O C)
    (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    postcompose x y z a = precompose z.unop y.unop x.unop a := by
  let A := (y.unop ⟶[SSet.{u}] x.unop)
  let B := (z.unop ⟶[SSet.{u}] y.unop)
  change (ρ_ A).inv ≫ (A ◁ a) ≫ (β_ A B).hom ≫ eComp SSet.{u} z.unop y.unop x.unop =
    (λ_ A).inv ≫ (a ▷ A) ≫ eComp SSet.{u} z.unop y.unop x.unop
  let k := eComp SSet.{u} z.unop y.unop x.unop
  have h : (A ◁ (a : 𝟙_ SSet.{u} ⟶ B)) ≫ (β_ A B).hom ≫ k =
      (β_ A (𝟙_ SSet.{u})).hom ≫ (a ▷ A) ≫ k :=
    braiding_naturality_right_assoc A (a : 𝟙_ SSet.{u} ⟶ B) k
  exact (congrArg (fun f => (ρ_ A).inv ≫ f) h).trans
    (rightUnitor_inv_braiding_assoc A ((a ▷ A) ≫ k))

example (X : SSet.{u}) (x y z : L.obj X)
    (a : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    let F := coherentRealizationOpIso.hom.app X
    postcompose x y z a ≫ F.map x z =
      F.map x y ≫ precompose (F.obj z).unop (F.obj y).unop (F.obj x).unop (a ≫ F.map y z) := by
  dsimp only
  let F := coherentRealizationOpIso.hom.app X
  refine (map_postcompose F x y z a).trans ?_
  exact congrArg (fun k => F.map x y ≫ k)
    (postcompose_opposite (C := coherentRealization.obj X) (F.obj x) (F.obj y) (F.obj z)
      (a ≫ F.map y z))

end HigherToposTheoryTests.CoherentRealizationOppositeComposition
