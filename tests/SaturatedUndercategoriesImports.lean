module

import HigherToposTheory.Chapter5.SaturatedUndercategories

/-! Narrow-import API regression test for
`HigherToposTheory.Chapter5.SaturatedUndercategories` (HTT Lemma 5.5.5.11). -/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.LocalEquivalences (undercategoryEdge undercategoryOfEdges)
open scoped Simplicial

universe u w

noncomputable section

section PublicAPI

variable {C K : SSet.{u}}

example (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌) :
    ObjectProperty (simplicialUndercategory (SSet.const (X := Δ[0]) c)).HomotopyCategory :=
  undercategoryEdgeProp S c

example (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) c)).Subcomplex :=
  undercategoryFullSubcategory S c

-- Verify `@[expose]` transparency
example (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌)
    (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)).HomotopyCategory) :
    undercategoryEdgeProp S c x = (undercategoryEdge (SSet.HomotopyCategory.objEquiv x) ∈ S) := rfl

example (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌) :
    undercategoryFullSubcategory S c =
      fullSubcategory (simplicialUndercategory (SSet.const (X := Δ[0]) c))
        (undercategoryEdgeProp S c) := rfl

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {c : C _⦋0⦌}
    (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    x ∈ (undercategoryFullSubcategory S c).obj (op ⦋0⦌) ↔ undercategoryEdge x ∈ S :=
  mem_undercategoryFullSubcategory_vertex x

variable [C.Quasicategory]

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hVert : ∀ x : K _⦋0⦌,
      undercategoryEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) :
    undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S :=
  hS.undercategory_colimit hK q hq hVert

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ undercategoryOfEdges S c) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex K) ∈ (undercategoryOfEdges S c).obj (op ⦋0⦌) :=
  hS.undercategoryOfEdges_colimit hK q hq hBase

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      undercategoryFullSubcategory S c) :
    Subcomplex.range q ≤ undercategoryFullSubcategory S c :=
  hS.undercategoryFullSubcategory_colimit_range hK q hq hBase

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) (c : C _⦋0⦌) :
    IsStableUnderSmallColimits.{w} (undercategoryEdgeProp S c) :=
  hS.isStableUnderSmallColimits_undercategoryEdgeProp c

example (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.AdmitsSmallColimits.{w, u}
      (simplicialUndercategory (SSet.const (X := Δ[0]) c)) :=
  admitsSmallColimits_simplicialUndercategory hC c

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌)
    [FunctorToTypes.Small.{w} K]
    (p : K ⟶ (undercategoryFullSubcategory S c : SSet.{u})) :
    ∃ r : simplicialRightCone K ⟶ (undercategoryFullSubcategory S c : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ r = p ∧
      IsColimitDiagram r ∧
      IsColimitDiagram (r ≫ (undercategoryFullSubcategory S c).ι) :=
  hS.exists_colimitDiagram_undercategoryFullSubcategory hC c p

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.AdmitsSmallColimits.{w, u} (undercategoryFullSubcategory S c : SSet.{u}) :=
  hS.admitsSmallColimits_undercategoryFullSubcategory hC c

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌)
    [FunctorToTypes.Small.{w} K]
    (q : simplicialRightCone K ⟶ (undercategoryFullSubcategory S c : SSet.{u})) :
    IsColimitDiagram (q ≫ (undercategoryFullSubcategory S c).ι) ↔ IsColimitDiagram q :=
  hS.isColimitDiagram_undercategoryFullSubcategory_iff hC c q

example {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{w} (undercategoryFullSubcategory S c).ι :=
  hS.preservesSmallColimits_undercategoryFullSubcategory_ι hC c

end PublicAPI

end
