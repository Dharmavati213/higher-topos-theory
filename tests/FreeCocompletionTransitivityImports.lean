module

import HigherToposTheory.Chapter5.FreeCocompletionTransitivity

open CategoryTheory Limits MonoidalCategory SSet

universe v

namespace HigherToposTheory

-- Quiet typed regression checks for every public declaration of
-- `HigherToposTheory.Chapter5.FreeCocompletionTransitivity`.

example (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) : DiagramCollection C :=
  colimitDiagramCollection 𝒦 C

example {𝒦 : ObjectProperty SSet.{v}} {C D : SSet.{v}} (f : C ⟶ D) :
    CarriesToColimits (colimitDiagramCollection 𝒦 C) f ↔ PreservesColimitsIndexedBy 𝒦 f :=
  carriesToColimits_colimitDiagramCollection_iff f

example (𝒦 : ObjectProperty SSet.{v}) (C D : SSet.{v}) :
    functorsCarryingToColimits (colimitDiagramCollection 𝒦 C) D =
      functorsPreservingColimits 𝒦 C D :=
  functorsCarryingToColimits_colimitDiagramCollection 𝒦 C D

example {A B : SSet.{v}} (R_A : DiagramCollection A) (R_B : DiagramCollection B) :
    DiagramCollection (A ⊗ B) :=
  diagramCollectionProd R_A R_B

example {n : ℕ} (C : Fin n → SSet.{v}) (R : ∀ i, DiagramCollection (C i)) :
    DiagramCollection (∏ᶜ C) :=
  finProductDiagramCollection C R

example {𝒦 : ObjectProperty SSet.{v}} {B D : SSet.{v}} [D.Quasicategory]
    (R : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    AdmitsColimitsIndexedBy 𝒦 (functorsCarryingToColimits R D : SSet.{v}) :=
  admitsColimitsIndexedBy_functorsCarryingToColimits R hD

example {𝒦 : ObjectProperty SSet.{v}} {B D K : SSet.{v}} [D.Quasicategory]
    (R : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) (hK : 𝒦 K)
    (c : simplicialRightCone K ⟶ (functorsCarryingToColimits R D : SSet.{v})) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ (functorsCarryingToColimits R D).ι) :=
  isColimitDiagram_functorsCarryingToColimits_iff R hD hK c

example {𝒦 : ObjectProperty SSet.{v}} {B D : SSet.{v}} [D.Quasicategory]
    (R : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    PreservesColimitsIndexedBy 𝒦 (functorsCarryingToColimits R D).ι :=
  preservesColimitsIndexedBy_functorsCarryingToColimits_ι R hD

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦' D) :
    ∃ r : (functorsCarryingToColimits
        (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) D : SSet.{v}) ⟶
      functorsCarryingToColimits (finProductDiagramCollection C R) D,
      r ≫ (functorsCarryingToColimits (finProductDiagramCollection C R) D).ι =
        (functorsCarryingToColimits
          (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) D).ι ≫
          (MonoidalClosed.pre (Limits.Pi.map j)).app D ∧
      categoricalEquivalences r :=
  categoricalEquivalences_finProduct_restriction h𝒦 hR hj hD

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W : SSet.{v}} {u : (∏ᶜ P) ⟶ W}
    (hu : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) u) :
    IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) (Limits.Pi.map j ≫ u) :=
  IsFreeCocompletion.finProduct_transitivity h𝒦 hR hj hu

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) u₂) :
    ∃ e : W₁ ⟶ W₂, PreservesColimitsIndexedBy 𝒦' e ∧
      categoricalEquivalences e ∧ AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂) :=
  IsFreeCocompletion.exists_finProduct_comparison h𝒦 hR hj hu₁ hu₂

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) u₂)
    {e : W₁ ⟶ W₂} (he : PreservesColimitsIndexedBy 𝒦' e)
    (hcomm : AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂)) :
    categoricalEquivalences e :=
  IsFreeCocompletion.categoricalEquivalences_finProduct_comparison h𝒦 hR hj hu₁ hu₂ he hcomm

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) u₂)
    {e : W₁ ⟶ W₂} (he : PreservesColimitsIndexedBy 𝒦' e)
    (hcomm : AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂)) :
    SimplicialMap.IsCategoricalEquivalence e :=
  IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison h𝒦 hR hj hu₁ hu₂ he hcomm

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) u₂)
    {e e' : W₁ ⟶ W₂} (he : PreservesColimitsIndexedBy 𝒦' e)
    (he' : PreservesColimitsIndexedBy 𝒦' e')
    (hcomm : AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂))
    (hcomm' : AreHomotopic (u₁ ≫ e') (Limits.Pi.map j ≫ u₂)) :
    AreHomotopic e e' :=
  IsFreeCocompletion.finProduct_comparison_unique h𝒦 hR hj hu₁ hu₂ he he' hcomm hcomm'

example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramCollection 𝒦 (P i))) u₂) :
    (extensionSpace 𝒦' u₁ (Limits.Pi.map j ≫ u₂)).KanComplex ∧
      trivialKanFibrations (terminal.from (extensionSpace 𝒦' u₁ (Limits.Pi.map j ≫ u₂))) :=
  IsFreeCocompletion.finProduct_comparisonSpace_contractibleKan h𝒦 hR hj hu₁ hu₂

end HigherToposTheory
