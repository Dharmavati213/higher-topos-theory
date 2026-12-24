module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafToposPlus

import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.RepresentableSubobjects
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.AdjunctionUnit

/-!
# Pointwise ingredients for the factorization of the plus unit

This file collects pointwise facts used to attack `PlusUnitFactors J` (HTT Remark 6.2.2.15) along
the printed description of the plus construction `F† = ρ_! π_* e^* F` (HTT Construction 6.2.2.9).

- `CoveringSievePlus.sieveRepresentableCone_isLimit`: for a sieve `S` on `c` with characteristic
  subobject `U_S ⊆ j(c)`, and for **every** presheaf `F`, the cone
  `Map(U_S, F) ⟶ Map(j(d), F)` over the arrows `d ⟶ c` of `S` is a limit diagram. This is the
  sieve-limit formula `Map(U_S, F) ≃ lim_S F` used in HTT Remark 6.2.2.10. The cone is the image of
  one cocone of representables, independent of `F`, under `Map(-, F)`, so it is natural in `F`.
  For sheaves the analogous cone with apex `Map(j(c), F)` was already a limit
  (`sieveValueCone_isLimit`); here no sheaf condition is needed.
- `CoveringSievePlus.forgetAdjunctionUnit_naturality`: the unit `η : 𝟙 ⟶ ρ^* ρ_!` of the adjunction
  `ρ_! ⊣ ρ^*` on `P(Cov(C))` is natural in the homotopy category.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

namespace CoveringSievePlus

variable {C : SSet.{u}}

/-! ### The sieve-limit formula for every presheaf -/

/-- The shape of the diagram of a sieve `S` on `c`: the arrows `d ⟶ c` of `S`, lifted to the
universe of the ambient presheaf category. -/
def sieveShape (c : C _⦋0⦌) (S : ObjectSieve c) : SSet.{u + 1} :=
  ((RepresentableSubobjects.liftSieve.{u, u + 1} S).subcomplex : SSet.{u + 1})

/-- The diagram `d ↦ j(d)` of representables indexed by the arrows `d ⟶ c` of a sieve `S`. -/
def sieveYonedaDiagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    sieveShape c S ⟶ PresheafAmbient.presheaves.{u, u + 1} C :=
  RepresentableSubobjects.sieveDiagram.{u, u + 1} c S ≫
    RepresentableSubobjects.representableSliceProjection.{u, u + 1} c

/-- The colimit cocone of the representables of a sieve `S` on `c`. Its apex is the characteristic
subobject `U_S` of `j(c)` (`sieveRepresentableCocone_point`). -/
def sieveRepresentableCocone (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightCone (sieveShape c S) ⟶ PresheafAmbient.presheaves.{u, u + 1} C :=
  characteristicSourceCone c S

/-- The base of `sieveRepresentableCocone` is the diagram of representables of the sieve. -/
theorem sieveRepresentableCocone_diagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConeDiagram.app (sieveShape c S) ≫ sieveRepresentableCocone c S =
      sieveYonedaDiagram c S := by
  change simplicialRightConeDiagram.app _ ≫ ((RepresentableSubobjects.characteristicCone.{u, u + 1}
    c S).val ≫ _) = _
  rw [← Category.assoc, (RepresentableSubobjects.characteristicCone.{u, u + 1} c S).property.1]
  rfl

/-- The apex of `sieveRepresentableCocone` is the source `U_S` of the characteristic arrow
`U_S ⟶ j(c)` of the sieve. -/
theorem sieveRepresentableCocone_point (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConePoint.app (sieveShape c S) ≫ sieveRepresentableCocone c S =
      SSet.const ((simplicialOvercategoryProjection (SSet.const (X := Δ[0])
        (RepresentableSubobjects.representable.{u, u + 1} c))).app (op ⦋0⦌)
          (RepresentableSubobjects.characteristicApex.{u, u + 1} c S)) := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv ((simplicialRightConePoint.app _ ≫
    (RepresentableSubobjects.characteristicCone.{u, u + 1} c S).val) ≫ _) = _
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

/-- The cocone of representables of a sieve is a colimit diagram in presheaves. -/
theorem sieveRepresentableCocone_isColimit (c : C _⦋0⦌) (S : ObjectSieve c) :
    IsColimitDiagram (sieveRepresentableCocone c S) :=
  characteristicSourceCone_isColimit c S

set_option backward.isDefEq.respectTransparency false in
/-- **The sieve-limit formula** (used in HTT Remark 6.2.2.10). For a sieve `S` on `c` with
characteristic subobject `U_S ⊆ j(c)` and **every** presheaf `F`, the cone
`Map(U_S, F) ⟶ Map(j(d), F)` over the arrows `d ⟶ c` of `S` is a limit diagram of spaces. Hence
`Map(U_S, F) ≃ lim_S F`. The cone is the image of the cocone `sieveRepresentableCocone c S`, which
does not depend on `F`, under the represented functor `Map(-, F)`. -/
theorem sieveRepresentableCone_isLimit [C.Quasicategory] (F : (presheaves C) _⦋0⦌) (c : C _⦋0⦌)
    (S : ObjectSieve c) :
    IsLimitDiagram ((printedYonedaLiftedConeIso (sieveShape c S).op).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (oppositeCoconeDiagram (sieveRepresentableCocone c S)) ≫
        LocalEquivalences.representedBy (ULift.up F)) := by
  apply LocalEquivalences.representedBy_limit
  apply (isColimitDiagram_iff_isLimitDiagram_opposite _).1
  exact sieveRepresentableCocone_isColimit c S

/-! ### Naturality of the unit of `ρ_! ⊣ ρ^*` -/

variable [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- **Naturality of the unit** `η : 𝟙 ⟶ ρ^* ρ_!` of the adjunction `ρ_! ⊣ ρ^*` between `P(Cov(C))`
and `P(C)`, in the homotopy category of `P(Cov(C))`: for an edge `e : a ⟶ b`,
`η_b ∘ e ≃ ρ^* ρ_!(e) ∘ η_a`. -/
theorem forgetAdjunctionUnit_naturality {a b : (presheaves (covInfinityCat J)) _⦋0⦌}
    (e : Edge a b) :
    ho e ≫ ho ((forgetAdjunctionUnit J).val.component b) =
      ho ((forgetAdjunctionUnit J).val.component a) ≫
        ho (e.map (forgetLeftExtension J ≫ forgetRestriction J)) :=
  (HomotopyCategory.homMk_comp_homMk (e₀₁ := e.map (𝟙 _))
    (Edge.CompStruct.ofSimplicialObjectHomotopy
      (forgetAdjunctionUnit J).val.toSimplicialObjectHomotopy e)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy'
        (forgetAdjunctionUnit J).val.toSimplicialObjectHomotopy e)).symm

end CoveringSievePlus

end

end HigherToposTheory
