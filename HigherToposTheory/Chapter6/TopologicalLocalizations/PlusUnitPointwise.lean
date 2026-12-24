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
  rw [SSet.yonedaEquiv_const]
  exact SSet.yonedaEquiv_comp (simplicialRightConePoint.app _ ≫
    (RepresentableSubobjects.characteristicCone.{u, u + 1} c S).val)
      (RepresentableSubobjects.representableSliceProjection.{u, u + 1} c)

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


/-! ### The edge from a covering sieve to the maximal sieve -/

omit [C.Quasicategory] in
private theorem const_app_eq {X Y : SSet.{u}} (y : Y _⦋0⦌) {n : ℕ} (x : X _⦋n⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋n⦌) x = SSet.yonedaEquiv (SSet.const y : Δ[n] ⟶ Y) := by
  calc (SSet.const y : X ⟶ Y).app (op ⦋n⦌) x
      = (SSet.const y : X ⟶ Y).app (op ⦋n⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) := by
        rw [Equiv.apply_symm_apply]
    _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ SSet.const y) := (SSet.yonedaEquiv_comp _ _).symm
    _ = _ := by rw [SSet.comp_const]

/-- The maximal sieve on `c`, as a vertex of the poset of covering sieves on `c` in `hC`. -/
def maximalFiber (c : C _⦋0⦌) :
    CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c) :=
  ⟨⊤, (infinityGrothendieckTopologyEquivHomotopy C J).top_mem _⟩

/-- The inclusion of the nerve of the poset of covering sieves on `c` into `Cov(C)`, as the strict
fiber of `ρ : Cov(C) ⟶ C` over `c` (`covInfinityCatFiberIso`). -/
def fiberToCov (c : C _⦋0⦌) :
    nerve (CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) ⟶
      covInfinityCat J :=
  (covInfinityCatFiberIso J c).inv ≫ pullback.fst _ _

/-- The fiber inclusion lies over the constant map at `c`. -/
theorem fiberToCov_covForget (c : C _⦋0⦌) :
    fiberToCov J c ≫ covForget J = SSet.const c := by
  change (covInfinityCatFiberIso J c).inv ≫ pullback.fst (covForget J) (SSet.const c) ≫
    covForget J = _
  rw [pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The vertex `y = (c, R)` of `Cov(C)` given by a covering sieve `R` on `c` in `hC`. -/
def coverVertex (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    (covInfinityCat J) _⦋0⦌ :=
  (fiberToCov J c).app (op ⦋0⦌) (nerveEquiv.symm R)

/-- The vertex `(c, R)` lies over `c`. -/
theorem covForget_coverVertex (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    (covForget J).app (op ⦋0⦌) (coverVertex J c R) = c := by
  change (fiberToCov J c ≫ covForget J).app (op ⦋0⦌) _ = c
  rw [fiberToCov_covForget]
  exact (const_app_eq c (X := nerve _) (n := 0) (nerveEquiv.symm R)).trans (SSet.yonedaEquiv_const c)

set_option backward.isDefEq.respectTransparency false in
private theorem covVertex_ext {a b : (covInfinityCat J) _⦋0⦌}
    (h₁ : (covForget J).app (op ⦋0⦌) a = (covForget J).app (op ⦋0⦌) b)
    (h₂ : (pullback.snd (nerveAdjunction.unit.app C)
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app (op ⦋0⦌) a =
      (pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app (op ⦋0⦌) b) :
    a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₁
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₂

set_option backward.isDefEq.respectTransparency false in
/-- The vertex of the maximal sieve on `c` is the maximal cover `s(c)`. -/
theorem coverVertex_maximalFiber (c : C _⦋0⦌) :
    coverVertex J c (maximalFiber J c) = (maximalCoverSection J).app (op ⦋0⦌) c := by
  apply covVertex_ext
  · rw [covForget_coverVertex]
    exact (congrArg (fun f ↦ f.app (op ⦋0⦌) c) (maximalCoverSection_covForget J)).symm
  · have h₁ : fiberToCov J c ≫ pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))) =
        nerveMap (CovCat.fiberInclusion (infinityGrothendieckTopologyEquivHomotopy C J)
          (HomotopyCategory.mk c)) := by
      unfold fiberToCov covInfinityCatFiberIso
      rw [Category.assoc]
      exact IsPullback.isoIsPullback_inv_fst _ _ _ _
    have h₂ := maximalCoverSection_snd J
    change (fiberToCov J c ≫ _).app (op ⦋0⦌) _ = (maximalCoverSection J ≫ _).app (op ⦋0⦌) c
    rw [h₁, h₂]
    apply nerveEquiv.injective
    exact Eq.trans rfl (congrArg (maximalCoverFunctor J).obj (nerveAdjunction_unit_vertex c)).symm

/-- **The edge `ε : (c, R) ⟶ s(c)`** of `Cov(C)` from the vertex of a covering sieve `R` on `c` to
the maximal cover of `c`, given by the inclusion `R ⊆ C_{/c}` in the fiber of `ρ` over `c`. -/
def coverEdge (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    Edge (coverVertex J c R) ((maximalCoverSection J).app (op ⦋0⦌) c) :=
  ((nerve.edgeMk (homOfLE (show R ≤ maximalFiber J c from le_top (a := R.1)))).map
    (fiberToCov J c)).ofEq rfl (coverVertex_maximalFiber J c)

set_option backward.isDefEq.respectTransparency false in
/-- The edge `ε` lies over the identity of `c`: `ρ(ε)` is the degenerate edge at `c`. Hence every
presheaf of the form `ρ^* X` sends `ε` to a degenerate edge. -/
theorem coverEdge_map_covForget (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    ((coverEdge J c R).map (covForget J)).edge = C.σ (0 : Fin 1) c := by
  have hc : SSet.yonedaEquiv (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) = C.σ (0 : Fin 1) c := by
    have h : (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm c := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    rfl
  have hε : ((coverEdge J c R).map (covForget J)).edge = (fiberToCov J c ≫ covForget J).app
      (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (show R ≤ maximalFiber J c from le_top (a := R.1)))) :=
    rfl
  rw [hε, fiberToCov_covForget, const_app_eq, hc]


end CoveringSievePlus

end

end HigherToposTheory
