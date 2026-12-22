module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
public import HigherToposTheory.Chapter4.CovariantHomActionIso
public import HigherToposTheory.Chapter4.HomotopyCategoryInternalHom
public import HigherToposTheory.Chapter5.LeftFibrationTransport
import all HigherToposTheory.Chapter5.LeftFibrationTransport
public import HigherToposTheory.Chapter5.SpaceTensorAmbientEnrichment
public import HigherToposTheory.Chapter5.SpaceTensorCotensorTransport
import all HigherToposTheory.Chapter5.SpaceTensorCotensorTransport
public import HigherToposTheory.Chapter5.SpaceTensors
import all HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison

/-!
# The enriched functor of a left fibration

[HTT Notation 4.4.4.8, p. 301](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=319) uses
the `H`-enriched functor `hC ⟶ H` that corresponds to a left fibration `q : E ⟶ C`. Its value at
`y` is the fibre of `q` over `y`, and the mapping spaces of `C` act by transport of the fibres.

The functor of `C_{p/} ⟶ C` is `F_p`. For a vertex `x`, it is corepresented by `x`. For the
constant diagram `p : K ⟶ C` at `x` it is the functor `Map(x, -) ^ [K]`, by an isomorphism of
`H`-enriched functors.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalClosed (curry uncurry uncurry_curry curry_uncurry)
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalClosed

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "v" => SimplicialMap.homotopyEnrichmentVertex

variable {C E E' K : SSet.{u}}

section Transport

variable {q : E ⟶ C} (hq : leftFibrations q)

/-- Transport of fibres as an action in the homotopy category of spaces. -/
def geometricFibreTransport (y z : C _⦋0⦌) :
    (Q).obj (vertexFibre q y) ⊗ (Q).obj (cylinderMappingFiber y z) ⟶
      (Q).obj (vertexFibre q z) :=
  μ Q _ _ ≫ (Q).map (vertexFibreTransport hq y z)

/-- The constant edge at a vertex as a point of a mapping space. -/
def geometricConstantCylinder (y : C _⦋0⦌) : 𝟙_ H ⟶ (Q).obj (cylinderMappingFiber y y) :=
  ε Q ≫ (Q).map (constantCylinder (𝟙_ SSet.{u}) y)

theorem geometricFibreTransport_constant (y : C _⦋0⦌) :
    (Q).obj (vertexFibre q y) ◁ geometricConstantCylinder y ≫ geometricFibreTransport hq y y =
      (ρ_ _).hom := by
  have h : vertexFibre q y ◁ constantCylinder (𝟙_ SSet.{u}) y ≫ vertexFibreTransport hq y y =
      (ρ_ _).hom ≫ CartesianMonoidalCategory.lift (𝟙 _) (constantCylinder _ y) ≫
        vertexFibreTransport hq y y := by
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id, rightUnitor_hom]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_constantCylinder, comp_constantCylinder]
  rw [geometricConstantCylinder, geometricFibreTransport, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, μ_natural_right_assoc, ← Functor.map_comp, h, Functor.map_comp,
    vertexFibreTransport_constant, CategoryTheory.Functor.map_id, Category.comp_id,
    Functor.LaxMonoidal.right_unitality]

theorem geometricFibreTransport_comp [C.Quasicategory] (x y z : C _⦋0⦌) :
    (Q).obj (vertexFibre q x) ◁ geometricCylinderPostcomposition x y z ≫
        geometricFibreTransport hq x z =
      (α_ _ _ _).inv ≫ geometricFibreTransport hq x y ▷ _ ≫ geometricFibreTransport hq y z := by
  let A := vertexFibre q x
  let B := cylinderMappingFiber x y
  let B' := cylinderMappingFiber y z
  have h := vertexFibreTransport_comp hq (fst A (B ⊗ B')) (snd A (B ⊗ B') ≫ fst B B')
    (snd A (B ⊗ B') ≫ snd B B')
  have h₁ : CartesianMonoidalCategory.lift (fst A (B ⊗ B'))
      (CartesianMonoidalCategory.lift (snd A (B ⊗ B') ≫ fst B B') (snd A (B ⊗ B') ≫ snd B B') ≫
        cylinderPostcomposition x y z) = A ◁ cylinderPostcomposition x y z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerLeft_fst]
    · rw [lift_snd, whiskerLeft_snd, ← comp_lift, lift_fst_snd, Category.comp_id]
  have h₂ : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst A (B ⊗ B')) (snd A (B ⊗ B') ≫ fst B B') ≫
        vertexFibreTransport hq x y) (snd A (B ⊗ B') ≫ snd B B') =
      (α_ A B B').inv ≫ vertexFibreTransport hq x y ▷ B' := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc]
      congr 1
    · rw [lift_snd, Category.assoc, whiskerRight_snd, associator_inv_snd]
  rw [h₁, h₂] at h
  simp only [geometricFibreTransport, geometricCylinderPostcomposition,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [μ_natural_right_assoc, μ_natural_left_assoc, ← Functor.map_comp, ← Functor.map_comp, h,
    Category.assoc, Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]

end Transport

section FixedSource

/-- For the arrows with source `x`, transport of fibres is composition of mapping spaces. -/
theorem geometricFibreTransport_fixedSource [C.Quasicategory] (x y z : C _⦋0⦌) :
    geometricFibreTransport (leftFibrations_fixedSourceArrowsTarget x) y z ≫
        (Q).map (fixedSourceTargetFiberIso x z).hom =
      (Q).map (fixedSourceTargetFiberIso x y).hom ▷ _ ≫ geometricCylinderPostcomposition x y z := by
  let hq := leftFibrations_fixedSourceArrowsTarget x
  let A := vertexFibre (fixedSourceArrowsTarget x) y
  let L := (VertexFibreTransport.nonempty hq (fst A (cylinderMappingFiber y z)) (snd _ _)).some
  let l : CylinderTargetLift
      (fst A (cylinderMappingFiber y z) ≫ (fixedSourceTargetFiberIso x y).hom)
      (snd _ _) :=
    { lift := L.lift
      target := L.target
      source := by
        rw [L.source, Category.assoc, cylinderToFixedSource, Iso.hom_inv_id_assoc] }
  have hl : l.result = vertexFibreTransport hq y z ≫ (fixedSourceTargetFiberIso x z).hom := rfl
  let : (cylinderMappingFiber x z).KanComplex := cylinderMappingFiber_kanComplex x z
  have h := (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 l.result_class)
  have h' : CartesianMonoidalCategory.lift
      (fst A (cylinderMappingFiber y z) ≫ (fixedSourceTargetFiberIso x y).hom) (snd _ _) =
      (fixedSourceTargetFiberIso x y).hom ▷ cylinderMappingFiber y z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerRight_fst]
    · rw [lift_snd, whiskerRight_snd]
  rw [hl, h'] at h
  rw [geometricFibreTransport, geometricCylinderPostcomposition, Category.assoc,
    ← Functor.map_comp, h, μ_natural_left_assoc, ← Functor.map_comp]

/-- The identity of the enriched homotopy category is the constant edge. -/
theorem eId_ambientEnrichedHomIso [C.Quasicategory] (y : C _⦋0⦌) :
    eId H (v C y) ≫ (ambientEnrichedHomIso y y).hom = geometricConstantCylinder y := by
  let M := (Q).obj (cylinderMappingFiber y y)
  let e : 𝟙_ H ⟶ M := eId H (v C y) ≫ (ambientEnrichedHomIso y y).hom
  let d : 𝟙_ H ⟶ M := geometricConstantCylinder y
  let m : M ⊗ M ⟶ M := geometricCylinderPostcomposition y y y
  have he : (λ_ M).inv ≫ e ▷ M ≫ m = 𝟙 M := by
    apply (cancel_epi (ambientEnrichedHomIso y y).hom).1
    have h := ambientEnrichedHomIso_comp y y y
    rw [Category.comp_id, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      comp_whiskerRight, Category.assoc]
    rw [tensorHom_def, Category.assoc] at h
    rw [← h]
    exact e_id_comp_assoc H (v C y) (v C y) _
  have hd : (ρ_ M).inv ≫ M ◁ d ≫ m = 𝟙 M := by
    let i := (Q).mapIso (fixedSourceTargetFiberIso y y)
    apply (cancel_epi i.hom).1
    have h := geometricFibreTransport_constant (leftFibrations_fixedSourceArrowsTarget y) y
    have h' := geometricFibreTransport_fixedSource y y y
    rw [Category.comp_id, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    change _ ≫ _ ≫ (Q).map (fixedSourceTargetFiberIso y y).hom ▷ _ ≫
      geometricCylinderPostcomposition y y y = _
    rw [← h', reassoc_of% h, Iso.inv_hom_id_assoc]
    rfl
  change e = d
  calc e = e ≫ (ρ_ M).inv ≫ M ◁ d ≫ m := by rw [hd, Category.comp_id]
    _ = (ρ_ _).inv ≫ (e ⊗ₘ d) ≫ m := by
      rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc]
    _ = d ≫ (λ_ M).inv ≫ e ▷ M ≫ m := by
      rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc, unitors_inv_equal]
    _ = d := by rw [he, Category.comp_id]

end FixedSource

private theorem conjugate_action {V : Type*} [Category* V] [MonoidalCategory V]
    {A A' A₀ B B₀ D D' D₀ : V} (act : A ⊗ B ⟶ D) (a : A ⟶ A') (d : D ⟶ D') (i : A₀ ≅ A')
    (j : B₀ ≅ B) (k : D₀ ≅ D') (m : A' ⊗ B ⟶ D') (c : A₀ ⊗ B₀ ⟶ D₀)
    (h : act ≫ d = a ▷ B ≫ m) (h' : c ≫ k.hom = (i.hom ⊗ₘ j.hom) ≫ m) :
    act ≫ d ≫ k.inv = (a ≫ i.inv) ▷ B ≫ A₀ ◁ j.inv ≫ c := by
  have hc : c = (i.hom ⊗ₘ j.hom) ≫ m ≫ k.inv := by
    rw [← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h, hc, tensorHom_def', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]

section Functor

variable [C.Quasicategory]

/-- The objects of the enriched homotopy category are the vertices. -/
def homotopyEnrichmentVertexEquiv (C : SSet.{u}) :
    C _⦋0⦌ ≃ SimplicialMap.homotopyEnrichment C where
  toFun := v C
  invFun := coherentRealizationObjectsIso.hom.app C
  left_inv x := Iso.inv_hom_id_app_apply coherentRealizationObjectsIso C x
  right_inv x := Iso.hom_inv_id_app_apply coherentRealizationObjectsIso C x

omit [C.Quasicategory] in
theorem homotopyEnrichmentVertexEquiv_apply (y : C _⦋0⦌) :
    homotopyEnrichmentVertexEquiv C y = v C y := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The functor `hC ⟶ H` corresponding to a left fibration `q : E ⟶ C`: its values are the
fibres, on which the mapping spaces of `C` act by transport. -/
def leftFibrationHomotopyAction {q : E ⟶ C} (hq : leftFibrations q) :
    CovariantHomAction H (SimplicialMap.homotopyEnrichment C) :=
  CovariantHomAction.ofLabels (homotopyEnrichmentVertexEquiv C)
    (fun y ↦ (Q).obj (vertexFibre q y))
    (fun y z ↦ (Q).obj (vertexFibre q y) ◁ (ambientEnrichedHomIso y z).hom ≫
      geometricFibreTransport hq y z)
    (fun y ↦ by
      change _ ◁ eId H (v C y) ≫ _ = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, eId_ambientEnrichedHomIso,
        geometricFibreTransport_constant])
    (fun x y z ↦ by
      change _ ◁ eComp H (v C x) (v C y) (v C z) ≫ _ = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ambientEnrichedHomIso_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, geometricFibreTransport_comp,
        tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_inv_naturality_middle_assoc]
      rfl)

/-- The value at a vertex is the fibre. -/
def leftFibrationHomotopyActionObjIso {q : E ⟶ C} (hq : leftFibrations q) (y : C _⦋0⦌) :
    (leftFibrationHomotopyAction hq).obj (v C y) ≅ (Q).obj (vertexFibre q y) :=
  CovariantHomAction.ofLabelsObjIso (φ := homotopyEnrichmentVertexEquiv C) y

/-- The mapping spaces act by transport of the fibres. -/
@[reassoc]
theorem leftFibrationHomotopyAction_act {q : E ⟶ C} (hq : leftFibrations q) (y z : C _⦋0⦌) :
    (leftFibrationHomotopyAction hq).act (v C y) (v C z) ≫
        (leftFibrationHomotopyActionObjIso hq z).hom =
      (leftFibrationHomotopyActionObjIso hq y).hom ▷ _ ≫
        (Q).obj (vertexFibre q y) ◁ (ambientEnrichedHomIso y z).hom ≫
          geometricFibreTransport hq y z :=
  CovariantHomAction.ofLabels_act (φ := homotopyEnrichmentVertexEquiv C) y z

/-- Fibrewise isomorphisms that commute with transport give an isomorphism of functors. -/
def leftFibrationHomotopyActionIsoMk {q : E ⟶ C} (hq : leftFibrations q)
    {G : CovariantHomAction H (SimplicialMap.homotopyEnrichment C)}
    (e : ∀ y, (Q).obj (vertexFibre q y) ≅ G.obj (v C y))
    (he : ∀ y z, geometricFibreTransport hq y z ≫ (e z).hom =
      (e y).hom ▷ _ ≫ G.obj (v C y) ◁ (ambientEnrichedHomIso y z).inv ≫
        G.act (v C y) (v C z)) :
    (leftFibrationHomotopyAction hq).Iso G :=
  CovariantHomAction.Iso.ofLabels (homotopyEnrichmentVertexEquiv C)
    (fun y ↦ leftFibrationHomotopyActionObjIso hq y ≪≫ e y) (fun y z ↦ by
      change (leftFibrationHomotopyAction hq).act (v C y) (v C z) ≫
        (leftFibrationHomotopyActionObjIso hq z).hom ≫ (e z).hom =
          ((leftFibrationHomotopyActionObjIso hq y).hom ≫ (e y).hom) ▷ _ ≫
            G.act (v C y) (v C z)
      rw [leftFibrationHomotopyAction_act_assoc, he, comp_whiskerRight, Category.assoc,
        whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])

/-- A map of left fibrations over `C` that is an equivalence on fibres gives an isomorphism
of the corresponding functors. -/
def leftFibrationHomotopyActionMapIso {q : E ⟶ C} {q' : E' ⟶ C} (hq : leftFibrations q)
    (hq' : leftFibrations q') (g : E ⟶ E') (hg : g ≫ q' = q)
    (h : ∀ y, IsIso ((Q).map (vertexFibreMap g hg y))) :
    (leftFibrationHomotopyAction hq).Iso (leftFibrationHomotopyAction hq') :=
  leftFibrationHomotopyActionIsoMk hq
    (fun y ↦ @asIso _ _ _ _ _ (h y) ≪≫ (leftFibrationHomotopyActionObjIso hq' y).symm)
    (fun y z ↦ by
      apply (cancel_mono (leftFibrationHomotopyActionObjIso hq' z).hom).1
      have hm := vertexFibreTransport_map hq hq' g hg y z
      simp only [Category.assoc, Iso.trans_hom, asIso_hom, Iso.symm_hom, Iso.inv_hom_id,
        Category.comp_id, comp_whiskerRight]
      rw [leftFibrationHomotopyAction_act, whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, geometricFibreTransport,
        geometricFibreTransport, Category.assoc, ← Functor.map_comp, hm, Functor.map_comp,
        μ_natural_left_assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The arrows with source `x` correspond to the functor `Map(x, -)`. -/
def fixedSourceHomotopyActionIso (x : C _⦋0⦌) :
    (leftFibrationHomotopyAction (leftFibrations_fixedSourceArrowsTarget x)).Iso
      (CovariantHomAction.homOutOf (V := SimplicialGeometricHomotopyCategory.{u}) (v C x)) :=
  leftFibrationHomotopyActionIsoMk _
    (fun y ↦ (Q).mapIso (fixedSourceTargetFiberIso x y) ≪≫ (ambientEnrichedHomIso x y).symm)
    (fun y z ↦
      conjugate_action _ _ _ (ambientEnrichedHomIso x y) (ambientEnrichedHomIso y z)
        (ambientEnrichedHomIso x z) (geometricCylinderPostcomposition x y z) _
        (geometricFibreTransport_fixedSource x y z) (ambientEnrichedHomIso_comp x y z))

end Functor

section Cotensor

/-- For a Kan complex `Y`, the image of `Y ^ A` in `H` is the internal Hom. -/
def geometricFunctionComplexIso (A Y : SSet.{u}) [Y.KanComplex] :
    (Q).obj ((ihom A).obj Y) ≅ (ihom ((Q).obj A)).obj ((Q).obj Y) :=
  have : IsIso (curry (geometricEvaluation A Y)) := by
    apply isIso_of_yoneda_map_bijective
    intro X
    constructor
    · intro f g h
      apply (bijective_whiskerLeft_geometricEvaluation A Y X).1
      apply MonoidalClosed.curry_injective
      simpa only [MonoidalClosed.curry_natural_left] using h
    · intro g
      obtain ⟨f, hf⟩ := (bijective_whiskerLeft_geometricEvaluation A Y X).2 (uncurry g)
      refine ⟨f, ?_⟩
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, uncurry_curry]
      exact hf
  asIso (curry (geometricEvaluation A Y))

theorem whiskerLeft_geometricFunctionComplexIso_ev (A Y : SSet.{u}) [Y.KanComplex] :
    (Q).obj A ◁ (geometricFunctionComplexIso A Y).hom ≫ (ihom.ev _).app _ =
      geometricEvaluation A Y := by
  change _ ◁ curry (geometricEvaluation A Y) ≫ _ = _
  rw [← MonoidalClosed.uncurry_eq, uncurry_curry]

variable {q : E ⟶ C} (hq : leftFibrations q)

private theorem uncurry_cotensorFibreIso {B : SSet.{u}} {y : C _⦋0⦌}
    (a : B ⟶ vertexFibre (leftFibrationCotensorProjection q K) y) :
    uncurry (a ≫ (leftFibrationCotensorFibreIso q K (SSet.const y)).hom) ≫
        vertexFibreInclusion q y =
      uncurry (a ≫ vertexFibreInclusion (leftFibrationCotensorProjection q K) y ≫
        cotensorFst q K) := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc,
    leftFibrationCotensorFibreIso_hom_fst]

/-- Transport in a cotensor is pointwise transport. -/
theorem vertexFibreTransport_cotensor (y z : C _⦋0⦌) :
    (Q).map (uncurry (vertexFibreTransport (leftFibrations_cotensor hq K) y z ≫
        (leftFibrationCotensorFibreIso q K (SSet.const z)).hom)) =
      (Q).map ((α_ _ _ _).inv ≫
        uncurry (leftFibrationCotensorFibreIso q K (SSet.const y)).hom ▷ _ ≫
          vertexFibreTransport hq y z) := by
  let hq' := leftFibrations_cotensor hq K
  let F := vertexFibre (leftFibrationCotensorProjection q K) y
  let M := cylinderMappingFiber y z
  let L := (VertexFibreTransport.nonempty hq' (fst F M) (snd _ _)).some
  let i (y : C _⦋0⦌) := (leftFibrationCotensorFibreIso q K (SSet.const y : Δ[0] ⟶ C)).hom
  let l : VertexFibreTransport q (uncurry (fst F M ≫ i y)) (snd K (F ⊗ M) ≫ snd F M) :=
    { lift := leftFibrationCotensorUncurryCylinder q L.lift
      target := by
        rw [leftFibrationCotensorUncurryCylinder_target q L.lift _ L.target,
          cylinderFamilyPrism_precomp]
      source := by
        rw [uncurry_cotensorFibreIso, ← Category.assoc (fst F M), ← L.source,
          leftFibrationCotensorUncurryCylinder]
        rw [← Category.assoc,
          show SSet.ι₀ ≫ (α_ K (F ⊗ M) (Δ[1] : SSet.{u})).hom = K ◁ SSet.ι₀ from rfl,
          ← MonoidalClosed.uncurry_natural_left, Category.assoc] }
  have hl : l.result = uncurry (L.result ≫ i z) := by
    apply vertexFibre_hom_ext
    rw [l.result_inclusion, uncurry_cotensorFibreIso, ← Category.assoc L.result,
      L.result_inclusion]
    change SSet.ι₁ ≫ leftFibrationCotensorUncurryCylinder q L.lift = _
    rw [leftFibrationCotensorUncurryCylinder]
    rw [← Category.assoc,
      show SSet.ι₁ ≫ (α_ K (F ⊗ M) (Δ[1] : SSet.{u})).hom = K ◁ SSet.ι₁ from rfl,
      ← MonoidalClosed.uncurry_natural_left, Category.assoc]
  have h := l.result_class hq
  rw [hl] at h
  refine h.trans (congrArg (Q).map ?_)
  rw [← Category.assoc (α_ _ _ _).inv]
  congr 1

variable [C.Quasicategory]

/-- Transport of fibres in terms of the action on the values. -/
theorem leftFibrationHomotopyActionObjIso_inv_act (y z : C _⦋0⦌) :
    (leftFibrationHomotopyActionObjIso hq y).inv ▷ _ ≫ _ ◁ (ambientEnrichedHomIso y z).inv ≫
        (leftFibrationHomotopyAction hq).act (v C y) (v C z) =
      geometricFibreTransport hq y z ≫ (leftFibrationHomotopyActionObjIso hq z).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, leftFibrationHomotopyAction_act,
    whisker_exchange_assoc, inv_hom_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [C.Quasicategory] in
private theorem geometricFibreTransport_cotensor (y z : C _⦋0⦌)
    [(vertexFibre q y).KanComplex] [(vertexFibre q z).KanComplex] :
    (Q).obj K ◁ (geometricFibreTransport (leftFibrations_cotensor hq K) y z ≫
        (Q).map (leftFibrationCotensorFibreIso q K (SSet.const z)).hom ≫
          (geometricFunctionComplexIso K (vertexFibre q z)).hom) ≫ (ihom.ev _).app _ =
      (α_ _ _ _).inv ≫
        ((Q).obj K ◁ ((Q).map (leftFibrationCotensorFibreIso q K (SSet.const y)).hom ≫
          (geometricFunctionComplexIso K (vertexFibre q y)).hom) ≫ (ihom.ev _).app _) ▷ _ ≫
        geometricFibreTransport hq y z := by
  have h := vertexFibreTransport_cotensor (K := K) hq y z
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_geometricFunctionComplexIso_ev]
  rw [whiskerLeft_map_geometricEvaluation, whiskerLeft_map_geometricEvaluation,
    geometricFibreTransport, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_right_assoc, ← Functor.map_comp, ← MonoidalClosed.uncurry_natural_left, h,
    geometricFibreTransport, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← Functor.map_comp, Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]

/-- The cotensor `q ^ K` over `C` corresponds to the functor `y ↦ [K, E_y]`. -/
def cotensorHomotopyActionIso (K : SSet.{u}) :
    (leftFibrationHomotopyAction (leftFibrations_cotensor hq K)).Iso
      ((leftFibrationHomotopyAction hq).cotensor ((Q).obj K)) :=
  have (y : C _⦋0⦌) : (vertexFibre q y).KanComplex := kanComplex_vertexFibre hq y
  leftFibrationHomotopyActionIsoMk _
    (fun y ↦ (Q).mapIso (leftFibrationCotensorFibreIso q K (SSet.const y)) ≪≫
      geometricFunctionComplexIso K (vertexFibre q y) ≪≫
      (ihom ((Q).obj K)).mapIso (leftFibrationHomotopyActionObjIso hq y).symm)
    (fun y z ↦ by
      have h := CovariantHomAction.comp_ihomMap_eq_cotensorAct ((Q).obj K)
        (leftFibrationHomotopyAction hq) (geometricFibreTransport_cotensor (K := K) hq y z)
        (leftFibrationHomotopyActionObjIso_inv_act hq y z)
      simp only [Category.assoc] at h
      simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc] using! h)

end Cotensor

section Undercategories

variable [C.Quasicategory]

/-- **HTT Notation 4.4.4.8.** The functor `F_p : hC ⟶ H` of a diagram `p : K ⟶ C`, which
corresponds to the left fibration `C_{p/} ⟶ C`. -/
@[expose] def undercategoryHomotopyAction (p : K ⟶ C) :
    CovariantHomAction H (SimplicialMap.homotopyEnrichment C) :=
  leftFibrationHomotopyAction ((isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection p))

/-- The functor `F_p` as an `H`-enriched functor. -/
@[expose] def undercategoryHomotopyFunctor (p : K ⟶ C) :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u} (SimplicialMap.homotopyEnrichment C)
      SimplicialGeometricHomotopyCategory.{u} :=
  covariantHomActionEquiv.symm (undercategoryHomotopyAction p)

/-- `F_p(Y)` is the fibre of `C_{p/}` over `Y`. -/
def undercategoryHomotopyActionObjIso (p : K ⟶ C) (y : C _⦋0⦌) :
    (undercategoryHomotopyAction p).obj (v C y) ≅
      (Q).obj (simplicialUndercategoryFiber p (SSet.const y)) :=
  leftFibrationHomotopyActionObjIso _ y

private theorem isIso_constantConeToCotensor (x y : C _⦋0⦌) :
    IsIso ((Q).map (vertexFibreMap (constantConeToCotensor (K := K) x).left
      (Over.w (constantConeToCotensor (K := K) x)) y)) := by
  have h := (covariantHEquivalences_iff_geometric_vertexFibres
    (constantConeToCotensor (K := K) x)
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    (leftFibrations_cotensor (leftFibrations_fixedSourceArrowsTarget x) K)).1
    (covariantHEquivalences_constantConeToCotensor x) (SSet.const y)
  have h' : ((Over.pullback (SSet.const y : Δ[0] ⟶ C)).map
      (constantConeToCotensor (K := K) x)).left =
      vertexFibreMap (constantConeToCotensor (K := K) x).left
        (Over.w (constantConeToCotensor (K := K) x)) y := by
    apply vertexFibre_hom_ext
    rw [vertexFibreMap_inclusion]
    exact pullback.lift_fst _ _ _
  rw [h'] at h
  exact Localization.inverts Q simplicialGeometricWeakEquivalences _ h

/-- For the constant diagram at `x`, the functor `F_p` is `Map(x, -) ^ [K]`, by an isomorphism
that commutes with the action of all mapping spaces of `C`. -/
def undercategoryHomotopyActionConstIso (K : SSet.{u}) (x : C _⦋0⦌) :
    (undercategoryHomotopyAction (SSet.const x : K ⟶ C)).Iso
      ((CovariantHomAction.homOutOf (V := SimplicialGeometricHomotopyCategory.{u})
        (v C x)).cotensor ((Q).obj K)) :=
  (leftFibrationHomotopyActionMapIso _
    (leftFibrations_cotensor (leftFibrations_fixedSourceArrowsTarget x) K)
    (constantConeToCotensor (K := K) x).left (Over.w _) (isIso_constantConeToCotensor x)).trans
    ((cotensorHomotopyActionIso _ K).trans ((fixedSourceHomotopyActionIso x).cotensor _))

/-- Evaluation of the cotensor by a point. -/
private def cotensorPointEvaluation (q : E ⟶ C) : leftFibrationCotensor q Δ[0] ⟶ E :=
  CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    uncurry (cotensorFst q Δ[0])

omit [C.Quasicategory] in
private theorem cotensorPointEvaluation_comp (q : E ⟶ C) :
    cotensorPointEvaluation q ≫ q = leftFibrationCotensorProjection q Δ[0] := by
  have h := (cotensorProbeEquiv q Δ[0] _ ⟨𝟙 _, rfl⟩).property
  change uncurry (𝟙 _ ≫ cotensorFst q Δ[0]) ≫ q = _ at h
  rw [Category.id_comp, Category.id_comp] at h
  rw [cotensorPointEvaluation, Category.assoc, h, lift_snd_assoc, Category.id_comp]

omit [C.Quasicategory] in
private theorem isIso_cotensorPointEvaluation (q : E ⟶ C) : IsIso (cotensorPointEvaluation q) := by
  have hs (X : SSet.{u}) : snd Δ[0] X ≫
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  let r : E ⟶ leftFibrationCotensor q Δ[0] := pullback.lift (curry (snd Δ[0] E)) q (by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, uncurry_curry, MonoidalClosed.uncurry_natural_left,
      uncurry_curry, whiskerLeft_snd])
  refine ⟨r, pullback.hom_ext ?_ ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, pullback.lift_fst, MonoidalClosed.uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd, cotensorPointEvaluation, ← Category.assoc, hs, Category.id_comp,
      Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, cotensorPointEvaluation_comp, Category.id_comp]
  · have hr : r ≫ cotensorFst q Δ[0] = curry (snd Δ[0] E) := pullback.lift_fst _ _ _
    rw [cotensorPointEvaluation, comp_lift_assoc, Category.comp_id,
      show CartesianMonoidalCategory.lift (r ≫ stdSimplex.isTerminalObj₀.from _) r =
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from E) (𝟙 E) ≫ Δ[0] ◁ r by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp],
      Category.assoc, ← MonoidalClosed.uncurry_natural_left, hr, uncurry_curry, lift_snd]

omit [C.Quasicategory] in
private theorem isIso_vertexFibreMap {q : E ⟶ C} {q' : E' ⟶ C} (g : E ⟶ E') (hg : g ≫ q' = q)
    [IsIso g] (y : C _⦋0⦌) : IsIso (vertexFibreMap g hg y) := by
  have hg' : inv g ≫ q = q' := by rw [← hg, IsIso.inv_hom_id_assoc]
  refine ⟨vertexFibreMap (inv g) hg' y, vertexFibre_hom_ext ?_, vertexFibre_hom_ext ?_⟩
  · rw [Category.assoc, vertexFibreMap_inclusion, vertexFibreMap_inclusion_assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, vertexFibreMap_inclusion, vertexFibreMap_inclusion_assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- For a vertex `x`, the functor `F_x` of `C_{x/} ⟶ C` is `Map(x, -)`. -/
def undercategoryHomotopyActionVertexIso (x : C _⦋0⦌) :
    (undercategoryHomotopyAction (SSet.const x : Δ[0] ⟶ C)).Iso
      (CovariantHomAction.homOutOf (V := SimplicialGeometricHomotopyCategory.{u}) (v C x)) :=
  let q := fixedSourceArrowsTarget x
  let hq := leftFibrations_fixedSourceArrowsTarget x
  (leftFibrationHomotopyActionMapIso _ (leftFibrations_cotensor hq Δ[0])
    (constantConeToCotensor (K := Δ[0]) x).left (Over.w _) (isIso_constantConeToCotensor x)).trans
    ((leftFibrationHomotopyActionMapIso _ hq (cotensorPointEvaluation q)
      (cotensorPointEvaluation_comp q) (fun y ↦
        have := isIso_cotensorPointEvaluation q
        have := isIso_vertexFibreMap (cotensorPointEvaluation q)
          (cotensorPointEvaluation_comp q) y
        inferInstance)).trans (fixedSourceHomotopyActionIso x))

/-- The functor `F_x` is corepresented by `x` and the point of `F_x(x)` that corresponds to the
identity. -/
theorem undercategoryHomotopyFunctor_vertex_isCorepresentedBy (x : C _⦋0⦌) :
    IsEnrichedCorepresentedBy (undercategoryHomotopyFunctor (SSet.const x : Δ[0] ⟶ C)) (v C x)
      (eId SimplicialGeometricHomotopyCategory.{u} (v C x) ≫
        ((undercategoryHomotopyActionVertexIso x).app (v C x)).inv) := by
  refine (isEnrichedCorepresentedBy_symm_iff _ _).2 ?_
  refine ((undercategoryHomotopyActionVertexIso x).isCorepresentedBy_comp_inv_iff _).2 ?_
  exact CovariantHomAction.homOutOf_isCorepresentedBy _

/-- For the constant diagram at `x`, the values of `F_p` are `Map(x, y) ^ [K]`. -/
def undercategoryHomotopyActionConstObjIso (K : SSet.{u}) (x y : C _⦋0⦌) :
    (undercategoryHomotopyAction (SSet.const x : K ⟶ C)).obj (v C y) ≅
      (ihom ((Q).obj K)).obj (homotopyMappingSpace C x y) :=
  (undercategoryHomotopyActionConstIso K x).app (v C y)

end Undercategories

end

end HigherToposTheory
