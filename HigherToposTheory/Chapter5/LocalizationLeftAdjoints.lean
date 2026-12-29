module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter5.AdjunctionComposition
public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Left adjoints on a localization

[HTT Proposition 5.5.4.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=502).
Precomposition with a given reflection onto the local objects embeds the
quasicategory of left adjoints. Its image is detected by the original arrows
defining the local objects.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.LocalizationLeftAdjoints

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "ho" => SSet.HomotopyCategory.homMk

variable {C D : SSet.{u}} {J : Type v}

private abbrev homMap {A B : SSet.{u}} (f : A ⟶ B) (x y : A _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

/-- Locality tests precomposition on the actual geometric mapping objects. -/
def IsLocal (S : J → ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) : Prop :=
  ∀ j, IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.mk' (SSet.yonedaEquiv (S j))))
    (SimplicialMap.homotopyEnrichmentVertex C z))

/-- The literal full subcategory of objects local for the specified arrows. -/
abbrev localObjects (S : J → ((Δ[1] : SSet.{u}) ⟶ C)) : C.Subcomplex :=
  fullSubcategory C fun z ↦ IsLocal S (SSet.HomotopyCategory.objEquiv z)

/-- A functor carries each of the specified arrows to an equivalence. -/
def Inverts (S : J → ((Δ[1] : SSet.{u}) ⟶ C)) (f : C ⟶ D) : Prop :=
  ∀ j, IsIso (ho ((Edge.mk' (SSet.yonedaEquiv (S j))).map f))

private theorem unitHom_precomp {F : C ⟶ D} {G : D ⟶ C}
    (η : AdjunctionUnitTransformation F G) {a b : C _⦋0⦌} (e : Edge a b) (y : D _⦋0⦌) :
    preHom (eEdge (e.map F)) (eVertex D y) ≫ η.geometricHomMap a y =
      η.geometricHomMap b y ≫ preHom (eEdge e) (eVertex C (G.app (op ⦋0⦌) y)) := by
  let z := eVertex C (G.app (op ⦋0⦌) y)
  have hc : eEdge e ≫ eEdge (η.component b) =
      eEdge (η.component a) ≫ eEdge ((e.map F).map G) := by
    let T := η.toSimplicialObjectHomotopy
    have h := (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy T e)).trans
      (eEdge_comp (Edge.CompStruct.ofSimplicialObjectHomotopy' T e)).symm
    have hid : e.map (𝟙 C) = e := Edge.ext rfl
    have hcomp : e.map (F ≫ G) = (e.map F).map G := Edge.ext rfl
    simpa only [hid, hcomp, T, AdjunctionUnitTransformation.component] using h
  have hp := congrArg (preHom · z) hc
  rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp] at hp
  rw [AdjunctionUnitTransformation.geometricHomMap_eq, AdjunctionUnitTransformation.geometricHomMap_eq]
  change preHom (eEdge (e.map F)) (eVertex D y) ≫
      homMap G (F.app (op ⦋0⦌) a) y ≫ preHom (eEdge (η.component a)) z =
    (homMap G (F.app (op ⦋0⦌) b) y ≫ preHom (eEdge (η.component b)) z) ≫ preHom (eEdge e) z
  rw [← Category.assoc, preHom_map G, Category.assoc, ← hp, Category.assoc]

private theorem isIso_map_edge_iff_preHom_rightAdjoint [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint F G)
    {a b : C _⦋0⦌} (e : Edge a b) :
    IsIso (ho (e.map F)) ↔
      ∀ y : D _⦋0⦌, IsIso (preHom (eEdge e) (eVertex C (G.app (op ⦋0⦌) y))) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 adj
  have isoAt (y : D _⦋0⦌) :
      IsIso (preHom (eEdge (e.map F)) (eVertex D y)) ↔
        IsIso (preHom (eEdge e) (eVertex C (G.app (op ⦋0⦌) y))) := by
    let := η.isIso_geometricHomMap hη a y
    let := η.isIso_geometricHomMap hη b y
    rw [← isIso_comp_right_iff _ (η.geometricHomMap a y), unitHom_precomp η e y,
      isIso_comp_left_iff]
  constructor
  · intro he y
    let := (isIso_eEdge_iff (e.map F)).2 he
    exact (isoAt y).1 (isIso_preHom _ _)
  · intro he
    let := (isoAt (F.app (op ⦋0⦌) a)).2 (he _)
    let := (isoAt (F.app (op ⦋0⦌) b)).2 (he _)
    exact (isIso_eEdge_iff (e.map F)).1 (isIso_of_preHom _)

private theorem local_rightAdjoint [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint F G)
    {S : J → ((Δ[1] : SSet.{u}) ⟶ C)} (hF : Inverts S F) (y : D _⦋0⦌) :
    IsLocal S (G.app (op ⦋0⦌) y) :=
  fun j ↦ (isIso_map_edge_iff_preHom_rightAdjoint adj _).1 (hF j) y

variable {S : J → ((Δ[1] : SSet.{u}) ⟶ C)}

/-- The original inclusion of the local objects. -/
abbrev inclusion (S : J → ((Δ[1] : SSet.{u}) ⟶ C)) := (localObjects S).ι

private theorem local_vertex (x : (localObjects S : SSet.{u}) _⦋0⦌) :
    IsLocal S ((inclusion S).app (op ⦋0⦌) x) :=
  (mem_fullSubcategory_obj_zero _ _).1 x.property

private theorem unit_restriction_range {F : C ⟶ D} {G : D ⟶ (localObjects S : SSet.{u})}
    (η : AdjunctionUnitTransformation F (G ≫ inclusion S)) :
    Subcomplex.range (((inclusion S) ▷ (Δ[1] : SSet.{u})) ≫ η.h) ≤ localObjects S := by
  let i := inclusion S
  let T := (i ▷ (Δ[1] : SSet.{u})) ≫ η.h
  have h₀ : SSet.ι₀ ≫ T = i := by
    change IntervalCorrespondence.intervalFace _ 0 ≫ _ = _
    rw [← Category.assoc, intervalFace_comp_whiskerRight, Category.assoc]
    change i ≫ SSet.ι₀ ≫ η.h = i
    rw [η.h₀, Category.comp_id]
  have h₁ : SSet.ι₁ ≫ T = (i ≫ F ≫ G) ≫ i := by
    change IntervalCorrespondence.intervalFace _ 1 ≫ _ = _
    rw [← Category.assoc, intervalFace_comp_whiskerRight, Category.assoc]
    change i ≫ SSet.ι₁ ≫ η.h = _
    rw [η.h₁, Category.assoc, Category.assoc]
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨x, k⟩
  change IsLocal S (T.app (op ⦋0⦌) (x, k))
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases j
  · have hx := congrArg (fun h : (localObjects S : SSet.{u}) ⟶ C ↦ h.app (op ⦋0⦌) x) h₀
    change T.app (op ⦋0⦌) (x, SSet.stdSimplex.obj₀Equiv.symm 0) = i.app (op ⦋0⦌) x at hx
    exact hx.symm ▸ local_vertex x
  · have hx := congrArg (fun h : (localObjects S : SSet.{u}) ⟶ C ↦ h.app (op ⦋0⦌) x) h₁
    change T.app (op ⦋0⦌) (x, SSet.stdSimplex.obj₀Equiv.symm 1) =
      i.app (op ⦋0⦌) ((i ≫ F ≫ G).app (op ⦋0⦌) x) at hx
    exact hx.symm ▸ local_vertex _

private theorem restrict_leftAdjoint [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ (localObjects S : SSet.{u})}
    (adj : IsQuasicategoryLeftAdjoint F (G ≫ inclusion S)) :
    IsQuasicategoryLeftAdjoint (inclusion S ≫ F) G := by
  let i := inclusion S
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F (G ≫ i)).1 adj
  let T := Subcomplex.lift ((i ▷ (Δ[1] : SSet.{u})) ≫ η.h) (unit_restriction_range η)
  have hT : T ≫ i = (i ▷ (Δ[1] : SSet.{u})) ≫ η.h := Subcomplex.lift_ι _ _
  have h₀ : SSet.ι₀ ≫ T = 𝟙 _ := by
    apply (cancel_mono i).1
    rw [Category.assoc, hT, Category.id_comp, ← Category.assoc]
    change (IntervalCorrespondence.intervalFace _ 0 ≫ (i ▷ (Δ[1] : SSet.{u}))) ≫ η.h = _
    rw [intervalFace_comp_whiskerRight, Category.assoc]
    change i ≫ SSet.ι₀ ≫ η.h = _
    rw [η.h₀, Category.comp_id]
  have h₁ : SSet.ι₁ ≫ T = (i ≫ F) ≫ G := by
    apply (cancel_mono i).1
    rw [Category.assoc, hT, ← Category.assoc]
    change (IntervalCorrespondence.intervalFace _ 1 ≫ (i ▷ (Δ[1] : SSet.{u}))) ≫ η.h = _
    rw [intervalFace_comp_whiskerRight, Category.assoc]
    change i ≫ SSet.ι₁ ≫ η.h = _
    rw [η.h₁, Category.assoc, Category.assoc]
  let η' : AdjunctionUnitTransformation (i ≫ F) G := simplicialHomotopyOfCylinder T h₀ h₁
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
  refine ⟨η', (AdjunctionUnitTransformation.isUnit_iff_isIso_geometricHomMap η').2 ?_⟩
  intro x y
  have hcomp : (η'.component x).map i = η.component (i.app (op ⦋0⦌) x) := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η'.component_yoneda, η.component_yoneda]
    rw [Category.assoc]
    change IntervalCorrespondence.intervalEdge x ≫ T ≫ i = _
    rw [hT]
    exact vertexEvaluation_whiskerRight x i η.h
  let := η.isIso_geometricHomMap hη (i.app (op ⦋0⦌) x) y
  let := isIso_hMap_of_fullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x (G.app (op ⦋0⦌) y)
  have hm : η'.geometricHomMap x y ≫ homMap i x (G.app (op ⦋0⦌) y) =
      η.geometricHomMap (i.app (op ⦋0⦌) x) y := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq, AdjunctionUnitTransformation.geometricHomMap_eq]
    change (homMap G ((i ≫ F).app (op ⦋0⦌) x) y ≫
        preHom (eEdge (η'.component x)) (eVertex _ (G.app (op ⦋0⦌) y))) ≫
      homMap i x (G.app (op ⦋0⦌) y) = _
    rw [Category.assoc, preHom_map, hcomp, ← Category.assoc]
    exact congrArg (· ≫ _) (homotopyHomMap_comp G i (G ≫ i) rfl rfl rfl rfl rfl rfl rfl)
  exact (isIso_comp_right_iff _ (homMap i x (G.app (op ⦋0⦌) y))).1 (hm.symm ▸ inferInstance)

variable {L : C ⟶ (localObjects S : SSet.{u})}

/-- The supplied reflection inverts each original arrow defining locality. -/
theorem inverts_of_reflection [C.Quasicategory] (adj : IsQuasicategoryLeftAdjoint L (inclusion S)) :
    Inverts S L := by
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  intro j
  exact (isIso_map_edge_iff_preHom_rightAdjoint adj _).2 fun x ↦ local_vertex x j

private theorem invertsLocalizationEdges_of_inverts [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) {F : C ⟶ D} {G : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint F G) (hF : Inverts S F) :
    InvertsLocalizationEdges L F := by
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  intro a b e he
  apply (isIso_map_edge_iff_preHom_rightAdjoint adj e).2
  intro y
  let z : (localObjects S : SSet.{u}) _⦋0⦌ := ⟨G.app (op ⦋0⦌) y,
    (mem_fullSubcategory_obj_zero _ _).2 (local_rightAdjoint adj hF y)⟩
  exact (isIso_map_edge_iff_preHom_rightAdjoint hL e).1 he z

private theorem homotopic_precomp_restriction [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) {F : C ⟶ D}
    (hF : InvertsLocalizationEdges L F) :
    AreHomotopic F (L ≫ (inclusion S ≫ F)) := by
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L (inclusion S)).1 hL
  let W := η.h ≫ F
  have h₀ : SSet.ι₀ ≫ W = F := by
    change SSet.ι₀ ≫ (η.h ≫ F) = F
    rw [← Category.assoc, η.h₀, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ W = L ≫ (inclusion S ≫ F) := by
    change SSet.ι₁ ≫ (η.h ≫ F) = _
    rw [← Category.assoc, η.h₁, Category.assoc]
  have hW : IsEquivalenceCylinder W := (isEquivalenceCylinder_iff W).2 fun x ↦ by
    have he : ((η.component x).map F).edge = cylinderEdge W x := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η.component_yoneda, cylinderEdge,
        Equiv.symm_apply_apply, Category.assoc]
    rw [← he]
    exact (isIso_homMk_iff_same_edge _).2
      (hF (η.component x) (unit_inverted_by_localization η hη (isFullyFaithful_fullSubcategory_ι _) x))
  apply (areHomotopic_iff_exists_equivalenceEdge F (L ≫ (inclusion S ≫ F))).2
  refine ⟨SSet.yonedaEquiv (curry W), ?_, ?_, hW⟩
  · have hx := cylinder_endpoint_vertex W 1
    change _ = functionSpaceVertexEquiv C D (SSet.ι₀ ≫ W) at hx
    rw [h₀] at hx
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact hx
  · have hx := cylinder_endpoint_vertex W 0
    change _ = functionSpaceVertexEquiv C D (SSet.ι₁ ≫ W) at hx
    rw [h₁] at hx
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact hx

/-- An inverting left adjoint descends as the actual restriction to the local
objects. Its comparison to precomposition is the image of the given unit. -/
theorem exists_rightAdjoint_restriction_of_inverts [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) {F : C ⟶ D} {G : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint F G) (hF : Inverts S F) :
    (∃ G' : D ⟶ (localObjects S : SSet.{u}),
      IsQuasicategoryLeftAdjoint (inclusion S ≫ F) G' ∧ G' ≫ inclusion S = G) ∧
      AreHomotopic F (L ≫ (inclusion S ≫ F)) := by
  let G' : D ⟶ (localObjects S : SSet.{u}) :=
    Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ G fun y ↦
      show IsLocal S (G.app (op ⦋0⦌) y) from local_rightAdjoint adj hF y)
  have hG : G' ≫ inclusion S = G := Subcomplex.lift_ι _ _
  exact ⟨⟨G', restrict_leftAdjoint (hG.symm ▸ adj), hG⟩,
    homotopic_precomp_restriction hL (invertsLocalizationEdges_of_inverts hL adj hF)⟩

/-- The original functor represented by a vertex of the full subcategory
of left adjoints. -/
abbrev leftFunctor {A B : SSet.{u}} (x : (FunLeft A B : SSet.{u}) _⦋0⦌) : A ⟶ B :=
  (functionSpaceVertexEquiv A B).symm x.val

/-- The defining right-adjoint condition of a vertex of `FunLeft`. -/
theorem leftFunctor_hasRightAdjoint {A B : SSet.{u}} (x : (FunLeft A B : SSet.{u}) _⦋0⦌) :
    ∃ g : B ⟶ A, IsQuasicategoryLeftAdjoint (leftFunctor x) g := by
  have hx := (mem_fullSubcategory_obj_zero _ _).1 x.property
  change ∃ g : B ⟶ A, IsQuasicategoryLeftAdjoint (functorSimplicialSetVertexEquiv A B x.val) g at hx
  have h : functorSimplicialSetVertexEquiv A B x.val = leftFunctor x := by
    apply (functorSimplicialSetVertexEquiv A B).symm.injective
    calc
      _ = x.val := Equiv.symm_apply_apply _ _
      _ = functionSpaceVertexEquiv A B (leftFunctor x) := (Equiv.apply_symm_apply _ _).symm
      _ = _ := (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv A B _).symm
  exact h ▸ hx

/-- The vertex of `FunLeft` defined by a given left adjoint and its adjunction. -/
def leftAdjointVertex {A B : SSet.{u}} (f : A ⟶ B) {g : B ⟶ A}
    (adj : IsQuasicategoryLeftAdjoint f g) : (FunLeft A B : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv A B f, (mem_fullSubcategory_obj_zero _ _).2
    ⟨g, by
      change IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv A B (functionSpaceVertexEquiv A B f)) g
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
      exact adj⟩⟩

/-- The literal precomposition map restricted to the actual left-adjoint
functor quasicategories. -/
def precomposition [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) :
    (FunLeft (localObjects S : SSet.{u}) D : SSet.{u}) ⟶ (FunLeft C D : SSet.{u}) := by
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := (FunLeft (localObjects S : SSet.{u}) D).ι ≫ (pre L).app D
  refine Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ p fun x ↦ ?_)
  obtain ⟨g, hg⟩ := leftFunctor_hasRightAdjoint x
  have hv : p.app (op ⦋0⦌) x = functionSpaceVertexEquiv C D (L ≫ leftFunctor x) := by
    change ((pre L).app D).app (op ⦋0⦌) x.val = _
    rw [← functionSpaceVertexEquiv_pre, leftFunctor, Equiv.apply_symm_apply]
  rw [hv]
  exact (mem_fullSubcategory_obj_zero _ _).1
    (leftAdjointVertex (L ≫ leftFunctor x)
      (isQuasicategoryLeftAdjoint_comp L (leftFunctor x) (inclusion S) g hL hg)).property

@[reassoc (attr := simp)]
theorem precomposition_ι [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) :
    precomposition hL ≫ (FunLeft C D).ι =
      (FunLeft (localObjects S : SSet.{u}) D).ι ≫ (pre L).app D := by
  unfold precomposition
  exact Subcomplex.lift_ι _ _

private theorem leftFunctor_precomposition [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) (x : (FunLeft (localObjects S : SSet.{u}) D : SSet.{u}) _⦋0⦌) :
    leftFunctor ((precomposition hL).app (op ⦋0⦌) x) = L ≫ leftFunctor x := by
  apply (functionSpaceVertexEquiv C D).injective
  rw [leftFunctor, Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, leftFunctor, Equiv.apply_symm_apply]
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) x) (precomposition_ι hL)

/-- Precomposition with the supplied reflection is fully faithful on the
original quasicategories of left adjoints. -/
theorem precomposition_isFullyFaithful [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S)) :
    SimplicialMap.IsFullyFaithful (precomposition hL (D := D)) := by
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := precomposition hL (D := D)
  let i := (FunLeft (localObjects S : SSet.{u}) D).ι
  let j := (FunLeft C D).ι
  let q : functorSimplicialSet (localObjects S : SSet.{u}) D ⟶ functorSimplicialSet C D :=
    (pre L).app D
  let : (functorSimplicialSet (localObjects S : SSet.{u}) D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLoc : IsLocalizationFunctor L := ⟨inclusion S, hL, isFullyFaithful_fullSubcategory_ι _⟩
  apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory p).2
  intro x y
  let := isIso_hMap_of_fullyFaithful i (isFullyFaithful_fullSubcategory_ι _) x y
  let := isIso_hMap_of_fullyFaithful q (hLoc.precomposition_isFullyFaithful D)
    (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)
  let := isIso_hMap_of_fullyFaithful j (isFullyFaithful_fullSubcategory_ι _)
    (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have hcomp : IsIso (homMap (p ≫ j) x y) := by
    rw [show p ≫ j = i ≫ q from precomposition_ι hL]
    have hi : homMap i x y ≫ homMap q (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y) =
        homMap (i ≫ q) x y :=
      homotopyHomMap_comp i q (i ≫ q) rfl rfl rfl rfl rfl rfl rfl
    rw [← hi]
    infer_instance
  have he : homMap p x y ≫ homMap j (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y) =
      homMap (p ≫ j) x y :=
    homotopyHomMap_comp p j (p ≫ j) rfl rfl rfl rfl rfl rfl rfl
  exact (isIso_comp_right_iff (homMap p x y) _).1 (he.symm ▸ hcomp)

private theorem leftFunctor_homotopic_iff {A B : SSet.{u}} [B.Quasicategory]
    (x y : (FunLeft A B : SSet.{u}) _⦋0⦌) :
    AreHomotopic (leftFunctor x) (leftFunctor y) ↔
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hi : SimplicialMap.IsFullyFaithful (FunLeft A B).ι := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hi.ordinary
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  change Quotient.mk _ (HomotopyCategory.mk (functionSpaceVertexEquiv A B (leftFunctor x))) =
    Quotient.mk _ (HomotopyCategory.mk (functionSpaceVertexEquiv A B (leftFunctor y))) ↔ _
  simp only [leftFunctor, Equiv.apply_symm_apply]
  exact ⟨fun h ↦ ⟨ff.preimageIso (Quotient.exact h).some⟩,
    fun ⟨e⟩ ↦ Quotient.sound ⟨(mapHomotopyCategory (FunLeft A B).ι).mapIso e⟩⟩

/-- HTT Proposition 5.5.4.20. The essential image of the actual fully faithful
precomposition on left adjoints is exactly the left adjoints inverting the
specified original arrows. -/
theorem mem_essImage_precomposition_iff [C.Quasicategory] [D.Quasicategory]
    (hL : IsQuasicategoryLeftAdjoint L (inclusion S))
    (x : (FunLeft C D : SSet.{u}) _⦋0⦌) :
    (mapHomotopyCategory (precomposition hL (D := D))).essImage (HomotopyCategory.mk x) ↔
      Inverts S (leftFunctor x) := by
  let : (localObjects S : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      have he := (leftFunctor_homotopic_iff ((precomposition hL).app (op ⦋0⦌) y) x).2 ⟨e⟩
      rw [leftFunctor_precomposition] at he
      have ht := invertsLocalizationEdges_of_homotopic (inverts_precomposition L _) he
      exact fun j ↦ ht _ (inverts_of_reflection hL j)
  · intro hx
    obtain ⟨g, hg⟩ := leftFunctor_hasRightAdjoint x
    obtain ⟨⟨g', hg', _⟩, he⟩ := exists_rightAdjoint_restriction_of_inverts hL hg hx
    let y := leftAdjointVertex _ hg'
    refine ⟨HomotopyCategory.mk y,
      (leftFunctor_homotopic_iff ((precomposition hL).app (op ⦋0⦌) y) x).1 ?_⟩
    rw [leftFunctor_precomposition]
    change AreHomotopic (L ≫ (functionSpaceVertexEquiv _ _).symm
      (functionSpaceVertexEquiv _ _ (inclusion S ≫ leftFunctor x))) (leftFunctor x)
    rw [Equiv.symm_apply_apply]
    exact he.symm

end

end HigherToposTheory.LocalizationLeftAdjoints
