module

public import HigherToposTheory.Chapter5.RealizedCoherentBoundary
import all HigherToposTheory.Chapter5.RealizedCoherentBoundary
import all HigherToposTheory.Chapter2.NCategoryTruncation
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic

/-!
# Strict boundary fillers in the coherent nerve

[HTT Lemma 5.4.1.1, April 9, 2017, printed p. 419](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437)
starts with a correspondence between simplicial fillers of a fixed simplex boundary
in the coherent nerve and fillers of the induced cubical boundary in the endpoint
mapping simplicial set. We prove this strict correspondence in every positive
simplex dimension.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CoherentNerveBoundaryFillers

open CoherentBoundary RealizedCoherentBoundary

noncomputable section

variable {m : ℕ} {D : SmallSimplicialCategory.{u}}

local notation "N" => simplicialNerveFunctor.obj D

/-- The vertex with label `j` in the boundary of the positive-dimensional standard simplex. -/
def boundaryPoint (m : ℕ) (j : Fin (m + 2)) : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := by
  let v := stdSimplex.obj₀Equiv.{u}.symm j
  refine ⟨v, (mem_boundary_iff_notMem_range v).mpr ?_⟩
  obtain ⟨k, hk⟩ := exists_ne j
  refine ⟨k, ?_⟩
  rintro ⟨i, hi⟩
  have hi₀ : i = 0 := Fin.eq_zero i
  subst i
  exact hk hi.symm

/-- The boundary chart's designated objects are the images of the actual boundary vertices. -/
theorem boundaryVertex_eq_unitVertex (m : ℕ) (j : Fin (m + 2)) :
    boundaryVertex.{u} m j = EndpointChain.unitVertex (boundaryPoint m j) := by
  let e := coherentBoundaryModelIso.{u} m
  have h := fromCoherentBoundary_unitVertex m (boundaryPoint.{u} m j)
  have hLabel : (boundaryPoint.{u} m j).val 0 = j := stdSimplex.obj₀Equiv.{u}.apply_symm_apply j
  rw [hLabel] at h
  calc
    boundaryVertex m j = e.inv.obj (e.hom.obj (EndpointChain.unitVertex (boundaryPoint m j))) :=
      congrArg e.inv.obj h.symm
    _ = _ := congrArg (fun F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶
      coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ↦
      F.obj (EndpointChain.unitVertex (boundaryPoint m j)))
      e.hom_inv_id

/-- The coherent realization adjunct of the fixed boundary map. -/
abbrev boundaryAdjunct (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :=
  (coherentRealizationAdjunction.homEquiv _ _).symm f₀

/-- Evaluating the fixed boundary at a vertex gives the corresponding adjunct object. -/
theorem boundaryAdjunct_obj (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (j : Fin (m + 2)) :
    (boundaryAdjunct f₀).obj (boundaryVertex m j) =
      (f₀.app (op ⦋0⦌) (boundaryPoint m j)).obj ⟨⟨0⟩⟩ := by
  rw [boundaryVertex_eq_unitVertex]
  have h : coherentRealizationAdjunction.unit.app (∂Δ[m + 1]) ≫
      simplicialNerveFunctor.map (boundaryAdjunct f₀) = f₀ :=
    ((coherentRealizationAdjunction.homEquiv_unit _ _ (boundaryAdjunct f₀)).symm.trans
      (Equiv.apply_symm_apply _ _))
  exact congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ D ↦ F.obj ⟨⟨0⟩⟩)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (boundaryPoint m j))

/-- The mapping simplicial set between the first and last vertices of the fixed boundary map. -/
abbrev endpointHom (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) : SSet.{u} :=
  (boundaryAdjunct f₀).obj (boundaryVertex m 0) ⟶[SSet.{u}]
    (boundaryAdjunct f₀).obj (boundaryVertex m (Fin.last (m + 1)))

/-- The fixed cubical boundary map induced by the coherent adjunct of the boundary. -/
def endpointBoundaryMap (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :
    (simplicialCubeBoundary m : SSet.{u}) ⟶ endpointHom f₀ :=
  (boundaryHomIso m).inv ≫ (boundaryAdjunct f₀).map
    (boundaryVertex m 0) (boundaryVertex m (Fin.last (m + 1)))

/-- Fillers of the fixed boundary in the actual coherent nerve. -/
abbrev NerveFillers (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :=
  {f : (Δ[m + 1] : SSet.{u}) ⟶ N // (boundary (m + 1)).ι ≫ f = f₀}

/-- Fillers of the induced boundary in the endpoint mapping simplicial set. -/
abbrev CubeFillers (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :=
  {g : simplicialCube.{u} m ⟶ endpointHom f₀ //
    (simplicialCubeBoundary m).ι ≫ g = endpointBoundaryMap f₀}

private abbrev RealizationFillers (F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D) :=
  {G : coherentRealization.obj (Δ[m + 1] : SSet.{u}) ⟶ D // inclusion m ≫ G = F}

/-- Coherent realization carries the restriction equation to the restriction of adjuncts. -/
theorem adjunct_restrict (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f : NerveFillers f₀) :
    inclusion m ≫ (coherentRealizationAdjunction.homEquiv _ _).symm f.val = boundaryAdjunct f₀ := by
  rw [← coherentRealizationAdjunction.homEquiv_naturality_left_symm, f.prop]

private def adjunctEquiv (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :
    NerveFillers f₀ ≃ RealizationFillers (boundaryAdjunct f₀) :=
  (coherentRealizationAdjunction.homEquiv _ _).symm.subtypeEquiv fun f ↦ by
    rw [← coherentRealizationAdjunction.homEquiv_naturality_left_symm]
    exact (coherentRealizationAdjunction.homEquiv _ _).symm.injective.eq_iff.symm

private abbrev homCongr {A B : SmallSimplicialCategory.{u}} (a b : A) {F G : A ⟶ B}
    (h : F = G) :=
  congrArg (fun P : A ⟶ B ↦ P.obj a ⟶[SSet.{u}] P.obj b) h

private def realizationEndpointMap (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N)
    (G : RealizationFillers (boundaryAdjunct f₀)) : CubeFillers f₀ := by
  let a := boundaryVertex.{u} m 0
  let b := boundaryVertex.{u} m (Fin.last (m + 1))
  refine ⟨(simplexHomIso m).inv ≫ G.val.map ((inclusion m).obj a) ((inclusion m).obj b) ≫
    eqToHom (homCongr a b G.prop), ?_⟩
  apply (cancel_epi (boundaryHomIso m).hom).mp
  rw [← Category.assoc, boundaryHomIso_ι, Category.assoc, Iso.hom_inv_id_assoc]
  change _ = (boundaryHomIso m).hom ≫ (boundaryHomIso m).inv ≫ (boundaryAdjunct f₀).map a b
  rw [Iso.hom_inv_id_assoc, ← Category.assoc]
  exact map_eq_of_eq G.prop a b

/-- Restriction to the endpoint Hom of the actual coherent adjunct, in the full cube chart. -/
def endpointFiller (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f : NerveFillers f₀) :
    CubeFillers f₀ :=
  realizationEndpointMap f₀ (adjunctEquiv f₀ f)

/-- The map of the actual coherent adjunct in the cube chart, with its endpoint transport. -/
theorem endpointFiller_val (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f : NerveFillers f₀) :
    let a := boundaryVertex.{u} m 0
    let b := boundaryVertex.{u} m (Fin.last (m + 1))
    let G := (coherentRealizationAdjunction.homEquiv _ _).symm f.val
    (endpointFiller f₀ f).val = (simplexHomIso m).inv ≫
      G.map ((inclusion m).obj a) ((inclusion m).obj b) ≫
      eqToHom (congrArg
        (fun F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D ↦
          F.obj a ⟶[SSet.{u}] F.obj b) (adjunct_restrict f₀ f)) := by
  unfold endpointFiller adjunctEquiv realizationEndpointMap
  rfl

private theorem map_transport {A B : SmallSimplicialCategory.{u}} (G : A ⟶ B)
    {a a' b b' : A} (ha : a = a') (hb : b = b') :
    eqToHom (congrArg₂ (fun x y : A ↦ x ⟶[SSet.{u}] y) ha hb) ≫ G.map a' b' =
      G.map a b ≫ eqToHom (congrArg₂ (fun x y : A ↦ G.obj x ⟶[SSet.{u}] G.obj y) ha hb) := by
  subst a' b'
  simp

private abbrev simplexChart (m : ℕ) := coherentRealizationStdSimplexIso.{u}.app ⦋m + 1⦌

private abbrev modelBase (F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D) :=
  (coherentBoundaryModelIso.{u} m).inv ≫ F

private theorem restrict_of_model
    {F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D}
    {G : cosimplicialThickening.obj ⦋m + 1⦌ ⟶ D} (hG : pathInclusion m ≫ G = modelBase F) :
    inclusion m ≫ (simplexChart m).hom ≫ G = F := by
  rw [← Category.assoc, ← fromCoherentBoundary_comp, Category.assoc, hG]
  exact (coherentBoundaryModelIso m).hom_inv_id_assoc F

private theorem restrict_to_model
    {F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D}
    {G : coherentRealization.obj (Δ[m + 1] : SSet.{u}) ⟶ D} (hG : inclusion m ≫ G = F) :
    pathInclusion m ≫ (simplexChart m).inv ≫ G = modelBase F := by
  change pathInclusion m ≫ (simplexChart m).inv ≫ G =
    (coherentBoundaryModelIso m).inv ≫ F
  rw [← pathModel_inclusion, coherentBoundaryToThickening, Category.assoc, Category.assoc]
  exact congrArg ((coherentBoundaryModelIso m).inv ≫ ·)
    (congrArg (inclusion m ≫ ·) ((simplexChart m).hom_inv_id_assoc G) |>.trans hG)

private abbrev firstModelVertex (m : ℕ) : pathModel.{u} m := ⟨⊥⟩
private abbrev lastModelVertex (m : ℕ) : pathModel.{u} m := ⟨⊤⟩

set_option backward.isDefEq.respectTransparency false in
private theorem realizationEndpointMap_model (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N)
    {G : cosimplicialThickening.obj ⦋m + 1⦌ ⟶ D}
    (hG : pathInclusion m ≫ G = modelBase (boundaryAdjunct f₀)) :
    (realizationEndpointMap f₀ ⟨(simplexChart m).hom ≫ G, restrict_of_model hG⟩).val =
      (endpointCubeIso m).inv ≫ G.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hG) := by
  let a := boundaryVertex.{u} m 0
  let b := boundaryVertex.{u} m (Fin.last (m + 1))
  let e := simplexChart.{u} m
  have ha : e.hom.obj ((inclusion m).obj a) = ⟨⊥⟩ := boundaryVertex_label m 0
  have hb : e.hom.obj ((inclusion m).obj b) = ⟨⊤⟩ := boundaryVertex_label m (Fin.last (m + 1))
  apply (cancel_epi (simplexHomIso m).hom).mp
  change (simplexHomIso m).hom ≫ (simplexHomIso m).inv ≫
    (e.hom.map _ _ ≫ G.map _ _) ≫ eqToHom (homCongr a b (restrict_of_model hG)) =
    (simplexHomIso m).hom ≫ (endpointCubeIso m).inv ≫
      G.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hG)
  rw [Iso.hom_inv_id_assoc]
  simp only [simplexHomIso, Iso.trans_hom, asIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  change e.hom.map _ _ ≫ G.map _ _ ≫ eqToHom (homCongr a b (restrict_of_model hG)) =
    e.hom.map _ _ ≫ eqToHom (congrArg₂ (fun x y : cosimplicialThickening.obj ⦋m + 1⦌ ↦
      x ⟶[SSet.{u}] y) ha hb) ≫ G.map ⟨⊥⟩ ⟨⊤⟩ ≫
      eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hG)
  rw [← Category.assoc (eqToHom _) (G.map ⟨⊥⟩ ⟨⊤⟩), map_transport G ha hb,
    Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem model_ext {P : pathModel.{u} m ⟶ D}
    {G H : cosimplicialThickening.obj ⦋m + 1⦌ ⟶ D}
    (hG : pathInclusion m ≫ G = P) (hH : pathInclusion m ≫ H = P)
    (h₀ : G.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hG) =
      H.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hH)) : G = H := by
  have h := hG.trans hH.symm
  have hObj (a : cosimplicialThickening.obj ⦋m + 1⦌) : G.obj a = H.obj a :=
    congrArg (fun F : pathModel m ⟶ D ↦ F.obj ⟨a.as⟩) h
  refine EnrichedFunctor.ext _ hObj (fun ⟨a⟩ ⟨b⟩ ↦ ?_)
  by_cases he : a = ⊥ ∧ b = ⊤
  · obtain ⟨rfl, rfl⟩ := he
    apply (cancel_mono (eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hH))).mp
    rw [Category.assoc, eqToHom_trans]
    exact h₀
  · let := TauCeti.isIso_hornHom_ι (⊥ : Vertices.{u} m) he
    apply (cancel_epi (TauCeti.hornHom (⊥ : Vertices.{u} m) a b).ι).mp
    rw [← Category.assoc]
    exact map_eq_of_eq h ⟨a⟩ ⟨b⟩

set_option backward.isDefEq.respectTransparency false in
private theorem realizationEndpointMap_bijective (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) :
    Function.Bijective (realizationEndpointMap f₀) := by
  constructor
  · intro ⟨G, hG⟩ ⟨H, hH⟩ h
    let e := simplexChart.{u} m
    have hG' := restrict_to_model hG
    have hH' := restrict_to_model hH
    have normalize (T : RealizationFillers (boundaryAdjunct f₀)) :
        (⟨e.hom ≫ e.inv ≫ T.val, restrict_of_model (restrict_to_model T.prop)⟩ :
          RealizationFillers (boundaryAdjunct f₀)) = T :=
      Subtype.ext (e.hom_inv_id_assoc T.val)
    have hv := congrArg Subtype.val h
    change (realizationEndpointMap f₀ ⟨G, hG⟩).val =
      (realizationEndpointMap f₀ ⟨H, hH⟩).val at hv
    rw [← normalize ⟨G, hG⟩, ← normalize ⟨H, hH⟩,
      realizationEndpointMap_model f₀ hG', realizationEndpointMap_model f₀ hH'] at hv
    have hModel := model_ext hG' hH' ((cancel_epi (endpointCubeIso m).inv).mp hv)
    apply Subtype.ext
    exact (cancel_epi e.inv).mp hModel
  · intro ⟨g, hg⟩
    let F := boundaryAdjunct f₀
    let P := modelBase F
    have hBoundary : (endpointBoundaryIso m).hom ≫ (simplicialCubeBoundary m).ι ≫ g =
        P.map ⟨⊥⟩ ⟨⊤⟩ := by
      rw [hg]
      let e := (coherentBoundaryModelIso.{u} m).symm
      let i := e.hom.map ⟨⊥⟩ ⟨⊤⟩
      let : IsIso i := EndpointChain.homMap_isIso e ⟨⊥⟩ ⟨⊤⟩
      change (endpointBoundaryIso m).hom ≫
        ((boundaryHomIso m).inv ≫ F.map _ _) = i ≫ F.map _ _
      change (endpointBoundaryIso m).hom ≫
        ((endpointBoundaryIso m).inv ≫ i) ≫ F.map _ _ = i ≫ F.map _ _
      rw [← Category.assoc, Iso.hom_inv_id_assoc]
    obtain ⟨G, hG, hEnd⟩ := exists_extension_of_endpoint_cube P g hBoundary
    refine ⟨⟨(simplexChart m).hom ≫ G, restrict_of_model hG⟩, Subtype.ext ?_⟩
    rw [realizationEndpointMap_model f₀ hG]
    change _ ≫ (G.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (homCongr (firstModelVertex m) (lastModelVertex m) hG)) = g
    exact (congrArg ((endpointCubeIso m).inv ≫ ·) hEnd).trans
      ((endpointCubeIso m).inv_hom_id_assoc g)

/-- A simplex filler of a fixed coherent nerve boundary is equivalent to a cubical
filler of its induced endpoint boundary. The forward map is `endpointFiller`. -/
def fillerEquiv (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) : NerveFillers f₀ ≃ CubeFillers f₀ :=
  Equiv.ofBijective (endpointFiller f₀)
    ((realizationEndpointMap_bijective f₀).comp (adjunctEquiv f₀).bijective)

@[simp]
theorem fillerEquiv_apply (f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N) (f : NerveFillers f₀) :
    fillerEquiv f₀ f = endpointFiller f₀ f := by
  unfold fillerEquiv
  rfl

end

end HigherToposTheory.CoherentNerveBoundaryFillers
