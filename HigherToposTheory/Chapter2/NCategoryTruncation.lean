module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter1.CoherentBoundaryImage
import HigherToposTheory.Chapter1.CoherentBoundaryPaths
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter1.GridSimplexComparison
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.LabeledResolutionApproximation
import HigherToposTheory.Chapter1.RelativeKanHomotopy
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter2.MinimalBoundaryUniqueness
import HigherToposTheory.Chapter2.NCategoryMappingBoundaries
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.NecklaceColimit
import HigherToposTheory.Chapter4.NecklaceNormalForm
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import HigherToposTheory.Chapter1.SingularEvaluationCounitCubes
import HigherToposTheory.Chapter2.TruncatedKanCubeExtensions
public import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.NCategoryCharacterizations
import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion

/-!
# Truncation of right mapping spaces

Proposition 2.3.4.18 and Corollary 2.3.4.20 of Higher Topos Theory,
April 2017 edition, printed pp. 112–114.

For an `n`-category, injectivity of restriction to the boundary in its
right mapping spaces forces the corresponding based homotopy groups to
vanish. In the other direction, truncated enriched homs fill boundaries
in the coherent nerve. Transporting those fillings to a minimal model
gives its `n`-category condition.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet Simplicial
open HigherToposTheory HigherToposTheory.RealizedGrid
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial Topology Topology.Homotopy unitInterval

universe u

namespace HigherToposTheory

private theorem null_of_simplex_boundary_injective {X : SSet.{u}} [X.KanComplex]
    (m : ℕ) (v : X _⦋0⦌)
    (hi : Function.Injective (fun f : (Δ[m] : SSet.{u}) ⟶ X ↦ (boundary m).ι ≫ f))
    (q : GenLoop (Fin m) |X| (realizedVertex v)) : GenLoop.Homotopic q GenLoop.const := by
  obtain ⟨n, a, r, hb, hr, hqr⟩ := exists_simplicialRepresentative_const_boundary v m q
  let t := gridToSimplex.{u} n m
  let s := gridBoundaryToSimplexBoundary.{u} n m
  have ha : (gridBoundary n m).ι ≫ a = s ≫ SSet.const v := by simpa using hb
  obtain ⟨f, hf, ⟨H⟩⟩ := exists_realizedHomotopyRel_of_kanClass_pair
    (gridBoundary n m).ι (boundary m).ι s t (gridBoundaryToSimplexBoundary_ι n m).symm
    (gridBoundaryToSimplexBoundary_isIso_kanClass n m) (gridToSimplex_isIso_kanClass n m)
    (SSet.const v) a ha
  have hfc : f = SSet.const v := hi (hf.trans (SSet.comp_const _ _).symm)
  have he (z : |cubicalGrid.{u} n m|) : toTop.map (t ≫ f) z = realizedVertex v := by
    rw [hfc, SSet.comp_const, toTop_const_apply]
  let F : C(I × I^(Fin m), |X|) :=
    H.toHomotopy.toContinuousMap.comp ((Homeomorph.refl I).prodCongr (cubicalHomeomorph n m).symm)
  have hF (time : I) (z : I^(Fin m)) :
      F (time, z) = H (time, (cubicalHomeomorph n m).symm z) := rfl
  apply hqr.trans
  apply GenLoop.Homotopic.symm
  refine ⟨⟨⟨F, ?_, ?_⟩, ?_⟩⟩
  · intro z
    change F (0, z) = realizedVertex v
    rw [hF, H.apply_zero]
    exact he _
  · intro z
    change F (1, z) = r z
    rw [hF, H.apply_one]
    simpa only [Homeomorph.apply_symm_apply] using hr ((cubicalHomeomorph n m).symm z)
  · intro time z hz
    change F (time, z) = realizedVertex v
    have hz' : (cubicalHomeomorph n m).symm z ∈ Set.range (toTop.map (gridBoundary n m).ι) := by
      rwa [range_realization_gridBoundary, Set.mem_preimage, Homeomorph.apply_symm_apply]
    rw [hF, H.eq_fst time hz']
    exact he _

private theorem positive_rightMappingGroup_subsingleton {C : SSet.{u}} {n : ℤ}
    (h : IsNCategory n C) (x y : C _⦋0⦌)
    (d : ℕ) (hd : n ≤ (d : ℤ) + 1) (z : |rightMappingSpace x y|) :
    Subsingleton (π_ (d + 1) (toTop.obj (rightMappingSpace x y)) z) := by
  let X := rightMappingSpace x y
  have := h.quasicategory
  have : X.KanComplex := by exact rightMappingSpace_kanComplex x y
  let e := realizationComponentEquiv X
  obtain ⟨v, hv⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk z))
  have hvz := congrArg e hv
  change realizationComponentEquiv X (π₀.mk v) = e (e.symm (ZerothHomotopy.mk z)) at hvz
  rw [realizationComponentEquiv_mk, Equiv.apply_symm_apply] at hvz
  have hj : Joined (realizedVertex v) z := Quotient.exact hvz
  apply (homotopyGroupEquivOfPath (N := Fin (d + 1)) hj.somePath).subsingleton_congr.mp
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b (fun q r ↦ Quotient.sound ?_)
  have hi := h.rightMappingSpace_boundary_injective x y (d + 1) (by omega)
  exact (null_of_simplex_boundary_injective (d + 1) v hi q).trans
    (null_of_simplex_boundary_injective (d + 1) v hi r).symm

private noncomputable def rightMappingSpace_terminal_of_neg_one {C : SSet.{u}}
    (h : IsNCategory (-1) C) (x y : C _⦋0⦌) : IsTerminal (rightMappingSpace x y) := by
  let X := rightMappingSpace x y
  have uniqueSimplex (m : ℕ) : Subsingleton ((Δ[m] : SSet.{u}) ⟶ X) := by
    induction m with
    | zero =>
      exact ⟨fun f g ↦ h.rightMappingSpace_boundary_injective x y 0 (by norm_num) boundary.hom_ext₀⟩
    | succ m ih =>
      constructor
      intro f g
      apply h.rightMappingSpace_boundary_injective x y (m + 1) (by omega)
      apply boundary.hom_ext
      intro i
      rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
      exact ih.elim _ _
  let b : (∂Δ[0] : SSet.{u}) ⟶ X := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot.to _
  let a := (h.rightMappingSpace_boundary_surjective x y 0 (by norm_num) b).choose
  apply IsTerminal.ofUniqueHom (fun T ↦ stdSimplex.isTerminalObj₀.from T ≫ a)
  intro T f
  apply NatTrans.ext
  funext j
  obtain ⟨⟨m⟩⟩ := j
  apply ConcreteCategory.hom_ext
  intro v
  have := uniqueSimplex m
  have e : SSet.yonedaEquiv.symm v ≫ f =
      SSet.yonedaEquiv.symm v ≫ (stdSimplex.isTerminalObj₀.from T ≫ a) := Subsingleton.elim _ _
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv e

private theorem rightMappingSpace_truncated_of_nCategory {C : SSet.{u}} {n : ℤ}
    (h : IsNCategory n C) (hn : -1 ≤ n) (x y : C _⦋0⦌) :
    IsHomotopyTruncated (n - 1) (rightMappingSpace x y) := by
  by_cases hneg : n < 0
  · have en : n = -1 := by omega
    subst n
    have hX := rightMappingSpace_terminal_of_neg_one h x y
    have := isIso_of_isTerminal hX stdSimplex.isTerminalObj₀ (stdSimplex.isTerminalObj₀.from _)
    simp only [show (-1 : ℤ) - 1 = -2 by norm_num, IsHomotopyTruncated, le_refl, ite_eq_left]
    exact (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).mpr inferInstance
  · have hcut : ¬ n - 1 ≤ -2 := by omega
    simp only [IsHomotopyTruncated, ite_eq_right hcut]
    refine ⟨?_, fun d hd z ↦ positive_rightMappingGroup_subsingleton h x y d (by omega) z⟩
    intro hzero
    have en : n = 0 := by omega
    subst n
    let X := rightMappingSpace x y
    have : Subsingleton (X _⦋0⦌) := by
      constructor
      intro a b
      apply SSet.yonedaEquiv.symm.injective
      exact h.rightMappingSpace_boundary_injective x y 0 (by norm_num) boundary.hom_ext₀
    have : Subsingleton (π₀ X) := π₀.mk_surjective.subsingleton
    exact (realizationComponentEquiv X).symm.subsingleton

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison
open HigherToposTheory HigherToposTheory.CoherentBoundary
open scoped Simplicial

-- Identify the coherent realization of the boundary with the path model.
private theorem coherentBoundaryModel_map_mono (m : ℕ)
    (x y : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) :
    Mono ((fromCoherentBoundary m).map x y) := by
  let i := (boundary (m + 1)).ι
  obtain ⟨a, rfl⟩ := coherentRealization_vertex_surjective _ x
  obtain ⟨b, rfl⟩ := coherentRealization_vertex_surjective _ y
  let x := vertex coherentRealization coherentRealizationObjectsIso a
  let y := vertex coherentRealization coherentRealizationObjectsIso b
  have h := mono_realizedHomMap_of_mono i a b
  let E := congrArg₂ (fun a b : coherentRealization.obj (Δ[m + 1] : SSet.{u}) ↦ a ⟶[SSet.{u}] b)
    (vertex_map coherentRealization coherentRealizationObjectsIso i a)
    (vertex_map coherentRealization coherentRealizationObjectsIso i b)
  have : Mono (((coherentRealization.map i).map x y) ≫ eqToHom E) := h
  have : Mono ((coherentRealization.map i).map x y) := mono_of_mono _ (eqToHom E)
  have hh : Mono ((fromCoherentBoundary m ≫ pathInclusion m).map x y) := by
    rw [fromCoherentBoundary_comp]
    change Mono (((coherentRealization.map i).map x y) ≫
      (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom.map
        ((coherentRealization.map i).obj x) ((coherentRealization.map i).obj y))
    have := EndpointChain.homMap_isIso (coherentRealizationStdSimplexIso.app ⦋m + 1⦌)
      ((coherentRealization.map i).obj x) ((coherentRealization.map i).obj y)
    infer_instance
  change Mono ((fromCoherentBoundary m).map x y)
  change Mono ((fromCoherentBoundary m).map x y ≫
    (pathInclusion m).map ((fromCoherentBoundary m).obj x) ((fromCoherentBoundary m).obj y)) at hh
  exact mono_of_mono _ ((pathInclusion m).map _ _)

private theorem coherentBoundaryModel_obj_bijective (m : ℕ) :
    Function.Bijective (fromCoherentBoundary.{u} m).obj := by
  let B := (∂Δ[m + 1] : SSet.{u})
  let e := coherentRealizationObjectsIso.{u}.app B
  have hVertex (x : coherentRealization.obj B) :
      EndpointChain.unitVertex (e.hom x) = x := by
    apply injective_of_mono e.hom
    exact EndpointChain.unitVertex_eq _
  constructor
  · intro x y h
    rw [← hVertex x, ← hVertex y, fromCoherentBoundary_unitVertex, fromCoherentBoundary_unitVertex] at h
    have hv : e.hom x = e.hom y := by
      apply Subtype.ext
      apply stdSimplex.ext
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact congrArg (fun v : pathModel.{u} m ↦ v.as.down) h
    exact injective_of_mono e.hom hv
  · intro x
    let v := stdSimplex.obj₀Equiv.{u}.symm x.as.down
    obtain ⟨j, hj⟩ := exists_ne x.as.down
    have hv : v ∈ (boundary (m + 1)).obj (op ⦋0⦌) := by
      apply (mem_boundary_iff_notMem_range v).mpr
      refine ⟨j, ?_⟩
      rintro ⟨i, hi⟩
      have h0 : i = 0 := Fin.eq_zero i
      subst i
      exact hj hi.symm
    refine ⟨EndpointChain.unitVertex ⟨v, hv⟩, ?_⟩
    rw [fromCoherentBoundary_unitVertex]
    cases x
    rfl

private theorem coherentBoundaryModel_map_surjective (m : ℕ)
    (a b : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) (q : SimplexCategoryᵒᵖ) :
    Function.Surjective (((fromCoherentBoundary m).map a b).app q) := by
  let F := fromCoherentBoundary.{u} m
  let inclusion := pathInclusion.{u} m
  have e : F ≫ inclusion = coherentBoundaryToThickening m := by
    rw [coherentBoundaryToThickening]
    exact fromCoherentBoundary_comp m
  have h : TauCeti.hornHom ⊥ ((F ≫ inclusion).obj a).as ((F ≫ inclusion).obj b).as ≤
      Subcomplex.range ((F ≫ inclusion).map a b) := by
    rw [e]
    exact coherentBoundaryToThickening_hornHom_le_range m a b
  intro s
  obtain ⟨t, ht⟩ := h q s.prop
  exact ⟨t, Subtype.ext ht⟩

private theorem coherentBoundaryModel_map_isIso (m : ℕ)
    (a b : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) :
    IsIso ((fromCoherentBoundary m).map a b) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro q
  apply (isIso_iff_bijective _).mpr
  have hm := (NatTrans.mono_iff_mono_app _).mp (coherentBoundaryModel_map_mono m a b) q
  exact ⟨injective_of_mono _, coherentBoundaryModel_map_surjective m a b q⟩

private theorem coherentBoundaryModel_isIso (m : ℕ) :
    IsIso (fromCoherentBoundary.{u} m) := by
  let (a b : coherentRealization.obj (∂Δ[m + 1] : SSet.{u})) :
      IsIso ((fromCoherentBoundary m).map a b) := coherentBoundaryModel_map_isIso m a b
  exact isIso_of_bijective_obj _ (coherentBoundaryModel_obj_bijective m)

private noncomputable def coherentBoundaryModelIso (m : ℕ) :
    coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ≅ pathModel.{u} m :=
  letI := coherentBoundaryModel_isIso.{u} m
  asIso (fromCoherentBoundary m)

private theorem coherentBoundary_actual_extension {m : ℕ} {D : SmallSimplicialCategory.{u}}
    (F : coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ D)
    (p : simplicialCube.{u} m ⟶
      (((coherentBoundaryModelIso m).inv ≫ F).obj ⟨⊥⟩ ⟶[SSet.{u}]
        ((coherentBoundaryModelIso m).inv ≫ F).obj ⟨⊤⟩))
    (hp : (endpointBoundaryIso m).hom ≫ (simplicialCubeBoundary m).ι ≫ p =
      ((coherentBoundaryModelIso m).inv ≫ F).map ⟨⊥⟩ ⟨⊤⟩) :
    ∃ G : coherentRealization.obj (Δ[m + 1] : SSet.{u}) ⟶ D,
      coherentRealization.map (boundary (m + 1)).ι ≫ G = F := by
  let e := coherentBoundaryModelIso.{u} m
  obtain ⟨G, hG, -⟩ := exists_extension_of_endpoint_cube (e.inv ≫ F) p hp
  change pathInclusion m ≫ G = e.inv ≫ F at hG
  refine ⟨(coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom ≫ G, ?_⟩
  rw [← Category.assoc, ← fromCoherentBoundary_comp, Category.assoc, hG]
  exact e.hom_inv_id_assoc F

private theorem coherentNerve_boundary_extension_of_truncated_homs
    {D : SmallSimplicialCategory.{u}} {k : ℤ}
    (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (hTruncated : ∀ x y : D, IsHomotopyTruncated k (x ⟶[SSet.{u}] y))
    {m : ℕ} (hm : k < (m : ℤ) - 1)
    (f : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    ∃ g : (Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D,
      (boundary (m + 1)).ι ≫ g = f := by
  let F := (coherentRealizationAdjunction.homEquiv _ _).symm f
  let P := (coherentBoundaryModelIso m).inv ≫ F
  let a := P.obj ⟨⊥⟩
  let b := P.obj ⟨⊤⟩
  let e := endpointBoundaryIso.{u} m
  let : (a ⟶[SSet.{u}] b).KanComplex := hKan a b
  obtain ⟨p, hp⟩ := (hTruncated a b).exists_simplicialCube_extension m hm
    (e.inv ≫ P.map ⟨⊥⟩ ⟨⊤⟩)
  have hcompat : e.hom ≫ (simplicialCubeBoundary m).ι ≫ p = P.map ⟨⊥⟩ ⟨⊤⟩ := by
    rw [hp]
    exact e.hom_inv_id_assoc _
  obtain ⟨G, hG⟩ := coherentBoundary_actual_extension F p hcompat
  refine ⟨coherentRealizationAdjunction.homEquiv _ _ G, ?_⟩
  rw [← Adjunction.homEquiv_naturality_left, hG]
  exact Equiv.apply_symm_apply _ _

private theorem truncated_rightMappings_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {k : ℤ} {f : C ⟶ D}
    (hf : categoricalEquivalences f)
    (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    (x y : D _⦋0⦌) : IsHomotopyTruncated k (rightMappingSpace x y) := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩
  have hm := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    g).1 hg).2 x y
  let x' := g.app (op ⦋0⦌) x
  let y' := g.app (op ⦋0⦌) y
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom) _).2
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hm) _).2
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x' y').hom) _).1 (h x' y')

private theorem truncated_homs_of_truncated_nerve_rightMappings {D : SmallSimplicialCategory.{u}}
    {k : ℤ} (hKan : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (hTr : ∀ x y : (simplicialNerveFunctor.obj D) _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    (a b : D) : IsHomotopyTruncated k (a ⟶[SSet.{u}] b) := by
  obtain ⟨x, rfl⟩ := (coherentNerveVertexEquiv D).surjective a
  obtain ⟨y, rfl⟩ := (coherentNerveVertexEquiv D).surjective b
  let := hKan (coherentNerveVertexEquiv D x) (coherentNerveVertexEquiv D y)
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (coherentNerveRightMappingComposite_geometricWeakEquivalence x y) _).1
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (coherentRightMappingProjection_geometricWeakEquivalence _) _).2 (hTr x y)

private theorem simplex_boundary_extension_of_truncated_rightMappings {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    {m : ℕ} (hm : k < (m : ℤ) - 1) (f : (∂Δ[m + 1] : SSet.{u}) ⟶ C) :
    ∃ g : (Δ[m + 1] : SSet.{u}) ⟶ C, (boundary (m + 1)).ι ≫ g = f := by
  let T := topologicalCoherentRealization.obj C
  let D := cgSingularEnrichmentFunctor.obj T
  let e : C ⟶ simplicialNerveFunctor.obj D := topologicalCoherentRealizationAdjunction.unit.app C
  have he : categoricalEquivalences e :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence C).categoricalEquivalences
  let : (simplicialNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory T
  have hD := truncated_rightMappings_of_categoricalEquivalence he h
  have hKan (a b : D) : (a ⟶[SSet.{u}] b).KanComplex := singularEnrichmentHom_kanComplex T a b
  have hHD := truncated_homs_of_truncated_nerve_rightMappings hKan hD
  obtain ⟨g, hg⟩ := coherentNerve_boundary_extension_of_truncated_homs hKan hHD hm (f ≫ e)
  exact (exists_extension_iff_of_categoricalEquivalence (boundary (m + 1)).ι he f).2 ⟨g, hg⟩

private theorem exists_minimal_nCategory_of_truncated_rightMappings {C : SSet.{u}} [C.Quasicategory]
    {n : ℤ} (hn : -1 ≤ n)
    (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated (n - 1) (rightMappingSpace x y)) :
    ∃ (A : C.Subcomplex) (r : C ⟶ A), A.ι ≫ r = 𝟙 _ ∧ IsMinimalQuasicategory A ∧
      IsHomotopicRelOver (Limits.terminal.from C) A.ι A.ι (Limits.terminal.from C)
        (𝟙 C) (r ≫ A.ι) ∧ IsNCategory n A := by
  let q := Limits.terminal.from C
  let : InnerFibration q := (quasicategory_iff_innerFibration C).1 inferInstance
  let A := minimalModel q
  let r := minimalModelRetraction q
  have hret : A.ι ≫ r = 𝟙 _ := ι_minimalModelRetraction q
  have hmin : IsMinimalQuasicategory A := by
    unfold IsMinimalQuasicategory
    rw [show Limits.terminal.from (A : SSet.{u}) = A.ι ≫ q from Limits.terminal.hom_ext _ _]
    exact isMinimalInnerFibration_minimalModel q
  refine ⟨A, r, hret, hmin, isHomotopicRelOver_minimalModelRetraction q,
    hmin.isNCategory_of_boundary_extensions hn ?_⟩
  intro d hd f
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨g, hg⟩ := simplex_boundary_extension_of_truncated_rightMappings h (by omega) (f ≫ A.ι)
    refine ⟨g ≫ r, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, hret, Category.comp_id]

/-- HTT Proposition 2.3.4.18 (April 2017, printed pp. 112–113).
For a quasicategory and an integer `n ≥ -1`, the following conditions are equivalent:
it admits a minimal model that is an `n`-category, it is categorically equivalent to
an `n`-category, and all of its right mapping spaces are `(n-1)`-truncated.
The minimal model is represented by a simplicial subset and a retraction with
a homotopy relative to the subset whose vertex edges are equivalences. -/
theorem tfae_categoricalEquivalence_isNCategory {C : SSet.{u}} [C.Quasicategory]
    {n : ℤ} (hn : -1 ≤ n) :
    List.TFAE [
      ∃ (A : C.Subcomplex) (r : C ⟶ A), A.ι ≫ r = 𝟙 _ ∧ IsMinimalQuasicategory A ∧
        IsHomotopicRelOver (Limits.terminal.from C) A.ι A.ι (Limits.terminal.from C)
          (𝟙 C) (r ≫ A.ι) ∧ IsNCategory n A,
      ∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f,
      ∀ x y : C _⦋0⦌, IsHomotopyTruncated (n - 1) (rightMappingSpace x y) ] := by
  tfae_have 1 → 2
  | ⟨A, r, hret, _, hH, hN⟩ => by
    obtain ⟨H, h₀, h₁, _, _, hInv⟩ := hH
    refine ⟨A, A.ι, hN, .of_categoricalEquivalences _ ?_⟩
    exact categoricalEquivalences_of_retraction A.ι r hret H h₀ h₁
      (fun v ↦ (hInv v).nonempty_invStruct)
  tfae_have 2 → 3
  | ⟨D, _, hN, hf⟩ => by
    let : D.Quasicategory := hN.quasicategory
    exact truncated_rightMappings_of_categoricalEquivalence hf.categoricalEquivalences
      (rightMappingSpace_truncated_of_nCategory hN hn)
  tfae_have 3 → 1 := exists_minimal_nCategory_of_truncated_rightMappings hn
  tfae_finish

/-- HTT Corollary 2.3.4.20. Truncation of all right mapping spaces is
preserved by taking the simplicial set of functors out of any simplicial set.
The range includes the contractible endpoint `k = -2`. -/
theorem functorSimplicialSet_rightMappingSpace_isHomotopyTruncated
    (K C : SSet.{u}) [C.Quasicategory] {k : ℤ} (hk : -2 ≤ k)
    (h : ∀ x y : C _⦋0⦌, IsHomotopyTruncated k (rightMappingSpace x y))
    (a b : functorSimplicialSet K C _⦋0⦌) :
    IsHomotopyTruncated k (rightMappingSpace a b) := by
  have hn : -1 ≤ k + 1 := by omega
  have e : k + 1 - 1 = k := by omega
  have h' : ∀ x y : C _⦋0⦌, IsHomotopyTruncated (k + 1 - 1) (rightMappingSpace x y) :=
    fun x y ↦ e.symm ▸ h x y
  obtain ⟨D, f, hD, hf⟩ := ((tfae_categoricalEquivalence_isNCategory (C := C) hn).out 3 2).1 h'
  let : D.Quasicategory := hD.quasicategory
  let : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
  have hmaps : ∀ X : SSet.{u}, SimplicialMap.IsCategoricalEquivalence ((ihom X).map f) :=
    ((categoricalEquivalence_functorSpaces_tfae f).out 1 2).1 hf
  have hmodel : ∃ (E : SSet.{u}) (g : E ⟶ functorSimplicialSet K C),
      IsNCategory (k + 1) E ∧ SimplicialMap.IsCategoricalEquivalence g :=
    ⟨functorSimplicialSet K D, (ihom K).map f, isNCategory_functorSimplicialSet hD K, hmaps K⟩
  have result : ∀ x y : functorSimplicialSet K C _⦋0⦌,
      IsHomotopyTruncated (k + 1 - 1) (rightMappingSpace x y) :=
    ((tfae_categoricalEquivalence_isNCategory (C := functorSimplicialSet K C) hn).out 2 3).1 hmodel
  exact e ▸ result a b

end HigherToposTheory
