module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.CubicalBoundaryLifting
public import HigherToposTheory.Chapter1.CoherentPosetHom
public import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.CoherentRealization
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic

/-!
# Paths in a simplex boundary

The ordinal path model with distinguished vertex the minimum admits an endpoint
chain when an interior vertex is absent from every path or present in every
path. These are exactly the coordinate faces of the Boolean cube. This
describes the endpoint inclusion used in HTT Proposition 2.3.4.18
(April 2017 edition, printed p. 113).
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Classical Simplicial

universe u

namespace HigherToposTheory.CoherentBoundary

noncomputable section

/-- The ordinal of vertices of `Δ[m+1]`, in the enrichment universe. -/
abbrev Vertices (m : ℕ) := ULift.{u} (Fin (m + 2))

private abbrev PathCategory (m : ℕ) := TauCeti.HornThickening (Vertices.{u} m) ⊥

/-- The candidate path category for the simplex boundary. The distinguished
vertex is the minimum, so every interior vertex may be omitted. -/
abbrev pathModel (m : ℕ) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (TauCeti.HornThickening (Vertices.{u} m) ⊥)

/-- The path model includes into the ordinal thickening of the simplex. -/
@[expose]
def pathInclusion (m : ℕ) : pathModel.{u} m ⟶ cosimplicialThickening.obj ⦋m + 1⦌ :=
  TauCeti.HornThickening.ι (Vertices.{u} m) ⊥

private def interiorVertex {m : ℕ} (k : ULift.{u} (Fin m)) : Vertices.{u} m :=
  ULift.up k.down.succ.castSucc

private theorem interiorVertex_bounds {m : ℕ} (k : ULift.{u} (Fin m)) :
    ⊥ < interiorVertex k ∧ interiorVertex k < ⊤ := by
  have hk := k.down.isLt
  change (0 : ℕ) < k.down.val + 1 ∧ k.down.val + 1 < m + 1
  omega

private theorem interiorVertex_injective {m : ℕ} :
    Function.Injective (interiorVertex.{u} (m := m)) := by
  intro x y h
  apply ULift.ext
  apply Fin.ext
  have hh := congrArg (fun k : Vertices.{u} m ↦ k.down.val) h
  change x.down.val + 1 = y.down.val + 1 at hh
  omega

private theorem exists_interiorVertex {m : ℕ} {k : Vertices.{u} m}
    (h₀ : ⊥ < k) (h₁ : k < ⊤) :
    ∃ i : ULift.{u} (Fin m), interiorVertex i = k := by
  change 0 < k.down.val at h₀
  change k.down.val < m + 1 at h₁
  refine ⟨ULift.up ⟨k.down.val - 1, by omega⟩, ?_⟩
  apply ULift.ext
  apply Fin.ext
  change k.down.val - 1 + 1 = k.down.val
  omega

private def ofInterior {m : ℕ} (S : Set (ULift.{u} (Fin m))) :
    SimplicialThickening.Path (⊥ : Vertices.{u} m) ⊤ where
  I := {⊥, ⊤} ∪ interiorVertex '' S
  left := by simp
  right := by simp
  left_le _ _ := bot_le
  le_right _ _ := le_top

private def endpointPathEquiv (m : ℕ) :
    SimplicialThickening.Path (⊥ : Vertices.{u} m) ⊤ ≃ Set (ULift.{u} (Fin m)) where
  toFun p := interiorVertex ⁻¹' p.I
  invFun := ofInterior
  left_inv p := by
    apply SimplicialThickening.Path.ext
    ext k
    constructor
    · rintro ((rfl | rfl) | ⟨j, hj, rfl⟩)
      · exact p.left
      · exact p.right
      · exact hj
    · intro hk
      by_cases h₀ : k = ⊥
      · exact Or.inl (Or.inl h₀)
      by_cases h₁ : k = ⊤
      · exact Or.inl (Or.inr (Set.mem_singleton_iff.mpr h₁))
      obtain ⟨j, rfl⟩ := exists_interiorVertex (bot_lt_iff_ne_bot.mpr h₀) (lt_top_iff_ne_top.mpr h₁)
      exact Or.inr ⟨j, hk, rfl⟩
  right_inv S := by
    ext i
    constructor
    · rintro ((h | h) | ⟨j, hj, he⟩)
      · exact (interiorVertex_bounds i).1.ne' h |>.elim
      · exact (interiorVertex_bounds i).2.ne (Set.mem_singleton_iff.mp h) |>.elim
      · exact interiorVertex_injective he ▸ hj
    · intro hi
      exact Or.inr ⟨i, hi, rfl⟩

private def pathToCoordinates (m : ℕ) :
    SimplicialThickening.Path (⊥ : Vertices.{u} m) ⊤ ⥤ Set (ULift.{u} (Fin m)) where
  obj := endpointPathEquiv m
  map f := homOfLE (fun _ hk ↦ leOfHom f.hom hk)

private def coordinatesToPath (m : ℕ) :
    Set (ULift.{u} (Fin m)) ⥤ SimplicialThickening.Path (⊥ : Vertices.{u} m) ⊤ where
  obj := (endpointPathEquiv m).symm
  map f := ⟨homOfLE (Set.union_subset_union le_rfl (Set.image_mono (leOfHom f)))⟩

/-- The endpoint Hom of the ordinal simplex thickening is the Boolean cube. -/
def endpointCubeIso (m : ℕ) :
    ((SimplicialThickening.mk (⊥ : Vertices.{u} m)) ⟶[SSet.{u}] SimplicialThickening.mk ⊤) ≅
      simplicialCube.{u} m :=
  let e := endpointPathEquiv.{u} m
  nerveFunctor.mapIso (Cat.isoOfEquiv (C := Cat.of (SimplicialThickening.Path (⊥ : Vertices.{u} m) ⊤))
    (D := Cat.of (Set (ULift.{u} (Fin m))))
    { functor := pathToCoordinates m, inverse := coordinatesToPath m
      unitIso := NatIso.ofComponents (fun p ↦ eqToIso (e.symm_apply_apply p).symm)
      counitIso := NatIso.ofComponents (fun p ↦ eqToIso (e.apply_symm_apply p)) }
    e.symm_apply_apply e.apply_symm_apply)

private theorem endpointCubeIso_app_mem {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (x : (nerve (SimplicialThickening.Path (⊥ : Vertices.{u} m) ⊤)).obj q) (j : Fin (q.unop.len + 1)) (k : ULift.{u} (Fin m)) :
    k ∈ ((endpointCubeIso m).hom.app q x).obj j ↔ interiorVertex k ∈ (x.obj j).I :=
  Iff.rfl

private theorem endpoint_boundary_preimage (m : ℕ) :
    TauCeti.hornHom (⊥ : Vertices.{u} m) ⊥ ⊤ =
      (simplicialCubeBoundary m).preimage (endpointCubeIso.{u} m).hom := by
  ext q x
  rw [TauCeti.hornHom_bot_top, TauCeti.mem_hornPaths_iff, SSet.Subcomplex.preimage_obj]
  simp only [Set.mem_preimage, simplicialCubeBoundary, Subfunctor.max_obj,
    Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨k, hl, hu, _, hk⟩ | ⟨k, hl, hu, hk⟩)
    · obtain ⟨i, rfl⟩ := exists_interiorVertex hl hu
      exact Or.inr ⟨i.down, fun h ↦ hk ((endpointCubeIso_app_mem x _ i).mp h)⟩
    · obtain ⟨i, rfl⟩ := exists_interiorVertex hl hu
      exact Or.inl ⟨i.down, (endpointCubeIso_app_mem x _ i).mpr hk⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · have h := interiorVertex_bounds.{u} (ULift.up i)
      exact Or.inr ⟨interiorVertex (ULift.up i), h.1, h.2, (endpointCubeIso_app_mem x _ _).mp hi⟩
    · have h := interiorVertex_bounds.{u} (ULift.up i)
      exact Or.inl ⟨interiorVertex (ULift.up i), h.1, h.2, h.1.ne',
        fun hk ↦ hi ((endpointCubeIso_app_mem x _ _).mpr hk)⟩

/-- The model endpoint Hom is the cubical boundary as a simplicial set. -/
def endpointBoundaryIso (m : ℕ) :
    ((⟨⊥⟩ : pathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩) ≅
      (simplicialCubeBoundary m : SSet.{u}) :=
  (SSet.Subcomplex.eqToIso (endpoint_boundary_preimage.{u} m)) ≪≫
    subcomplexPreimageIso (endpointCubeIso.{u} m) (simplicialCubeBoundary m)

theorem endpointBoundaryIso_ι (m : ℕ) :
    (endpointBoundaryIso.{u} m).hom ≫ (simplicialCubeBoundary m).ι =
      (pathInclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ (endpointCubeIso m).hom := by
  simp only [endpointBoundaryIso, Iso.trans_hom, Category.assoc, subcomplexPreimageIso,
    subcomplexComparison_ι]
  rfl

private def boundaryLabel {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (s : (∂Δ[m + 1] : SSet.{u}).obj q) : ULift.{u} (Fin (q.unop.len + 1)) →o Vertices.{u} m :=
  (stdSimplex.objEquiv s.val).toOrderHom.uliftMap

private theorem boundaryLabel_map_le {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (s : (∂Δ[m + 1] : SSet.{u}).obj q)
    (x y : SimplicialThickening (ULift.{u} (Fin (q.unop.len + 1)))) :
    Subcomplex.range ((SimplicialThickening.functor (boundaryLabel s)).map x y) ≤
      TauCeti.hornHom ⊥ (boundaryLabel s x.as) (boundaryLabel s y.as) := by
  by_cases hxy : boundaryLabel s x.as = ⊥ ∧ boundaryLabel s y.as = ⊤
  · have hm : ∃ k : Fin (m + 2), k ∉ Set.range (stdSimplex.asOrderHom s.val) := by
      obtain ⟨⟨d⟩⟩ := q
      exact (mem_boundary_iff_notMem_range s.val).1 s.prop
    obtain ⟨k, hk⟩ := hm
    have hmiss (v : ULift.{u} (Fin (q.unop.len + 1))) :
        boundaryLabel s v ≠ ULift.up k := by
      intro h
      exact hk ⟨v.down, congrArg ULift.down h⟩
    have hl : (⊥ : Vertices.{u} m) < ULift.up k :=
      bot_lt_iff_ne_bot.2 (fun h ↦ hmiss x.as (hxy.1.trans h.symm))
    have hu : (ULift.up k : Vertices.{u} m) < ⊤ :=
      lt_top_iff_ne_top.2 (fun h ↦ hmiss y.as (hxy.2.trans h.symm))
    rintro p _ ⟨a, rfl⟩
    apply TauCeti.mem_hornHom_of_notMem (k := ULift.up k)
      (hxy.1 ▸ hl) (hxy.2 ▸ hu) hl.ne'
    change ULift.up k ∉ (boundaryLabel s) '' (a.obj (Fin.last _)).I
    rintro ⟨v, _, hv⟩
    exact hmiss v hv
  · rw [TauCeti.hornHom_eq_top _ hxy]
    exact le_top

set_option backward.isDefEq.respectTransparency false in
private def boundarySimplex {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (s : (∂Δ[m + 1] : SSet.{u}).obj q) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (q.unop.len + 1)))) (PathCategory m) where
  obj x := ⟨boundaryLabel s x.as⟩
  map x y := Subcomplex.lift _ (boundaryLabel_map_le s x y)
  map_id x := by
    apply (cancel_mono (TauCeti.hornHom (⊥ : Vertices.{u} m) (boundaryLabel s x.as)
      (boundaryLabel s x.as)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, TauCeti.HornThickening.eId_ι]
    exact (SimplicialThickening.functor (boundaryLabel s)).map_id x
  map_comp x y z := by
    apply (cancel_mono (TauCeti.hornHom (⊥ : Vertices.{u} m) (boundaryLabel s x.as)
      (boundaryLabel s z.as)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, TauCeti.HornThickening.eComp_ι,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Subcomplex.lift_ι,
      Subcomplex.lift_ι]
    exact (SimplicialThickening.functor (boundaryLabel s)).map_comp x y z

set_option backward.isDefEq.respectTransparency false in
private theorem boundarySimplex_comp {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (s : (∂Δ[m + 1] : SSet.{u}).obj q) :
    (boundarySimplex s).comp SSet (TauCeti.HornThickening.ι (Vertices m) ⊥) =
      SimplicialThickening.functor (boundaryLabel s) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  exact Subcomplex.lift_ι _ (boundaryLabel_map_le s x y)

private theorem map_cast_comp {m : ℕ} {x x' y y' : PathCategory.{u} m}
    (hx : x = x') (hy : y = y') :
    let ι := TauCeti.HornThickening.ι (Vertices.{u} m) ⊥
    eqToHom (congrArg₂ (fun a b : PathCategory.{u} m ↦ a ⟶[SSet.{u}] b) hx hy) ≫ ι.map x' y' =
      ι.map x y ≫ eqToHom (congrArg₂ (fun a b : PathCategory.{u} m ↦ ι.obj a ⟶[SSet.{u}] ι.obj b)
          hx hy) := by
  subst x'
  subst y'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem pathInclusion_post_injective (m : ℕ) {D : Type*} [EnrichedCategory SSet.{u} D] :
    Function.Injective (fun F : EnrichedFunctor SSet.{u} D (PathCategory.{u} m) ↦
      F.comp SSet (TauCeti.HornThickening.ι (Vertices m) ⊥)) := by
  intro F G e
  let ι := TauCeti.HornThickening.ι (Vertices.{u} m) ⊥
  change F.comp SSet ι = G.comp SSet ι at e
  have he (x : D) : F.obj x = G.obj x := by
    have ha := congrArg (fun P : EnrichedFunctor SSet.{u} D (SimplicialThickening (Vertices m)) ↦
      (P.obj x).as) e
    exact congrArg (TauCeti.HornThickening.mk (c := ⊥)) ha
  refine EnrichedFunctor.ext _ he fun x y ↦ ?_
  have hMono : Mono (ι.map (G.obj x) (G.obj y)) := by
    change Mono (TauCeti.hornHom (⊥ : Vertices.{u} m) (G.obj x).as (G.obj y).as).ι
    infer_instance
  apply (cancel_mono (ι.map (G.obj x) (G.obj y))).1
  rw [Category.assoc, map_cast_comp (he x) (he y), ← Category.assoc]
  exact TauCeti.HornThickening.map_eq_of_eq e x y

/-- Each actual boundary simplex determines a simplex of the nerve of the path model. -/
def boundaryToNerve (m : ℕ) : (∂Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj (pathModel m) where
  app _ := ↾fun s ↦ boundarySimplex s
  naturality q r α := by
    apply ConcreteCategory.hom_ext
    intro s
    apply pathInclusion_post_injective m
    change (boundarySimplex ((∂Δ[m + 1] : SSet.{u}).map α s)).comp SSet
        (TauCeti.HornThickening.ι (Vertices m) ⊥) =
      ((SimplicialThickening.functor α.unop.toOrderHom.uliftMap).comp SSet (boundarySimplex s)).comp
        SSet (TauCeti.HornThickening.ι (Vertices m) ⊥)
    rw [boundarySimplex_comp]
    have key : boundaryLabel ((∂Δ[m + 1] : SSet.{u}).map α s) =
        (boundaryLabel s).comp α.unop.toOrderHom.uliftMap := rfl
    rw [key, SimplicialThickening.functor_comp]
    let F : cosimplicialThickening.obj r.unop ⟶ cosimplicialThickening.obj q.unop :=
      cosimplicialThickening.map α.unop
    let G : cosimplicialThickening.obj q.unop ⟶ pathModel m := boundarySimplex s
    let H : cosimplicialThickening.obj q.unop ⟶ cosimplicialThickening.obj ⦋m + 1⦌ :=
      SimplicialThickening.functor (boundaryLabel s)
    change F ≫ H = (F ≫ G) ≫ pathInclusion m
    rw [Category.assoc]
    exact congrArg (F ≫ ·) (boundarySimplex_comp s).symm

/-- The actual coherent realization of the boundary maps to the path model. -/
def fromCoherentBoundary (m : ℕ) :
    coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ pathModel m :=
  (coherentRealizationAdjunction.homEquiv _ _).symm (boundaryToNerve m)

/-- At a vertex, the actual boundary comparison uses its ordinal label. -/
theorem fromCoherentBoundary_unitVertex (m : ℕ) (v : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌) :
    (fromCoherentBoundary m).obj (EndpointChain.unitVertex v) = ⟨ULift.up (v.val 0)⟩ := by
  have key : coherentRealizationAdjunction.unit.app (∂Δ[m + 1]) ≫
      simplicialNerveFunctor.map (fromCoherentBoundary m) = boundaryToNerve m := by
    calc
      _ = (coherentRealizationAdjunction.homEquiv _ _ (fromCoherentBoundary m)) :=
        (coherentRealizationAdjunction.homEquiv_unit _ _ (fromCoherentBoundary m)).symm
      _ = _ := Equiv.apply_symm_apply _ _
  have atVertex := ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) v
  exact congrArg (fun F : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (PathCategory m) ↦ F.obj ⟨⟨0⟩⟩) atVertex

set_option backward.isDefEq.respectTransparency false in
private theorem ordinal_adjunct (m : ℕ) :
    (coherentRealizationAdjunction.{u}.homEquiv _ _
      (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom) =
      SSet.yonedaEquiv.symm (𝟙 (cosimplicialThickening.obj ⦋m + 1⦌)) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  let s := SSet.yonedaEquiv (𝟙 (Δ[m + 1] : SSet.{u}))
  let α := (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).leftKanExtensionUnit cosimplicialThickening.{u}
  have key := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0} (α := α)
    ((coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom) s
  change (((Presheaf.restrictedULiftYonedaAdjunction.{0} α).homEquiv _ _
    (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom).app (op ⦋m + 1⦌) s).down = _
  refine (congrArg ULift.down key).trans ?_
  change α.app ⦋m + 1⦌ ≫ coherentRealization.map (SSet.yonedaEquiv.symm s) ≫
    (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom = _
  erw [Equiv.symm_apply_apply, coherentRealization.map_id (Δ[m + 1] : SSet.{u}), Category.id_comp]
  exact (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).inv_hom_id

/-- The comparison, followed by the path inclusion, is the Book's actual
coherent realization of the simplex boundary inclusion. -/
theorem fromCoherentBoundary_comp (m : ℕ) :
    fromCoherentBoundary.{u} m ≫ pathInclusion m =
      coherentRealization.map (boundary (m + 1)).ι ≫ (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, fromCoherentBoundary, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_left, ordinal_adjunct]
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro s
  change (boundarySimplex s).comp SSet (TauCeti.HornThickening.ι (Vertices m) ⊥) = _
  rw [boundarySimplex_comp]
  have hs := SSet.yonedaEquiv_symm_app_objEquiv_symm
    (X := simplicialNerveFunctor.obj (cosimplicialThickening.obj ⦋m + 1⦌))
    (𝟙 (cosimplicialThickening.obj ⦋m + 1⦌)) (stdSimplex.objEquiv s.val)
  let f : (Δ[m + 1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj (cosimplicialThickening.obj ⦋m + 1⦌) :=
    SSet.yonedaEquiv.symm (𝟙 _)
  let g : cosimplicialThickening.obj q.unop ⟶ cosimplicialThickening.obj ⦋m + 1⦌ :=
    cosimplicialThickening.map (stdSimplex.objEquiv s.val)
  change g = f.app q s.val
  have eq : stdSimplex.objEquiv.symm (stdSimplex.objEquiv s.val) = s.val :=
    Equiv.symm_apply_apply _ _
  have h₁ : f.app q (stdSimplex.objEquiv.symm (stdSimplex.objEquiv s.val)) = g ≫ 𝟙 _ := hs
  exact ((congrArg (f.app q) eq.symm).trans (h₁.trans (Category.comp_id g))).symm

set_option backward.isDefEq.respectTransparency false in
/-- A compatible filler on the endpoint Hom of the path model extends the
enriched functor to the ordinal thickening. -/
theorem exists_extension_of_endpoint_cube {m : ℕ} {D : Type*} [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} (pathModel.{u} m) D)
    (f : simplicialCube.{u} m ⟶ (F.obj ⟨⊥⟩ ⟶[SSet.{u}] F.obj ⟨⊤⟩))
    (hf : (endpointBoundaryIso m).hom ≫ (simplicialCubeBoundary m).ι ≫ f = F.map ⟨⊥⟩ ⟨⊤⟩) :
    ∃ (G : EnrichedFunctor SSet.{u} (cosimplicialThickening.obj ⦋m + 1⦌) D)
      (hG : (pathInclusion m).comp SSet G = F),
      G.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (congrArg
        (fun P : EnrichedFunctor SSet.{u} (pathModel m) D ↦
          P.obj ⟨⊥⟩ ⟶[SSet.{u}] P.obj ⟨⊤⟩) hG) = (endpointCubeIso m).hom ≫ f := by
  have hh : (TauCeti.hornHom (⊥ : Vertices.{u} m) ⊥ ⊤).ι ≫ ((endpointCubeIso m).hom ≫ f) =
      F.map ⟨⊥⟩ ⟨⊤⟩ := by
    rw [← Category.assoc]
    change (pathInclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ (endpointCubeIso m).hom ≫ f = _
    rw [← Category.assoc, ← endpointBoundaryIso_ι, Category.assoc, hf]
  exact TauCeti.HornThickening.exists_extension_of_extremeMap F _ hh

end

end HigherToposTheory.CoherentBoundary
