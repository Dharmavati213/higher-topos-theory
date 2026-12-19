module

public import HigherToposTheory.Chapter1.CoherentBoundaryPaths
public import HigherToposTheory.Chapter1.RealizedBooleanCube
import Mathlib.Topology.Category.TopCat.EpiMono
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths
import all HigherToposTheory.Chapter1.RealizedBooleanCube
import all LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Gluing

/-!
# The penultimate coface of the last horn

The converse proof of
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403)
uses the face supplied by the penultimate coface of the last horn. In the
ordinal path coordinates, this coface omits the penultimate vertex of the
ambient simplex. Its endpoint hom maps onto the face where that coordinate
is zero.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory.LastHornPenultimateCoface

open CoherentBoundary
open TauCeti.HornThickening (Arr arrMap δF exists_arrMap_δF_eq notMem_paths_arrMap_δF paths monotone_paths)

noncomputable section

/-- The penultimate vertex of the simplex of dimension `m+2`. -/
abbrev penultimate (m : ℕ) : Fin (m + 3) := (Fin.last (m + 1)).castSucc

/-- The penultimate coface is an actual face of the last horn. -/
def intoLastHorn (m : ℕ) :
    (Δ[m + 1] : SSet.{u}) ⟶ (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}) :=
  horn.ι (Fin.last (m + 2)) (penultimate m) (Fin.castSucc_lt_last _).ne

@[reassoc]
theorem intoLastHorn_ι (m : ℕ) :
    intoLastHorn.{u} m ≫ (horn (m + 2) (Fin.last (m + 2))).ι =
      stdSimplex.δ (penultimate m) :=
  horn.ι_ι _ _ _

/-- In ordinal path coordinates the actual coherent map through the last
horn is the functor of the penultimate ordinal coface. -/
theorem coherent_intoLastHorn (m : ℕ) :
    coherentRealizationStdSimplexIso.{u}.inv.app ⦋m + 1⦌ ≫
      coherentRealization.map (intoLastHorn m) ≫
      coherentRealization.map (horn (m + 2) (Fin.last (m + 2))).ι ≫
      coherentRealizationStdSimplexIso.hom.app ⦋m + 2⦌ =
    cosimplicialThickening.map (SimplexCategory.δ (penultimate m)) := by
  rw [← coherentRealization.map_comp_assoc, intoLastHorn_ι]
  change coherentRealizationStdSimplexIso.inv.app ⦋m + 1⦌ ≫
    (stdSimplex ⋙ coherentRealization).map (SimplexCategory.δ (penultimate m)) ≫
    coherentRealizationStdSimplexIso.hom.app ⦋m + 2⦌ = _
  rw [coherentRealizationStdSimplexIso.hom.naturality, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

private abbrev ordinalCoface (m : ℕ) :
    cosimplicialThickening.{u}.obj ⦋m + 1⦌ ⟶ cosimplicialThickening.{u}.obj ⦋m + 2⦌ :=
  cosimplicialThickening.map (SimplexCategory.δ (penultimate m))

private theorem ordinalCoface_bot (m : ℕ) :
    (ordinalCoface.{u} m).obj ⟨⊥⟩ = ⟨⊥⟩ := by
  change SimplicialThickening.mk (ULift.up ((penultimate m).succAbove 0)) =
    SimplicialThickening.mk (ULift.up 0)
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change 0 < m + 1
    omega

private theorem ordinalCoface_top (m : ℕ) :
    (ordinalCoface.{u} m).obj ⟨⊤⟩ = ⟨⊤⟩ := by
  change SimplicialThickening.mk (ULift.up ((penultimate m).succAbove (Fin.last (m + 1)))) =
    SimplicialThickening.mk (ULift.up (Fin.last (m + 2)))
  rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
  rfl

private abbrev EndpointHom (m : ℕ) :=
  (SimplicialThickening.mk (⊥ : Vertices.{u} m) ⟶[SSet.{u}] SimplicialThickening.mk ⊤)

private theorem endpointTypeEq (m : ℕ) :
    ((ordinalCoface.{u} m).obj ⟨⊥⟩ ⟶[SSet.{u}] (ordinalCoface m).obj ⟨⊤⟩) =
      EndpointHom.{u} (m + 1) :=
  congrArg₂ (fun x y : cosimplicialThickening.obj ⦋m + 2⦌ ↦ x ⟶[SSet.{u}] y)
    (ordinalCoface_bot m) (ordinalCoface_top m)

private def endpointMap (m : ℕ) : EndpointHom.{u} m ⟶ EndpointHom.{u} (m + 1) :=
  (ordinalCoface m).map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom (endpointTypeEq m)

/-- The extreme hom map of the penultimate coface, in Boolean cube coordinates. -/
def cubeMap (m : ℕ) : simplicialCube.{u} m ⟶ simplicialCube.{u} (m + 1) :=
  (endpointCubeIso m).inv ≫ endpointMap m ≫ (endpointCubeIso (m + 1)).hom


private theorem transport_arr {A : SmallSimplicialCategory.{u}} {q : SimplexCategoryᵒᵖ}
    {a b c d : A} (ha : a = c) (hb : b = d) (s : (a ⟶[SSet.{u}] b).obj q) :
    (⟨a, b, s⟩ : Arr A q) = ⟨c, d, (eqToHom (congrArg₂ (fun x y : A ↦ x ⟶[SSet.{u}] y) ha hb)).app q s⟩ := by
  subst c
  subst d
  rfl

private theorem endpoint_arrMap (m : ℕ) {q : SimplexCategoryᵒᵖ} (s : (EndpointHom.{u} m).obj q) :
    arrMap (δF (penultimate m)) (⟨⟨⊥⟩, ⟨⊤⟩, s⟩ :
      Arr (cosimplicialThickening.{u}.obj ⦋m + 1⦌) q) =
    (⟨⟨⊥⟩, ⟨⊤⟩, (endpointMap m).app q s⟩ :
      Arr (cosimplicialThickening.{u}.obj ⦋m + 2⦌) q) :=
  transport_arr (ordinalCoface_bot m) (ordinalCoface_top m)
    (((ordinalCoface m).map ⟨⊥⟩ ⟨⊤⟩).app q s)

private theorem ordinalCoface_obj_injective (m : ℕ) : Function.Injective (ordinalCoface.{u} m).obj := by
  intro a b h
  have he := congrArg (fun x : cosimplicialThickening.{u}.obj ⦋m + 2⦌ ↦ x.as.down) h
  change (penultimate m).succAbove a.as.down = (penultimate m).succAbove b.as.down at he
  exact congrArg SimplicialThickening.mk (ULift.ext (Fin.succAbove_right_injective he))

private theorem endpoint_omits (m : ℕ) {q : SimplexCategoryᵒᵖ} (s : (EndpointHom.{u} m).obj q)
    (t : Fin (q.unop.len + 1)) :
    ULift.up (penultimate m) ∉ (((endpointMap m).app q s).obj t).I := by
  have h := notMem_paths_arrMap_δF (penultimate m)
    (⟨⟨⊥⟩, ⟨⊤⟩, s⟩ : Arr (cosimplicialThickening.{u}.obj ⦋m + 1⦌) q) t
  rw [endpoint_arrMap m s] at h
  exact h

private theorem endpoint_lift (m : ℕ) {q : SimplexCategoryᵒᵖ}
    (x : (EndpointHom.{u} (m + 1)).obj q)
    (hx : ∀ t, ULift.up (penultimate m) ∉ (x.obj t).I) :
    ∃ s, (endpointMap m).app q s = x := by
  let target : Arr (cosimplicialThickening.{u}.obj ⦋m + 2⦌) q := ⟨⟨⊥⟩, ⟨⊤⟩, x⟩
  obtain ⟨⟨a, b, s⟩, h⟩ := exists_arrMap_δF_eq (penultimate m) target hx
  have ha : a = ⟨⊥⟩ := ordinalCoface_obj_injective m
    ((congrArg Sigma.fst h).trans (ordinalCoface_bot m).symm)
  have hb : b = ⟨⊤⟩ := ordinalCoface_obj_injective m
    ((congrArg (fun z ↦ z.2.1) h).trans (ordinalCoface_top m).symm)
  subst a b
  exact ⟨s, Arr.mk_injective ((endpoint_arrMap m s).symm.trans h)⟩

/-- The image of the actual coface endpoint map is the lower face in the
last free Boolean coordinate. -/
theorem cubeMap_range (m : ℕ) :
    Subcomplex.range (cubeMap.{u} m) = simplicialCubeLowerFace (Fin.last m) := by
  ext q y
  constructor
  · rintro ⟨s, rfl⟩
    let x := (endpointCubeIso.{u} m).inv.app q s
    change ULift.up (Fin.last m) ∉ ((endpointCubeIso.{u} (m + 1)).hom.app q
      ((endpointMap m).app q x)).obj (Fin.last _)
    exact (endpointCubeIso_app_mem _ _ _).not.mpr (endpoint_omits m x _)
  · intro hy
    let e := endpointCubeIso.{u} (m + 1)
    let x := e.inv.app q y
    have ex : e.hom.app q x = y :=
      congrArg (fun f ↦ f.app q y) e.inv_hom_id
    have hn : ULift.up (penultimate m) ∉ (x.obj (Fin.last _)).I :=
      (endpointCubeIso_app_mem x (Fin.last _) (ULift.up (Fin.last m))).not.mp (ex.symm ▸ hy)
    let a : Arr (cosimplicialThickening.{u}.obj ⦋m + 2⦌) q := ⟨⟨⊥⟩, ⟨⊤⟩, x⟩
    obtain ⟨s, hs⟩ := endpoint_lift m x (fun t ht ↦ hn (monotone_paths a (Fin.le_last t) ht))
    let e' := endpointCubeIso.{u} m
    have es : e'.inv.app q (e'.hom.app q s) = s :=
      congrArg (fun f ↦ f.app q s) e'.hom_inv_id
    refine ⟨e'.hom.app q s, ?_⟩
    change e.hom.app q ((endpointMap m).app q (e'.inv.app q (e'.hom.app q s))) = y
    rw [es, hs, ex]


private theorem realized_range {X Y : SSet.{u}} (f : X ⟶ Y) :
    Set.range (toTop.map f) = Set.range (toTop.map (Subcomplex.range f).ι) := by
  let r := Subcomplex.toRange f
  let j := (Subcomplex.range f).ι
  have surj : Function.Surjective (toTop.map r) := (TopCat.epi_iff_surjective _).mp inferInstance
  have h : toTop.map r ≫ toTop.map j = toTop.map f := by
    rw [← Functor.map_comp, Subcomplex.toRange_ι]
  have hr : Set.range ((toTop.map j) ∘ (toTop.map r)) = Set.range (toTop.map f) :=
    congrArg (fun g : toTop.obj X ⟶ toTop.obj Y ↦ Set.range g) h
  exact hr.symm.trans (surj.range_comp (toTop.map j))

/-- The realized image of the penultimate coface on the extreme hom is
the actual zero-coordinate face of the topological cube. -/
theorem cubeMap_realized_range (m : ℕ) :
    Set.range (fun x : |simplicialCube.{u} m| ↦
      RealizedBooleanCube.homeo (m + 1) (toTop.map (cubeMap m) x)) =
      Set.ofPred (fun y : I^(Fin (m + 1)) ↦ y (Fin.last m) = 0) := by
  let e := RealizedBooleanCube.homeo.{u} (m + 1)
  have hr : Set.range (toTop.map (cubeMap.{u} m)) =
      Set.ofPred (fun z : |simplicialCube.{u} (m + 1)| ↦ e z (Fin.last m) = 0) := by
    rw [realized_range, cubeMap_range]
    exact RealizedBooleanCube.range_face (Fin.last m) false
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact hr.le ⟨x, rfl⟩
  · intro hy
    have hz : e.symm y ∈ Set.range (toTop.map (cubeMap m)) := hr.ge (by
      change e (e.symm y) (Fin.last m) = 0
      rw [e.apply_symm_apply]
      exact hy)
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply y)⟩

end

end HigherToposTheory.LastHornPenultimateCoface
