module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas
public import HigherToposTheory.Chapter4.PushoutPasting


/-!
# The presheaf `F₀` of limits over pulled-back sieves

Formalization of part of
[HTT Remark 6.2.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=600)
(April 9, 2017, printed p. 582). Let `C` be an ∞-category, `F : Cᵒᵖ ⟶ 𝒮` a presheaf, `c` a vertex
of `C` and `S = C⁽⁰⁾_{/c} ⊆ C_{/c}` a sieve.

- `sievePullbackCovFunctor`, `sievePullbackSection`: for a covering sieve `S`, the map
  `σ : C_{/c} ⟶ Cov(C)`, `(f : d ⟶ c) ↦ (d, f^* S)`, over the projection `C_{/c} ⟶ C`
  (`sievePullbackSection_covForget`). The covering sieve selected by `σ(f)` is
  `ObjectSieve.pullback f S` (`sigma_coverObjectSieve_sievePullbackSection`).
- `sieveLimitFunctor`, `sieveLimitPresheaf` (**the functor `F₀`**): `F₀ = σ^* π_* e^* F`, a presheaf
  on `C_{/c}`, functorial in `F`.
- `isSieveLimit_sieveLimitPresheaf` (**the printed formula**): `F₀(f)` is the apex of a limit
  cone in `spaces` over `E ↦ F(E)` on the pullback sieve `f^* C⁽⁰⁾_{/c} ⊆ C_{/d}`:
  `F₀(f) ≃ lim_{E ∈ f^* C⁽⁰⁾_{/c}} F(E)`. The proof uses the pointwise formula for `π_*`
  (HTT Remark 6.2.2.10, `exists_limitDiagram_projectionRightExtension_sieve`).
- `chaoticInfinityGrothendieckTopology`, `sieveLimitPresheafOfSieve`,
  `isSieveLimit_sieveLimitPresheafOfSieve`: the remark starts with an arbitrary sieve. Every sieve
  covers in the chaotic topology, so the construction gives `F₀` with the printed values for every
  sieve.
- `sieveLimitToPlusHomotopy`, `sieveLimitToPlus` (**the transformation `F₀ ⟶ F†|_{C_{/c}}`**): the
  restriction along `σ` of the unit of `ρ! ⊣ ρ^*` at `π_* e^* F`.

Not formalized here: the transformation `F|_{C_{/c}} ⟶ F₀`, the identification of the composite
`F|_{C_{/c}} ⟶ F₀ ⟶ F†|_{C_{/c}}` with the restriction of the unit `F ⟶ F†` of HTT Remark 6.2.2.13,
and the commutative diagram of limits over the sieve with its middle equivalence.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.CoveringSievePlus
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
theorem overHomotopyFunctor_map_left (c : C _⦋0⦌)
    {x y : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
    (f : x ⟶ y) :
    ((overHomotopyFunctor c).map f).left = (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map f := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e => rw [overHomotopyFunctor_map_homMk]; rfl
  | comp f g hf hg => rw [Functor.map_comp, Over.comp_left, hf, hg, Functor.map_comp]

/-- The ordinary sieve on `c` in `hC` corresponding to an object sieve. -/
abbrev homotopySieve {c : C _⦋0⦌} (S : ObjectSieve c) : Sieve (SSet.HomotopyCategory.mk c) :=
  (sieveEquivObjectSieve c).symm S

theorem homotopySieve_mem (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} {S : ObjectSieve c}
    (hS : S ∈ J.sieves c) :
    homotopySieve S ∈ (infinityGrothendieckTopologyEquivHomotopy C J) (SSet.HomotopyCategory.mk c) := by
  change sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm S) ∈ J.sieves c
  simpa using hS

/-- The functor `h(C_{/c}) ⥤ Cov(hC)` sending `f : d ⟶ c` to `(d, f^* S)`. -/
@[expose]
def sievePullbackCovFunctor (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
      CovCat (infinityGrothendieckTopologyEquivHomotopy C J) where
  obj x := ⟨(SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).obj x,
    (homotopySieve S).pullback ((overHomotopyFunctor c).obj x).hom,
    (infinityGrothendieckTopologyEquivHomotopy C J).pullback_stable _ (homotopySieve_mem J hS)⟩
  map {x y} f := ⟨(SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map f, by
    intro d g hg
    change homotopySieve S _ at hg
    change homotopySieve S ((g ≫ _) ≫ _)
    rw [← overHomotopyFunctor_map_left, Category.assoc, Over.w]
    exact hg⟩
  map_id x := CovCat.Hom.ext ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map_id x)
  map_comp f g := CovCat.Hom.ext ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).map_comp f g)

theorem sievePullbackCovFunctor_comp_forget (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sievePullbackCovFunctor J S hS ⋙ CovCat.forget _ =
      SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) := rfl

theorem nerveMap_sievePullbackCovFunctor_forget (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    nerveMap (sievePullbackCovFunctor J S hS) ≫ nerveMap (CovCat.forget _) =
      nerveMap (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) := rfl

/-- **HTT Remark 6.2.2.15 (the functor `C_{/C} ⟶ Cov(C)`).** For a covering sieve `S` on `c`, the
map `σ : C_{/c} ⟶ Cov(C)` sending `f : d ⟶ c` to `(d, f^* S)`. -/
@[expose]
def sievePullbackSection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ⟶ covInfinityCat J :=
  pullback.lift (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
      nerveMap (sievePullbackCovFunctor J S hS)) (by
      rw [Category.assoc, nerveMap_sievePullbackCovFunctor_forget]
      exact nerveAdjunction.unit.naturality (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))

@[reassoc (attr := simp)]
theorem sievePullbackSection_covForget (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sievePullbackSection J S hS ≫ covForget J = simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift_fst _ _ _

theorem chosenCover_sievePullbackSection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    chosenCover J ((sievePullbackSection J S hS).app (op ⦋0⦌) v) =
      (sievePullbackCovFunctor J S hS).obj (SSet.HomotopyCategory.mk v) := by
  unfold chosenCover
  have h1 : (pullback.snd (nerveAdjunction.unit.app C)
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app (op ⦋0⦌)
      ((sievePullbackSection J S hS).app (op ⦋0⦌) v) =
    (nerveMap (sievePullbackCovFunctor J S hS)).app (op ⦋0⦌)
      ((nerveAdjunction.unit.app _).app (op ⦋0⦌) v) := by
    have hcomp : sievePullbackSection J S hS ≫ pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))) =
      nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
        nerveMap (sievePullbackCovFunctor J S hS) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) v
  rw [h1]
  exact congrArg (sievePullbackCovFunctor J S hS).obj (nerveAdjunction_unit_vertex v)

theorem covForget_sievePullbackSection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (covForget J).app (op ⦋0⦌) ((sievePullbackSection J S hS).app (op ⦋0⦌) v) =
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v :=
  ConcreteCategory.congr_hom (congr_app (sievePullbackSection_covForget J S hS) (op ⦋0⦌)) v

private theorem sigma_eq_of_eqToHom {J : InfinityGrothendieckTopology C} {X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)}
    {a d : C _⦋0⦌} (ha : X.obj = SSet.HomotopyCategory.mk a)
    (hd : X.obj = SSet.HomotopyCategory.mk d) :
    (⟨d, sieveEquivObjectSieve d (X.sieve.pullback (eqToHom hd.symm))⟩ :
        Σ e : C _⦋0⦌, ObjectSieve e) =
      ⟨a, sieveEquivObjectSieve a (X.sieve.pullback (eqToHom ha.symm))⟩ := by
  obtain rfl : d = a := by
    have := hd.symm.trans ha
    exact congrArg SSet.HomotopyCategory.objEquiv this
  rfl

private theorem sigma_eq_of_edge {a b a' b' : C _⦋0⦌} (e : C.Edge a b) (e' : C.Edge a' b')
    (he : e.edge = e'.edge) (hb : b = b') (S : ObjectSieve b) :
    (⟨a, sieveEquivObjectSieve a ((homotopySieve S).pullback (SSet.HomotopyCategory.homMk e))⟩ :
        Σ d : C _⦋0⦌, ObjectSieve d) =
      ⟨a', sieveEquivObjectSieve a'
        ((homotopySieve (hb ▸ S)).pullback (SSet.HomotopyCategory.homMk e'))⟩ := by
  subst hb
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e'.src_eq)
  rw [SSet.Edge.ext he]
/-- The covering sieve selected by `σ(f) ∈ Cov(C)` is the pullback sieve `f^* S` on the source of
`f : d ⟶ c`, as pairs `(d, f^* S)`. -/
theorem sigma_coverObjectSieve_sievePullbackSection (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (⟨(covForget J).app (op ⦋0⦌) ((sievePullbackSection J S hS).app (op ⦋0⦌) v),
        coverObjectSieve J ((sievePullbackSection J S hS).app (op ⦋0⦌) v)⟩ :
        Σ d : C _⦋0⦌, ObjectSieve d) =
      ⟨edgeVertex (overVertexEdge c v) 0, ObjectSieve.pullback (overVertexEdge c v)
        ((overVertexEdge_target c v).symm ▸ S)⟩ := by
  let y := (sievePullbackSection J S hS).app (op ⦋0⦌) v
  have h1 : (⟨(covForget J).app (op ⦋0⦌) y, coverObjectSieve J y⟩ :
      Σ d : C _⦋0⦌, ObjectSieve d) =
      ⟨(simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v, sieveEquivObjectSieve _
        ((homotopySieve S).pullback (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)))⟩ := by
    change (⟨(covForget J).app (op ⦋0⦌) y, sieveEquivObjectSieve _
      ((chosenCover J y).sieve.pullback (eqToHom (chosenCover_obj J y).symm))⟩ :
        Σ d : C _⦋0⦌, ObjectSieve d) = _
    have hX := chosenCover_sievePullbackSection J S hS v
    have key : ∀ (X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J))
        (hXv : X = (sievePullbackCovFunctor J S hS).obj (SSet.HomotopyCategory.mk v))
        (hd : X.obj = SSet.HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y)),
        (⟨(covForget J).app (op ⦋0⦌) y, sieveEquivObjectSieve _
          (X.sieve.pullback (eqToHom hd.symm))⟩ : Σ d : C _⦋0⦌, ObjectSieve d) =
        ⟨(simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v, sieveEquivObjectSieve _
          ((homotopySieve S).pullback
            (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)))⟩ := by
      rintro X rfl hd
      exact sigma_eq_of_eqToHom (J := J) rfl hd
    exact key _ hX (chosenCover_obj J y)
  rw [h1]
  let f := overVertexEdge c v
  rw [sigma_eq_of_edge (overVertexEdgeStruct c v) (edgeOfMap f) rfl
    (overVertexEdge_target c v).symm S, sieveEquivObjectSieve_pullback]
  simp only [homotopySieve, OrderIso.apply_symm_apply]
  rfl

/-- **HTT Remark 6.2.2.15 (the functor `F ↦ F₀`).** For a covering sieve `S = C⁽⁰⁾_{/c}`, the
functor `P(C) ⟶ P(C_{/c})` sending `F` to `F₀ = σ^* π_* e^* F`, where `σ : C_{/c} ⟶ Cov(C)` sends
`f : d ⟶ c` to `(d, f^* S)`. Its values are the limits of `HTT Remark 6.2.2.15`
(`exists_limitDiagram_sieveLimitPresheaf`). -/
@[expose]
def sieveLimitFunctor (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) :
    presheaves C ⟶ presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) :=
  sourceRestriction J ≫ projectionRightExtension J ≫ restrict (sievePullbackSection J S hS)

/-- **HTT Remark 6.2.2.15 (the presheaf `F₀` on `C_{/c}`).** -/
abbrev sieveLimitPresheaf (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c)
    (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌ :=
  (sieveLimitFunctor J S hS).app (op ⦋0⦌) F

/-- The restriction of a presheaf `F` on `C` to a sieve `T ⊆ C_{/d}`, i.e. `E ↦ F(E)`. -/
abbrev sieveRestrictionDiagram {d : C _⦋0⦌} (T : ObjectSieve d) (F : (presheaves C) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((T.subcomplex : SSet.{u}).op) ⟶ spaces.{u} :=
  presheaves.vertexEquiv _ ((restrict (T.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))).app (op ⦋0⦌) F)

/-- The statement that `a` is the limit of `E ↦ F(E)` over the sieve `T ⊆ C_{/d}`. -/
def IsSieveLimit {d : C _⦋0⦌} (T : ObjectSieve d) (F : (presheaves C) _⦋0⦌)
    (a : spaces.{u} _⦋0⦌) : Prop :=
  ∃ κ : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj ((T.subcomplex : SSet.{u}).op)) ⟶
      spaces.{u},
    simplicialLeftConeDiagram.app _ ≫ κ = sieveRestrictionDiagram T F ∧
    simplicialLeftConePoint.app _ ≫ κ = SSet.const a ∧ IsLimitDiagram κ

omit [C.Quasicategory] in
private theorem isSieveLimit_of_sigma_eq {x y : Σ d : C _⦋0⦌, ObjectSieve d} (h : x = y)
    (F : (presheaves C) _⦋0⦌) (a : spaces.{u} _⦋0⦌) (hx : IsSieveLimit x.2 F a) :
    IsSieveLimit y.2 F a := by
  subst h; exact hx

/-- **HTT Remark 6.2.2.15 (pointwise formula for `F₀`).** For a covering sieve `S = C⁽⁰⁾_{/c}` and
every vertex `f : d ⟶ c` of `C_{/c}`, the value `F₀(f)` is the limit of `E ↦ F(E)` over the
pullback sieve `f^* S ⊆ C_{/d}`: `F₀(f) ≃ lim_{E ∈ f^* C⁽⁰⁾_{/c}} F(E)`. -/
theorem isSieveLimit_sieveLimitPresheaf (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsSieveLimit (ObjectSieve.pullback (overVertexEdge c v)
        ((overVertexEdge_target c v).symm ▸ S)) F 
      ((presheaves.vertexEquiv _ (sieveLimitPresheaf J S hS F)).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm v))) := by
  let y := (sievePullbackSection J S hS).app (op ⦋0⦌) v
  obtain ⟨κ, hκ, hpt, hlim⟩ :=
    exists_limitDiagram_projectionRightExtension_sieve J ((sourceRestriction J).app (op ⦋0⦌) F) y
  refine isSieveLimit_of_sigma_eq (sigma_coverObjectSieve_sievePullbackSection J S hS v) F _
    ⟨κ, ?_, ?_, hlim⟩
  · rw [hκ, sieveRestrictionDiagram, restrict_vertex, restrict_vertex, restrict_vertex, ← Category.assoc,
      ← Functor.map_comp, ← SSet.opFunctor.map_comp, Category.assoc, plusFiberComparison_source]
  · rw [hpt]
    congr 1

/-- The chaotic Grothendieck topology on `C`, in which every sieve covers. -/
@[expose]
def chaoticInfinityGrothendieckTopology (C : SSet.{u}) [C.Quasicategory] :
    InfinityGrothendieckTopology C where
  sieves _ := Set.univ
  top_mem' _ := trivial
  pullback_stable' _ _ _ := trivial
  transitive' _ _ _ _ _ := trivial

/-- **HTT Remark 6.2.2.15 (`F₀` for an arbitrary sieve).** For an arbitrary sieve
`S = C⁽⁰⁾_{/c} ⊆ C_{/c}`, the presheaf `F₀` on `C_{/c}`, built in the chaotic topology, where `S`
covers. -/
abbrev sieveLimitPresheafOfSieve {c : C _⦋0⦌} (S : ObjectSieve c) (F : (presheaves C) _⦋0⦌) :
    (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌ :=
  sieveLimitPresheaf (chaoticInfinityGrothendieckTopology C) S trivial F

/-- **HTT Remark 6.2.2.15 (first assertion).** For every sieve `S = C⁽⁰⁾_{/c}` (not necessarily
covering) and every vertex `f : d ⟶ c` of `C_{/c}`, the presheaf `F₀ = sieveLimitPresheafOfSieve S F`
has value `F₀(f) ≃ lim_{E ∈ f^* C⁽⁰⁾_{/c}} F(E)`. -/
theorem isSieveLimit_sieveLimitPresheafOfSieve {c : C _⦋0⦌} (S : ObjectSieve c)
    (F : (presheaves C) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsSieveLimit (ObjectSieve.pullback (overVertexEdge c v)
        ((overVertexEdge_target c v).symm ▸ S)) F 
      ((presheaves.vertexEquiv _ (sieveLimitPresheafOfSieve S F)).app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm v))) :=
  isSieveLimit_sieveLimitPresheaf _ S trivial F v

omit [C.Quasicategory] in
theorem CoveringSievePlus.restrict_comp_restrict {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    restrict g ≫ restrict f = restrict (f ≫ g) := by
  unfold restrict
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp]

/-- The natural transformation `σ^* ⟶ ρ! ≫ (restriction to C_{/c})` obtained from the unit of
`ρ! ⊣ ρ^*` by restriction along `σ`. -/
def sieveLimitToPlusHomotopy (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    SSet.Homotopy (restrict (sievePullbackSection J S hS))
      (forgetLeftExtension J ≫ restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) :=
  simplicialHomotopyOfCylinder ((forgetAdjunctionUnit J).h ≫ restrict (sievePullbackSection J S hS))
    (by rw [← Category.assoc, (forgetAdjunctionUnit J).h₀, Category.id_comp])
    (by
      rw [← Category.assoc, (forgetAdjunctionUnit J).h₁, Category.assoc,
        CoveringSievePlus.restrict_comp_restrict, sievePullbackSection_covForget])

/-- **HTT Remark 6.2.2.15 (the transformation `F₀ ⟶ F†|_{C_{/c}}`).** -/
def sieveLimitToPlus (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).Edge
      (sieveLimitPresheaf J S hS F)
      ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app (op ⦋0⦌) ((CoveringSievePlus.plus J).app (op ⦋0⦌) F)) :=
  Edge.ofSimplicialObjectHomotopy (sieveLimitToPlusHomotopy J S hS).toSimplicialObjectHomotopy
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)

end

end HigherToposTheory
