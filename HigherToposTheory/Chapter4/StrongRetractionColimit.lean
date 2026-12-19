module

public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter1.SliceNerve
import all HigherToposTheory.Chapter2.InitialFinalObjects
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.JoinExtensions
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The colimit of a strong retraction diagram

The pointwise colimit at the retract vertex in HTT Proposition 4.4.5.12
(April 9, 2017, printed p. 307,
[PDF p. 325](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=325)).

The two vertical maps in the source's comparison square are the ordinary nerve
overcategory projection at `Y` and its pullback along `Idem ⟶ Idem⁺`. Both are
isomorphisms since `Y` is terminal in the walking retract. The canonical cone
restricts to the identity edge at that terminal point, so cofinality of the
terminal point shows that every image of the cone is colimiting. Cofinality of
`Idem ⟶ Idem⁺` then gives the corresponding colimit on the relative slice.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotentEnd)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace WalkingRetract

/-- The retract object `Y` is terminal in the walking retract. -/
def isTerminalY : IsTerminal.{u} (Y : WalkingRetract) :=
  IsTerminal.ofUniqueHom
    (fun a ↦ by
      cases a
      · exact r.{u}
      · exact 𝟙 Y)
    (fun a f ↦ by
      cases a
      · exact hom_X_Y f
      · exact hom_Y_Y f)

end WalkingRetract

private theorem nerveOvercategoryIso_projection_app {D : Type u} [Category.{v} D] (y : D)
    (n : ℕ) (x : (simplicialOvercategory (nervePoint y)).obj (op ⦋n⦌)) :
    ((nerveOvercategoryIso D y).hom.app (op ⦋n⦌) x :
      ComposableArrows (Over y) n) ⋙ Over.forget y =
      (simplicialOvercategoryProjection (nervePoint y)).app (op ⦋n⦌) x := by
  let σ : (Δ[n] : SSet.{max u v}) ⟶ simplicialOvercategory (nervePoint y) :=
    SSet.yonedaEquiv.symm x
  let g := (simplicialOvercategorySimplexEquiv (nervePoint y) ⦋n⦌ x).val
  have h := nerveOvercategoryIso_hom_app_forget y n x
  have hπ := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv (nervePoint y) σ)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryStdHomEquiv,
    Equiv.trans_apply, Equiv.apply_symm_apply] at hπ
  change _ = SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ g) at hπ
  rw [h, hπ, SSet.yonedaEquiv_naturality]
  rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]

private theorem bijective_overForget_chain {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) (n : ℕ) : Function.Bijective
      (fun σ : ComposableArrows (Over y) n ↦ σ ⋙ Over.forget y) := by
  let F := Over.forget y
  let G := (Over.equivalenceOfIsTerminal hy).inverse
  have canonical (a : Over y) : G.obj (F.obj a) = a := by
    change Over.mk (hy.from a.left) = a
    rw [hy.hom_ext (hy.from a.left) a.hom]
    obtain ⟨left, right, h⟩ := a
    cases right
    rfl
  refine ⟨?_, fun σ ↦ ⟨σ ⋙ G, rfl⟩⟩
  intro σ τ e
  have eqG (γ : ComposableArrows (Over y) n) : (γ ⋙ F) ⋙ G = γ := by
    refine CategoryTheory.Functor.ext (fun j ↦ canonical (γ.obj j)) (fun i j f ↦ ?_)
    apply Over.OverMorphism.ext
    change F.map (G.map (F.map (γ.map f))) =
      F.map (eqToHom _ ≫ γ.map f ≫ eqToHom _)
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    have transport (a : Over y) :
        eqToHom (congrArg F.obj (canonical a)) = 𝟙 (F.obj a) := rfl
    have transportSymm (a : Over y) :
        eqToHom (congrArg F.obj (canonical a).symm) = 𝟙 (F.obj a) := rfl
    rw [transport, transportSymm]
    change F.map (γ.map f) = 𝟙 _ ≫ F.map (γ.map f) ≫ 𝟙 _
    simp
  change σ ⋙ F = τ ⋙ F at e
  rw [← eqG σ, ← eqG τ, e]

/-- The projection of the actual overcategory of the nerve at a terminal object
is an isomorphism. Each chain extends uniquely by its arrow to that object. -/
theorem isIso_simplicialOvercategoryProjection_nerve_of_isTerminal
    {D : Type u} [Category.{v} D] {y : D} (hy : IsTerminal y) :
    IsIso (simplicialOvercategoryProjection (nervePoint y)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  induction d using Opposite.rec with
  | op d =>
    obtain ⟨n⟩ := d
    rw [isIso_iff_bijective]
    change Function.Bijective (fun x : (simplicialOvercategory (nervePoint y)).obj
      (op ⦋n⦌) ↦ (simplicialOvercategoryProjection (nervePoint y)).app (op ⦋n⦌) x)
    simp only [← nerveOvercategoryIso_projection_app]
    exact (bijective_overForget_chain hy n).comp
      ((isIso_iff_bijective _).1
        (inferInstance : IsIso ((nerveOvercategoryIso D y).hom.app (op ⦋n⦌))))

private theorem isColimitDiagram_restrict_iff {A B C : SSet.{u}} [C.Quasicategory]
    {f : A ⟶ B} (hf : IsCofinal f) (g : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram g ↔ IsColimitDiagram (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g) := by
  let p := simplicialJoinInl B Δ[0] ≫ g
  let u := (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩
  let c := SSet.yonedaEquiv u
  let changeMap := simplicialUndercategoryChange (r := f ≫ p) p f (𝟙 C) (by simp)
  have h := hf.isInitial_simplicialUndercategoryRestrict_iff p c
  change IsInfinityColimit p c ↔ IsInfinityColimit (f ≫ p)
    (changeMap.app (op ⦋0⦌) c) at h
  rw [isInfinityColimit_iff_isColimitDiagram, isInfinityColimit_iff_isColimitDiagram] at h
  have hleft : (simplicialUndercategoryVertexEquiv p c).val = g := by
    change (simplicialUndercategoryVertexEquiv p (SSet.yonedaEquiv
      ((simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨g, rfl⟩))).val = _
    rw [← simplicialUndercategoryVertexEquiv_symm_apply, Equiv.apply_symm_apply]
  have hright : (simplicialUndercategoryVertexEquiv (f ≫ p)
      (changeMap.app (op ⦋0⦌) c)).val =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g := by
    have hc : changeMap.app (op ⦋0⦌) c = SSet.yonedaEquiv (u ≫ changeMap) :=
      (SSet.yonedaEquiv_comp u changeMap).symm
    have hc' : ∃ h', u ≫ changeMap = (simplicialUndercategoryHomEquiv (f ≫ p) Δ[0]).symm
        ⟨simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g, h'⟩ := by
      have he := simplicialUndercategoryHomEquiv_change (r := f ≫ p) p f (𝟙 C) (by simp) u
      have hr : (simplicialUndercategoryHomEquiv p Δ[0] u).val = g := by
        dsimp only [u]
        rw [Equiv.apply_symm_apply]
      have he' := he.trans (congrArg
        (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) (Category.comp_id _))
      rw [hr] at he'
      refine ⟨he' ▸ ((simplicialUndercategoryHomEquiv (f ≫ p) Δ[0])
        (u ≫ changeMap)).property, ?_⟩
      apply (simplicialUndercategoryHomEquiv (f ≫ p) Δ[0]).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext he'
    obtain ⟨h', hu⟩ := hc'
    rw [hc, hu, ← simplicialUndercategoryVertexEquiv_symm_apply, Equiv.apply_symm_apply]
  rwa [hleft, hright] at h

private theorem isColimitDiagram_constPoint {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) :
    IsColimitDiagram (SSet.const c : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let g : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C := SSet.const c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨g, SSet.comp_const _ _⟩
  have hp : IsInfinityColimit p v := by
    rw [isInfinityColimit_iff_isColimitCocone]
    have hv : (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) v =
        LeanFormalizations.Quasicategories.pointUndercategoryIdentity c := by
      change v = _
      apply Under.UnderMorphism.ext
      rw [show v = SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Δ[0]).symm
        ⟨g, SSet.comp_const _ _⟩) from simplicialUndercategoryVertexEquiv_symm_apply _ _]
      rw [← simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
      rfl
    rw [hv]
    exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity c
  rw [isInfinityColimit_iff_isColimitDiagram] at hp
  simpa only [v, Equiv.apply_symm_apply] using hp

private def terminalNerveCone {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) : simplicialJoin (nerve D) (Δ[0] : SSet.{max u v}) ⟶ nerve D :=
  letI := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal hy
  (simplicialOvercategoryHomEquiv (nervePoint y) (nerve D)
    (inv (simplicialOvercategoryProjection (nervePoint y)))).val

private theorem terminalNerveCone_inl {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) : simplicialJoinInl _ Δ[0] ≫ terminalNerveCone hy = 𝟙 (nerve D) := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal hy
  rw [terminalNerveCone, ← simplicialOvercategoryProjection_homEquiv, IsIso.inv_hom_id]

private theorem terminalNerveCone_inr {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) :
    simplicialJoinInr _ Δ[0] ≫ terminalNerveCone hy = nervePoint y :=
  (simplicialOvercategoryHomEquiv _ _ _).property

private theorem nervePoint_eq_const {D : Type u} [Category.{v} D] (y : D) :
    nervePoint y = SSet.const (nerveVertex y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact Equiv.apply_symm_apply _ _

private theorem terminalNerveCone_restrict_point {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) :
    simplicialJoinBifunctor.map (nervePoint y ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫ terminalNerveCone hy =
      SSet.const (nerveVertex y) := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal hy
  let p := nervePoint y
  let π := simplicialOvercategoryProjection p
  let g : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[0] ⟶ nerve D :=
    SSet.const (nerveVertex y)
  let e := simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{max u v})
  have hbase : simplicialJoinInl _ Δ[0] ≫ g = p := by
    exact (SSet.comp_const _ _).trans (nervePoint_eq_const y).symm
  have hcone : simplicialJoinInr _ Δ[0] ≫ g = p := by
    exact (SSet.comp_const _ _).trans (nervePoint_eq_const y).symm
  have hproj : e.symm ⟨g, hcone⟩ ≫ π = p := by
    rw [simplicialOvercategoryProjection_homEquiv]
    change _ ≫ (e (e.symm ⟨g, hcone⟩)).val = _
    rw [Equiv.apply_symm_apply]
    exact hbase
  have he : p ≫ inv π = e.symm ⟨g, hcone⟩ := by
    apply (cancel_mono π).1
    rw [hproj, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [terminalNerveCone, ← simplicialOvercategoryHomEquiv_naturality, he]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g, hcone⟩)

private theorem isColimitDiagram_terminalNerveCone {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) {C : SSet.{max u v}} [C.Quasicategory] (F : nerve D ⟶ C) :
    IsColimitDiagram (terminalNerveCone hy ≫ F) := by
  have h : IsCofinal (nervePoint y) := by
    rw [nervePoint_eq_const]
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal y).2 ⟨hy⟩).rightAnodyneExtensions_point)
  apply (isColimitDiagram_restrict_iff h _).2
  rw [← Category.assoc, terminalNerveCone_restrict_point, SSet.const_comp]
  exact isColimitDiagram_constPoint _

/-- The canonical cone on the walking idempotent in the walking retract.
It is the restriction of the actual overcategory evaluation cone at `Y`
along the inclusion of `Idem`. -/
def strongRetractionCone : simplicialJoin (Idem : SSet.{u}) Δ[0] ⟶ IdemPlus.{u} :=
  simplicialJoinBifunctor.map (idemToIdemPlus.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    terminalNerveCone WalkingRetract.isTerminalY.{u}

/-- The base of the canonical cone is the given inclusion of the walking idempotent. -/
@[reassoc (attr := simp)]
theorem strongRetractionCone_inl :
    simplicialJoinInl (Idem : SSet.{u}) Δ[0] ≫ strongRetractionCone = idemToIdemPlus := by
  rw [strongRetractionCone, ← Category.assoc,
    simplicialJoinInl_naturality (idemToIdemPlus.{u}) (𝟙 (Δ[0] : SSet.{u}))]
  rw [Category.assoc, terminalNerveCone_inl WalkingRetract.isTerminalY.{u}, Category.comp_id]

/-- The cone point is the retract vertex `Y`. -/
@[reassoc (attr := simp)]
theorem strongRetractionCone_inr :
    simplicialJoinInr (Idem : SSet.{u}) Δ[0] ≫ strongRetractionCone =
      SSet.const (nerveVertex WalkingRetract.Y) := by
  rw [strongRetractionCone, ← Category.assoc,
    simplicialJoinInr_naturality (idemToIdemPlus.{u}) (𝟙 (Δ[0] : SSet.{u})),
    Category.id_comp, terminalNerveCone_inr WalkingRetract.isTerminalY.{u}, nervePoint_eq_const]

/-- HTT Proposition 4.4.5.12 at `Y`. For every strong retraction diagram in a
quasicategory, the canonical cocone on its restriction to `Idem` is a colimit. -/
theorem isColimitDiagram_strongRetractionCone {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) : IsColimitDiagram (strongRetractionCone ≫ F) := by
  rw [strongRetractionCone, Category.assoc]
  exact (isColimitDiagram_restrict_iff isCofinal_idemToIdemPlus _).1
    (isColimitDiagram_terminalNerveCone WalkingRetract.isTerminalY F)

/-- The edge from the unique base vertex to the apex in the right cone on
the walking idempotent. -/
def strongRetractionConeLeg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin Idem Δ[0] :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      (nervePoint (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) ×ₘ 𝟙 (Δ[0] : SSet.{u}))

/-- The base-to-apex leg of the canonical cone is the actual retraction
`r : X ⟶ Y`, in the ordinary nerve of the walking retract. -/
theorem strongRetractionConeLeg_comp :
    SSet.yonedaEquiv (strongRetractionConeLeg.{u} ≫ strongRetractionCone) =
      ComposableArrows.mk₁ WalkingRetract.r.{u} := by
  let t : (Δ[1] : SSet.{u}) ⟶ IdemPlus.{u} :=
    strongRetractionConeLeg ≫ strongRetractionCone
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    congr 1
    ext i
    fin_cases i
    rfl
  have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    congr 1
    ext i
    fin_cases i
    rfl
  have hfirst : stdSimplex.δ (1 : Fin 2) ≫ t = nervePoint WalkingRetract.X := by
    dsimp only [t, strongRetractionConeLeg]
    rw [← hinl]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (simplicialJoinInl _ _),
      simplicialJoinInl_naturality, Category.assoc, strongRetractionCone_inl]
    rw [nervePoint_eq_const, idemToIdemPlus, SSet.const_comp, nervePoint_eq_const]
    congr 1
  have hlast : stdSimplex.δ (0 : Fin 2) ≫ t = nervePoint WalkingRetract.Y := by
    dsimp only [t, strongRetractionConeLeg]
    rw [← hinr]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.id_comp, strongRetractionCone_inr, nervePoint_eq_const]
  obtain ⟨a, b, f, ht⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv t)
  have ha := congrArg SSet.yonedaEquiv hfirst
  have hb := congrArg SSet.yonedaEquiv hlast
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ht, δ_one_mk₁] at ha
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ht, δ_zero_mk₁] at hb
  have ha' : a = WalkingRetract.X := by
    change nerveEquiv.symm a = SSet.yonedaEquiv (nervePoint WalkingRetract.X) at ha
    exact nerveEquiv.symm.injective (ha.trans (Equiv.apply_symm_apply _ _))
  have hb' : b = WalkingRetract.Y := by
    change nerveEquiv.symm b = SSet.yonedaEquiv (nervePoint WalkingRetract.Y) at hb
    exact nerveEquiv.symm.injective (hb.trans (Equiv.apply_symm_apply _ _))
  subst a b
  exact ht.trans (congrArg ComposableArrows.mk₁ (WalkingRetract.hom_X_Y f))

/-- The overcategory `Idem / Y` in the strong retraction diagram, formed over
the actual projection `Idem⁺ / Y ⟶ Idem⁺`. -/
abbrev strongRetractionSliceY : SSet.{u} :=
  pullback idemToIdemPlus.{u} (simplicialOvercategoryProjection
    (nervePoint WalkingRetract.Y : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}))

/-- The relative overcategory projects isomorphically to `Idem`. -/
def strongRetractionSliceYIso : (Idem : SSet.{u}) ≅ strongRetractionSliceY.{u} :=
  letI := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal WalkingRetract.isTerminalY.{u}
  (asIso (pullback.fst idemToIdemPlus.{u} _)).symm

/-- Under the relative slice isomorphism, projecting the source's upper
horizontal map back to `Idem⁺` recovers the original inclusion. -/
theorem strongRetractionSliceYIso_hom_snd_projection :
    strongRetractionSliceYIso.{u}.hom ≫ pullback.snd _ _ ≫
      simplicialOvercategoryProjection
        (nervePoint WalkingRetract.Y : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}) =
        idemToIdemPlus.{u} := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal WalkingRetract.isTerminalY.{u}
  rw [← pullback.condition]
  change strongRetractionSliceYIso.{u}.hom ≫ strongRetractionSliceYIso.{u}.inv ≫
    idemToIdemPlus.{u} = idemToIdemPlus.{u}
  exact Iso.hom_inv_id_assoc strongRetractionSliceYIso _

/-- The actual evaluation cone on the relative overcategory of the walking
idempotent at the retract vertex. -/
def strongRetractionSliceYCone :
    simplicialJoin strongRetractionSliceY.{u} (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} :=
  (simplicialOvercategoryHomEquiv (nervePoint WalkingRetract.Y) _ (pullback.snd _ _)).val

/-- The relative overcategory evaluation cone gives the canonical colimit cone
on `Idem` under the two projection isomorphisms. -/
theorem strongRetractionSliceYCone_restrict :
    simplicialJoinBifunctor.map (strongRetractionSliceYIso.{u}.hom ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫ strongRetractionSliceYCone = strongRetractionCone := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal WalkingRetract.isTerminalY.{u}
  let p : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} := nervePoint WalkingRetract.Y
  let π := simplicialOvercategoryProjection p
  have h : strongRetractionSliceYIso.{u}.hom ≫ pullback.snd _ _ =
      idemToIdemPlus.{u} ≫ inv π := by
    apply (cancel_mono π).1
    rw [Category.assoc, strongRetractionSliceYIso_hom_snd_projection,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [strongRetractionSliceYCone, ← simplicialOvercategoryHomEquiv_naturality,
    h, simplicialOvercategoryHomEquiv_naturality]
  rfl

/-- HTT Proposition 4.4.5.12 at `Y`, expressed on the source's relative
overcategory and with its actual evaluation map. -/
theorem isColimitDiagram_strongRetractionSliceYCone {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) : IsColimitDiagram (strongRetractionSliceYCone ≫ F) := by
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso strongRetractionSliceYIso.{u}.hom) _).2
  rw [← Category.assoc, strongRetractionSliceYCone_restrict]
  exact isColimitDiagram_strongRetractionCone F

end

end HigherToposTheory
