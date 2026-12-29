module

public import HigherToposTheory.Chapter4.DiagramDecompositionMixedDegeneracy
public import HigherToposTheory.Chapter4.DiagramDecompositionNondegenerateAttachment
public import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import all HigherToposTheory.Chapter4.DiagramDecompositionNondegenerateAttachment

/-!
# The degenerate prefix attachment

In [HTT Proposition 4.2.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270),
printed p. 252 (April 9, 2017), adjoining a degenerate prefix simplex attaches the
join with its lift nerve along the union of the joined boundary and the join
with the degenerate lift nerve. A full mixed prefix contributes a new simplex
only when its first lift is nondegenerate. The epimorphism on the prefix is
then determined by that nondegenerate lift even when the base is degenerate.
-/

@[expose] public section

open CategoryTheory Limits Opposite SimplexCategory SSet
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator reindex reindex_id)

universe u

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
variable {n : ℕ} (σ : K _⦋n⦌)

/-- The map of nerves from the full category of degenerate lifts. -/
abbrev degenerateLiftNerveInclusion :
    nerve (DegenerateSimplexLiftCategory F σ) ⟶ nerve (SimplexLiftCategory F σ) :=
  nerveMap (degenerateLift F σ).ι

instance mono_degenerateLiftNerveInclusion : Mono (degenerateLiftNerveInclusion F σ) := by
  refine (NatTrans.mono_iff_mono_app _).2 ?_
  rintro ⟨⟨l⟩⟩
  apply (CategoryTheory.mono_iff_injective _).2
  intro a b e
  let i := (degenerateLift F σ).ι
  change a ⋙ i = b ⋙ i at e
  refine CategoryTheory.Functor.ext (fun j ↦ ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj e j)) ?_
  intro j k f
  apply i.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom e f

/-- A chain in the lift nerve factors through the degenerate lift nerve exactly
when its first lift is degenerate. -/
theorem mem_range_degenerateLiftNerveInclusion_iff {l : ℕ}
    (c : ComposableArrows (SimplexLiftCategory F σ) l) :
    c ∈ Set.range ((degenerateLiftNerveInclusion F σ).app (op ⦋l⦌)) ↔
      degenerateLift F σ (c.obj 0) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact (d.obj 0).property
  · intro h
    let d := (degenerateLift F σ).lift c ((degenerateLift_chain_iff c).2 h)
    exact ⟨d, rfl⟩

/-- The second part of the boundary for a degenerate prefix attachment. -/
abbrev degenerateLiftJoinInclusion :
    simplicialJoin (Δ[n] : SSet.{u}) (nerve (DegenerateSimplexLiftCategory F σ)) ⟶
      simplicialJoin Δ[n] (nerve (SimplexLiftCategory F σ)) :=
  simplicialJoinBifunctor.map (𝟙 Δ[n] ×ₘ degenerateLiftNerveInclusion F σ)

private theorem map_mixed_restrict {a b k l : ℕ} (x : MixedData F a b)
    (f : Fin (k + 1) →o Fin (a + 1)) (g : Fin (l + 1) →o Fin (b + 1)) :
    (decompositionSSet F).map
        (mkHom (⟨f, g⟩ : BlockOperator (.mixed k l) (.mixed a b)).toOrderHom).op x.simplex =
      (x.restrict f g).simplex := by
  let o : BlockOperator (.mixed k l) (.mixed a b) := ⟨f, g⟩
  exact CutFamily.Simplex.restrict_of_operator x.simplex o rfl o.toOrderHom (fun _ ↦ rfl)

private theorem restrict_lift_heq {a k b l : ℕ} (x : MixedData F a b)
    (f : Fin (k + 1) →o Fin (a + 1)) (g : Fin (l + 1) →o Fin (b + 1)) (hg : g 0 = 0) :
    HEq (x.restrict f g).lift ((F.obj (x.chain.obj 0)).left.map (mkHom f).op x.lift) := by
  let y := (F.obj (x.chain.obj 0)).left.map (mkHom f).op x.lift
  have atStage (i : Fin (b + 1)) (hi : i = 0) :
      HEq ((chainMap F x.chain (Fin.zero_le i)).app _ y) y := by
    subst i
    rw [chainMap_self, NatTrans.id_app, id_apply]
  exact atStage (g 0) hg

/-- With a nondegenerate first lift, two surjective-prefix descriptions of the
same mixed data have the same prefix operator and the same full mixed data. -/
theorem eq_of_mixed_restrict_prefix_surjective {k l : ℕ} {x y : MixedData F n l}
    {f g : Fin (k + 1) →o Fin (n + 1)} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hx : x.lift ∈ (F.obj (x.chain.obj 0)).left.nonDegenerate n)
    (hy : y.lift ∈ (F.obj (y.chain.obj 0)).left.nonDegenerate n)
    (h : x.restrict f OrderHom.id = y.restrict g OrderHom.id) :
    f = g ∧ x = y := by
  obtain ⟨c, e⟩ := x
  obtain ⟨d, e'⟩ := y
  have hc := congrArg MixedData.chain h
  change reindex c OrderHom.id = reindex d OrderHom.id at hc
  rw [reindex_id, reindex_id] at hc
  subst d
  have lift_heq {z w : MixedData F k l} (h : z = w) : HEq z.lift w.lift := by
    subst w
    rfl
  have he : (F.obj (c.obj 0)).left.map (mkHom f).op e =
      (F.obj (c.obj 0)).left.map (mkHom g).op e' :=
    eq_of_heq ((restrict_lift_heq F ⟨c, e⟩ f OrderHom.id rfl).symm.trans
      ((lift_heq h).trans (restrict_lift_heq F ⟨c, e'⟩ g OrderHom.id rfl)))
  let : Epi (mkHom f) := (SimplexCategory.epi_iff_surjective).2 hf
  let : Epi (mkHom g) := (SimplexCategory.epi_iff_surjective).2 hg
  have hfg : mkHom f = mkHom g :=
    SSet.unique_nonDegenerate_map (X := (F.obj (c.obj 0)).left)
      ((F.obj (c.obj 0)).left.map (mkHom f).op e) (mkHom f) ⟨e, hx⟩ rfl
      (mkHom g) ⟨e', hy⟩ he
  have hfg' : f = g := congrArg SimplexCategory.Hom.toOrderHom hfg
  subst g
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi (mkHom f)
  apply And.intro rfl
  apply congrArg (MixedData.mk c)
  have h' := congrArg ((F.obj (c.obj 0)).left.map s.op) he
  simpa only [Function.comp_apply, ← Functor.map_comp_apply, ← op_comp, hs, op_id,
    Functor.map_id_apply] using h'

/-- A simplex whose image under an epimorphism belongs to a subcomplex
already belongs to that subcomplex. -/
private theorem mixed_restrict_prefix_mem_iff {k l : ℕ} (A : (decompositionSSet F).Subcomplex)
    (x : MixedData F n l) (f : Fin (k + 1) →o Fin (n + 1)) (hf : Function.Surjective f) :
    (x.restrict f OrderHom.id).simplex ∈ A.obj (op ⦋k + 1 + l⦌) ↔
      x.simplex ∈ A.obj (op ⦋n + 1 + l⦌) := by
  let a : ⦋k⦌ ⟶ ⦋n⦌ := mkHom f
  let : Epi a := (SimplexCategory.epi_iff_surjective).2 hf
  obtain ⟨⟨b, hb⟩⟩ := isSplitEpi_of_epi a
  have h : (x.restrict f OrderHom.id).restrict b.toOrderHom OrderHom.id = x := by
    rw [MixedData.restrict_restrict]
    have h' : f.comp b.toOrderHom = OrderHom.id :=
      congrArg SimplexCategory.Hom.toOrderHom hb
    rw [h']
    exact x.restrict_id
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← h, ← map_mixed_restrict]
    exact A.map _ hx
  · rw [← map_mixed_restrict]
    exact A.map _ hx

private theorem fullPrefix_degenerate_lift_of_mem_stage {L : ∀ k, Set (K _⦋k⦌)}
    (hL : PrefixFaceClosed L) (hσ : σ ∉ L n) {l : ℕ} (x : MixedData F n l)
    (hbase : x.base = σ)
    (hx : x.simplex ∈ (prefixFiltration F L).obj (op ⦋n + 1 + l⦌)) :
    x.lift ∈ (F.obj (x.chain.obj 0)).left.degenerate n := by
  by_contra hnd
  obtain ⟨j, e, he, c, hc⟩ := (nerve I).exists_nonDegenerate x.chain
  change x.chain = reindex c.val e.toOrderHom at hc
  have he0 : e.toOrderHom 0 = 0 := by
    obtain ⟨b, hb⟩ := (SimplexCategory.epi_iff_surjective.1 he) 0
    exact le_antisymm ((e.toOrderHom.monotone (Fin.zero_le b)).trans_eq hb) (Fin.zero_le _)
  have hobj : c.val.obj 0 = x.chain.obj 0 :=
    (congrArg c.val.obj he0).symm.trans (congrArg (fun d ↦ d.obj 0) hc.symm)
  let y : MixedData F n j :=
    ⟨c.val, cast (congrArg (fun i ↦ (F.obj i).left _⦋n⦌) hobj.symm) x.lift⟩
  have hLift : HEq y.lift x.lift := cast_heq _ _
  have hY : y.restrict OrderHom.id e.toOrderHom = x := by
    have h := restrict_lift_heq F y OrderHom.id e.toOrderHom he0
    change HEq _ ((F.obj (c.val.obj 0)).left.map (𝟙 ⦋n⦌).op y.lift) at h
    rw [op_id, Functor.map_id_apply] at h
    exact MixedData.ext_of_heq F hc.symm (h.trans hLift)
  have hyBase : y.base = σ := by
    have h := (y.base_restrict OrderHom.id e.toOrderHom).symm
    change (K.map (𝟙 ⦋n⦌).op y.base) = _ at h
    rwa [op_id, Functor.map_id_apply, hY, hbase] at h
  have hND (i : I) (h : x.chain.obj 0 = i) :
      cast (congrArg (fun a ↦ (F.obj a).left _⦋n⦌) h) x.lift ∈
        (F.obj i).left.nonDegenerate n := by
    subst i
    exact hnd
  have hyND : y.simplex ∈ (decompositionSSet F).nonDegenerate (n + 1 + j) :=
    y.simplex_mem_nonDegenerate_iff.2 ⟨hND _ hobj.symm, c.property⟩
  let : Epi e := he
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi e
  have hys : x.restrict OrderHom.id s.toOrderHom = y := by
    rw [← hY, MixedData.restrict_restrict]
    have hs' : e.toOrderHom.comp s.toOrderHom = OrderHom.id :=
      congrArg SimplexCategory.Hom.toOrderHom hs
    rw [hs']
    exact y.restrict_id
  have hy : y.simplex ∈ (prefixFiltration F L).obj (op ⦋n + 1 + j⦌) := by
    rw [← hys, ← map_mixed_restrict]
    exact (prefixFiltration F L).map _ hx
  have hm := (nonDegenerate_mem_prefixFiltration_iff F hL ⟨y.simplex, hyND⟩).1 hy
  change y.base ∈ L n at hm
  exact hσ (hyBase ▸ hm)

private theorem concreteJoinMapRight_range_iff {L Y Y' : SSet.{u}} (g : Y' ⟶ Y)
    {m : ℕ} (x : (concreteJoin L Y) _⦋m⦌) :
    x ∈ Set.range ((concreteJoinMapRight (L := L) g).app (op ⦋m⦌)) ↔
      RightIn (SSet.Subcomplex.range g) x.shape x.data := by
  constructor
  · rintro ⟨⟨s, hs, d⟩, rfl⟩
    cases s with
    | leftOnly _ => trivial
    | rightOnly l => exact ⟨d, rfl⟩
    | mixed k l => exact ⟨d.2, rfl⟩
  · obtain ⟨s, hs, d⟩ := x
    intro hx
    cases s with
    | leftOnly _ => exact ⟨⟨_, hs, (d : L _⦋_⦌)⟩, rfl⟩
    | rightOnly _ =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨⟨_, hs, (y : Y' _⦋_⦌)⟩, by
        exact congrArg (CutFamily.Simplex.mk (D := joinFamily L Y) _ hs) hy⟩
    | mixed k l =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨⟨.mixed k l, hs, (d.1, y)⟩, by
        exact congrArg (fun y ↦ (⟨_, hs, (d.1, y)⟩ : (concreteJoin L Y) _⦋m⦌)) hy⟩

private theorem concrete_degenerateLiftJoinInclusion :
    (concreteJoinIso (Δ[n] : SSet.{u}) (nerve (DegenerateSimplexLiftCategory F σ))).inv ≫
      degenerateLiftJoinInclusion F σ =
    concreteJoinMapRight (degenerateLiftNerveInclusion F σ) ≫
      (concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))).inv := by
  let e := concreteJoinIso (Δ[n] : SSet.{u}) (nerve (DegenerateSimplexLiftCategory F σ))
  let e' := concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))
  have h : degenerateLiftJoinInclusion F σ ≫ e'.hom =
      e.hom ≫ concreteJoinMapRight (degenerateLiftNerveInclusion F σ) :=
    concreteJoinComparison_naturality (degenerateLiftNerveInclusion F σ)
  apply (cancel_mono e'.hom).1
  rw [Category.assoc, h, e.inv_hom_id_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]

/-- A simplex of the actual join belongs to the degenerate-lift part of the
boundary exactly when its concrete right block lands in the degenerate lift nerve. -/
theorem mem_range_degenerateLiftJoinInclusion_iff {m : ℕ}
    (x : (concreteJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))) _⦋m⦌) :
    (concreteJoinIso _ _).inv.app (op ⦋m⦌) x ∈
        (SSet.Subcomplex.range (degenerateLiftJoinInclusion F σ)).obj (op ⦋m⦌) ↔
      RightIn (SSet.Subcomplex.range (degenerateLiftNerveInclusion F σ)) x.shape x.data := by
  let e := concreteJoinIso (Δ[n] : SSet.{u}) (nerve (DegenerateSimplexLiftCategory F σ))
  let e' := concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))
  let g := concreteJoinMapRight (L := (Δ[n] : SSet.{u})) (degenerateLiftNerveInclusion F σ)
  rw [← concreteJoinMapRight_range_iff]
  have h (y : (concreteJoin (Δ[n] : SSet.{u}) (nerve (DegenerateSimplexLiftCategory F σ))) _⦋m⦌) :
      (degenerateLiftJoinInclusion F σ).app (op ⦋m⦌) (e.inv.app (op ⦋m⦌) y) =
        e'.inv.app (op ⦋m⦌) (g.app (op ⦋m⦌) y) :=
    congrArg (fun f ↦ f.app (op ⦋m⦌) y) (concrete_degenerateLiftJoinInclusion F σ)
  constructor
  · rintro ⟨y, hy⟩
    let z := e.hom.app (op ⦋m⦌) y
    have hz : e.inv.app (op ⦋m⦌) z = y :=
      congrArg (fun f ↦ f.app (op ⦋m⦌) y) e.hom_inv_id
    have h' := h z
    rw [hz, hy] at h'
    exact ⟨z, (CategoryTheory.mono_iff_injective (e'.inv.app (op ⦋m⦌))).1 inferInstance h'.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.inv.app (op ⦋m⦌) y, h y⟩

section OldStage

variable {L : ∀ k, Set (K _⦋k⦌)} (hL : PrefixFaceClosed L)
variable (hfaces : ∀ {d} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d)

include hL hfaces

private theorem fullPrefix_mem_stage_of_degenerate_lift {l : ℕ} (x : MixedData F n l)
    (hx : x.base = σ) (hd : x.lift ∈ (F.obj (x.chain.obj 0)).left.degenerate n) :
    x.simplex ∈ (prefixFiltration F L).obj (op ⦋n + 1 + l⦌) := by
  obtain ⟨k, hk, f, hf, e, he⟩ := (SSet.mem_degenerate_iff _ _).1 hd
  let y : MixedData F k l := ⟨x.chain, e⟩
  have hxy : y.restrict f.toOrderHom OrderHom.id = x :=
    MixedData.ext_of_heq F (reindex_id x.chain)
      ((restrict_lift_heq F y f.toOrderHom OrderHom.id rfl).trans (heq_of_eq he))
  let : Epi f := hf
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi f
  let : Mono s := mono_of_mono_fac hs
  have hfb : K.map f.op y.base = σ := (y.base_restrict f.toOrderHom OrderHom.id).symm.trans
    ((congrArg MixedData.base hxy).trans hx)
  have hyb : y.base = K.map s.op σ := by
    rw [← hfb, ← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]
  have hy : y.simplex ∈ (prefixFiltration F L).obj (op ⦋k + 1 + l⦌) := by
    apply mem_prefixFiltration_of_prefixAdmitted F hL
    change y.base ∈ L k
    rw [hyb]
    exact hfaces s hk
  rw [← hxy, ← map_mixed_restrict]
  exact (prefixFiltration F L).map _ hy

private theorem prefixInclusion_mem_stage_of_degenerate (hσ : σ ∈ K.degenerate n) :
    (prefixInclusion F).app (op ⦋n⦌) σ ∈ (prefixFiltration F L).obj (op ⦋n⦌) := by
  obtain ⟨k, hk, f, hf, y, hy⟩ := (SSet.mem_degenerate_iff _ _).1 hσ
  let : Epi f := hf
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi f
  let : Mono s := mono_of_mono_fac hs
  have hys : y = K.map s.op σ := by
    rw [← hy, ← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]
  have hY : (prefixInclusion F).app (op ⦋k⦌) y ∈ (prefixFiltration F L).obj (op ⦋k⦌) := by
    apply mem_prefixFiltration_of_prefixAdmitted F hL
    change y ∈ L k
    rw [hys]
    exact hfaces s hk
  rw [← hy, NatTrans.naturality_apply (prefixInclusion F) f.op y]
  exact (prefixFiltration F L).map _ hY

private theorem eval_mem_stage_of_concrete_degenerateLiftSector (hσ : σ ∈ K.degenerate n)
    {m : ℕ} (x : (concreteJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))) _⦋m⦌)
    (hx : RightIn (SSet.Subcomplex.range (degenerateLiftNerveInclusion F σ)) x.shape x.data) :
    ((concreteJoinIso _ _).inv ≫ simplexLiftJoinMap F σ).app (op ⦋m⦌) x ∈
      (prefixFiltration F L).obj (op ⦋m⦌) := by
  rw [simplexLiftJoinMap, Iso.inv_hom_id_assoc]
  obtain ⟨s, hs, d⟩ := x
  cases s with
  | leftOnly k =>
    have hm : k = m := by simpa [Shape.total, Shape.frontCount, Shape.backCount] using hs
    subst m
    change (prefixInclusion F).app (op ⦋k⦌) ((SSet.yonedaEquiv.symm σ).app (op ⦋k⦌) d) ∈ _
    let a := SSet.stdSimplex.objEquiv (show (Δ[n] : SSet.{u}) _⦋k⦌ from d)
    have ha : (SSet.yonedaEquiv.symm σ).app (op ⦋k⦌) d = K.map a.op σ :=
      SSet.yonedaEquiv_symm_app σ (show (Δ[n] : SSet.{u}) _⦋k⦌ from d)
    rw [ha, NatTrans.naturality_apply (prefixInclusion F) a.op σ]
    exact (prefixFiltration F L).map _ (prefixInclusion_mem_stage_of_degenerate F σ hL hfaces hσ)
  | rightOnly l =>
    have hm : l = m := by simpa [Shape.total, Shape.frontCount, Shape.backCount] using hs
    subst m
    apply prefixFiltration_mono F (fun k ↦ Set.empty_subset (L k))
    rw [prefixFiltration_empty]
    exact ⟨d ⋙ Functor.Elements.π _, rfl⟩
  | mixed k l =>
    have hm : k + 1 + l = m := by
      change k + 1 + (l + 1) = m + 1 at hs
      omega
    subst m
    let y := (simplexLiftChainEquiv F σ l d.2).val
    change (y.restrict (SSet.stdSimplex.objEquiv d.1).toOrderHom OrderHom.id).simplex ∈ _
    have hdeg : y.lift ∈ (F.obj (y.chain.obj 0)).left.degenerate n :=
      (mem_range_degenerateLiftNerveInclusion_iff F σ d.2).1 hx
    rw [← map_mixed_restrict]
    exact (prefixFiltration F L).map _
      (fullPrefix_mem_stage_of_degenerate_lift F σ hL hfaces y
        (simplexLiftChainEquiv F σ l d.2).property hdeg)

/-- The join with the degenerate lift nerve evaluates inside the old stage.
On mixed generators this uses a proper front face of the lifted simplex. -/
theorem range_degenerateLiftJoinInclusion_eval_le_stage (hσ : σ ∈ K.degenerate n) :
    SSet.Subcomplex.range (degenerateLiftJoinInclusion F σ ≫ simplexLiftJoinMap F σ) ≤
      prefixFiltration F L := by
  rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
  let z := (degenerateLiftJoinInclusion F σ).app (op ⦋m⦌) y
  let c := concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))
  let x := c.hom.app (op ⦋m⦌) z
  have hx : c.inv.app (op ⦋m⦌) x = z :=
    congrArg (fun g ↦ g.app (op ⦋m⦌) z) c.hom_inv_id
  have hxRange := (mem_range_degenerateLiftJoinInclusion_iff F σ x).1
    (hx.symm ▸ (show z ∈ (SSet.Subcomplex.range (degenerateLiftJoinInclusion F σ)).obj _ from ⟨y, rfl⟩))
  have hm := eval_mem_stage_of_concrete_degenerateLiftSector F σ hL hfaces hσ x hxRange
  change (simplexLiftJoinMap F σ).app (op ⦋m⦌) (c.inv.app (op ⦋m⦌) x) ∈ _ at hm
  rwa [hx] at hm

end OldStage

/-- The joined boundary and the join with the degenerate lift nerve, as a
subcomplex of the actual joined cell. -/
def degeneratePrefixAttachmentBoundary :
    (simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))).Subcomplex :=
  SSet.Subcomplex.range (prefixAttachmentBoundary F σ) ⊔
    SSet.Subcomplex.range (degenerateLiftJoinInclusion F σ)

/-- The two pieces of the enlarged boundary meet along the join of the
ordinary boundary with the degenerate lift nerve. -/
theorem isPushout_degeneratePrefixAttachmentBoundary :
    IsPushout
      (simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u}) ×ₘ degenerateLiftNerveInclusion F σ))
      (simplicialJoinBifunctor.map ((SSet.boundary n).ι ×ₘ
        𝟙 (nerve (DegenerateSimplexLiftCategory F σ))))
      ((degeneratePrefixAttachmentBoundary F σ).lift (prefixAttachmentBoundary F σ) le_sup_left)
      ((degeneratePrefixAttachmentBoundary F σ).lift (degenerateLiftJoinInclusion F σ) le_sup_right) :=
  simplicialJoin_isPushout (SSet.boundary n).ι (degenerateLiftNerveInclusion F σ) rfl

private abbrev attachmentCellIso :=
  concreteJoinIso (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))

private abbrev ConcreteAttachmentCell :=
  concreteJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))

private theorem mem_degenerateBoundary_concrete_iff {m : ℕ} (x : (ConcreteAttachmentCell F σ) _⦋m⦌) :
    (attachmentCellIso F σ).inv.app (op ⦋m⦌) x ∈ (degeneratePrefixAttachmentBoundary F σ).obj _ ↔
      PrefixAttachmentBoundaryCut F σ x.shape x.data ∨
        RightIn (SSet.Subcomplex.range (degenerateLiftNerveInclusion F σ)) x.shape x.data := by
  let e := attachmentCellIso F σ
  have h : e.hom.app (op ⦋m⦌) (e.inv.app (op ⦋m⦌) x) = x :=
    congrArg (fun f ↦ f.app (op ⦋m⦌) x) e.inv_hom_id
  change (_ ∈ Set.range ((prefixAttachmentBoundary F σ).app (op ⦋m⦌)) ∨
    _ ∈ (SSet.Subcomplex.range (degenerateLiftJoinInclusion F σ)).obj _) ↔ _
  rw [mem_range_prefixAttachmentBoundary_iff, mem_range_degenerateLiftJoinInclusion_iff]
  change (PrefixAttachmentBoundaryCut F σ (e.hom.app (op ⦋m⦌) (e.inv.app (op ⦋m⦌) x)).shape
    (e.hom.app (op ⦋m⦌) (e.inv.app (op ⦋m⦌) x)).data ∨ _) ↔ _
  rw [h]

private theorem attachmentCellIso_inv_surjective (m : ℕ) :
    Function.Surjective ((attachmentCellIso F σ).inv.app (op ⦋m⦌)) := by
  intro x
  let e := attachmentCellIso F σ
  exact ⟨e.hom.app (op ⦋m⦌) x, congrArg (fun f ↦ f.app (op ⦋m⦌) x) e.hom_inv_id⟩

private theorem simplexLiftJoinMap_injOn_degenerateInterior {m : ℕ} :
    Set.InjOn ((simplexLiftJoinMap F σ).app (op ⦋m⦌))
      ((degeneratePrefixAttachmentBoundary F σ).obj (op ⦋m⦌))ᶜ := by
  intro x hx y hy h
  obtain ⟨⟨s, hs, a⟩, rfl⟩ := attachmentCellIso_inv_surjective F σ m x
  obtain ⟨⟨t, ht, b⟩, rfl⟩ := attachmentCellIso_inv_surjective F σ m y
  have hx' := fun e ↦ hx ((mem_degenerateBoundary_concrete_iff F σ ⟨s, hs, a⟩).2 e)
  have hy' := fun e ↦ hy ((mem_degenerateBoundary_concrete_iff F σ ⟨t, ht, b⟩).2 e)
  change ((attachmentCellIso F σ).inv ≫ simplexLiftJoinMap F σ).app _ _ =
    ((attachmentCellIso F σ).inv ≫ simplexLiftJoinMap F σ).app _ _ at h
  rw [simplexLiftJoinMap, Iso.inv_hom_id_assoc] at h
  change (⟨s, hs, (simplexLiftJoinCutHom F σ).app s a⟩ : (decompositionSSet F) _⦋m⦌) =
    ⟨t, ht, (simplexLiftJoinCutHom F σ).app t b⟩ at h
  obtain ⟨rfl, hd⟩ := CutFamily.Simplex.mk.inj h
  cases s with
  | leftOnly _ => exact (hx' (Or.inr trivial)).elim
  | rightOnly _ => exact (hx' (Or.inl trivial)).elim
  | mixed k l =>
    let c := (simplexLiftChainEquiv F σ l a.2).val
    let d := (simplexLiftChainEquiv F σ l b.2).val
    have ha : Function.Surjective (SSet.stdSimplex.objEquiv a.1).toOrderHom :=
      not_not.1 fun h ↦ hx' (Or.inl h)
    have hb : Function.Surjective (SSet.stdSimplex.objEquiv b.1).toOrderHom :=
      not_not.1 fun h ↦ hy' (Or.inl h)
    have hc : c.lift ∈ (F.obj (c.chain.obj 0)).left.nonDegenerate n := fun h ↦
      hx' (Or.inr ((mem_range_degenerateLiftNerveInclusion_iff F σ a.2).2 h))
    have hd' : d.lift ∈ (F.obj (d.chain.obj 0)).left.nonDegenerate n := fun h ↦
      hy' (Or.inr ((mem_range_degenerateLiftNerveInclusion_iff F σ b.2).2 h))
    obtain ⟨h₁, h₂⟩ := eq_of_mixed_restrict_prefix_surjective F ha hb hc hd' (eq_of_heq hd)
    have hfront : a.1 = b.1 :=
      SSet.stdSimplex.objEquiv.injective (congrArg SimplexCategory.mkHom h₁)
    have hback : a.2 = b.2 := (simplexLiftChainEquiv F σ l).injective (Subtype.ext h₂)
    have hab : a = b := Prod.ext hfront hback
    subst b
    rfl

section Successor

variable {L : ∀ k, Set (K _⦋k⦌)} (hL : PrefixFaceClosed L)
variable (hfaces : ∀ {d} (f : ⦋d⦌ ⟶ ⦋n⦌) [Mono f], d < n → K.map f.op σ ∈ L d)

/-- Evaluation along the enlarged boundary lands in the preceding stage. -/
def degeneratePrefixAttachmentBoundaryLift (hσ : σ ∈ K.degenerate n) :
    (degeneratePrefixAttachmentBoundary F σ).toSSet ⟶ (prefixFiltration F L).toSSet :=
  SSet.Subcomplex.lift ((degeneratePrefixAttachmentBoundary F σ).ι ≫ simplexLiftJoinMap F σ) (by
    rintro _ _ ⟨⟨x, hx⟩, rfl⟩
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact range_prefixAttachmentBoundary_le_stage F σ hL hfaces _ ⟨y, rfl⟩
    · exact range_degenerateLiftJoinInclusion_eval_le_stage F σ hL hfaces hσ _ ⟨y, rfl⟩)

include hL hfaces in
/-- For a fresh degenerate prefix, evaluation lands in the old stage exactly
on the enlarged boundary. -/
theorem mem_prefixFiltration_evaluation_iff_degenerateBoundary
    (hσ : σ ∈ K.degenerate n) (hfresh : σ ∉ L n) {m : ℕ}
    (z : (simplicialJoin (Δ[n] : SSet.{u}) (nerve (SimplexLiftCategory F σ))) _⦋m⦌) :
    (simplexLiftJoinMap F σ).app (op ⦋m⦌) z ∈ (prefixFiltration F L).obj (op ⦋m⦌) ↔
      z ∈ (degeneratePrefixAttachmentBoundary F σ).obj (op ⦋m⦌) := by
  refine ⟨?_, fun hz ↦ ((degeneratePrefixAttachmentBoundaryLift F σ hL hfaces hσ).app _
    ⟨z, hz⟩).property⟩
  obtain ⟨⟨s, hs, d⟩, rfl⟩ := attachmentCellIso_inv_surjective F σ m z
  intro hz
  apply (mem_degenerateBoundary_concrete_iff F σ (⟨s, hs, d⟩ : (ConcreteAttachmentCell F σ) _⦋m⦌)).2
  cases s with
  | leftOnly _ => exact Or.inr trivial
  | rightOnly _ => exact Or.inl trivial
  | mixed k l =>
    by_cases hfront : Function.Surjective (SSet.stdSimplex.objEquiv d.1).toOrderHom
    · have hm : k + 1 + l = m := by
        change k + 1 + (l + 1) = m + 1 at hs
        omega
      subst m
      let y := (simplexLiftChainEquiv F σ l d.2).val
      change ((attachmentCellIso F σ).inv ≫ simplexLiftJoinMap F σ).app _ _ ∈ _ at hz
      rw [simplexLiftJoinMap, Iso.inv_hom_id_assoc] at hz
      change (y.restrict (SSet.stdSimplex.objEquiv d.1).toOrderHom OrderHom.id).simplex ∈ _ at hz
      have hy := (mixed_restrict_prefix_mem_iff F (prefixFiltration F L) y _ hfront).1 hz
      exact Or.inr ((mem_range_degenerateLiftNerveInclusion_iff F σ d.2).2
        (fullPrefix_degenerate_lift_of_mem_stage F σ hL hfresh y
          (simplexLiftChainEquiv F σ l d.2).property hy))
    · exact Or.inl hfront

/-- Attaching a fresh degenerate prefix is the pushout of the literal enlarged
boundary inclusion into the joined cell. -/
theorem isPushout_prefixAttachment_degenerate (hσ : σ ∈ K.degenerate n) (hfresh : σ ∉ L n) :
    IsPushout (degeneratePrefixAttachmentBoundaryLift F σ hL hfaces hσ)
      (degeneratePrefixAttachmentBoundary F σ).ι
      (SSet.Subcomplex.homOfLE (prefixFiltration_mono F (subset_insertPrefix σ L)))
      (prefixAttachmentLift F σ hL hfaces) where
  w := rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono
      (r' := (prefixFiltration F L).ι.app (op ⦋m⦌))
      (b' := (simplexLiftJoinMap F σ).app (op ⦋m⦌))
      (k := (prefixFiltration F (insertPrefix σ L)).ι.app (op ⦋m⦌)) ?_ rfl rfl ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ Subtype.ext h, fun x y h ↦ ?_⟩
      have h' : x.val = (simplexLiftJoinMap F σ).app (op ⦋m⦌) y := h
      have hy := (mem_prefixFiltration_evaluation_iff_degenerateBoundary F σ hL hfaces hσ hfresh y).1
        (h' ▸ x.property)
      exact ⟨⟨y, hy⟩, Subtype.ext h'.symm, rfl⟩
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := x
      rw [prefixFiltration_insert_eq_sup_range F σ hL hfaces] at hx
      rcases hx with hx | ⟨y, hy⟩
      · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext rfl⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    · intro x y hx hy h
      exact simplexLiftJoinMap_injOn_degenerateInterior F σ
        (fun hx' ↦ hx ⟨⟨x, hx'⟩, rfl⟩) (fun hy' ↦ hy ⟨⟨y, hy'⟩, rfl⟩) h)⟩

/-- The enlarged boundary is right anodyne when the degenerate lift nerve
includes into the lift nerve by a geometric weak homotopy equivalence. -/
theorem isRightAnodyne_degeneratePrefixAttachmentBoundary
    (hg : simplicialGeometricWeakEquivalences (degenerateLiftNerveInclusion F σ)) :
    IsRightAnodyne (degeneratePrefixAttachmentBoundary F σ).ι :=
  isRightAnodyne_of_isPushout_join_weakEquivalence (SSet.boundary n).ι
    (degenerateLiftNerveInclusion F σ) hg (isPushout_degeneratePrefixAttachmentBoundary F σ).flip
    (SSet.Subcomplex.lift_ι _ _) (SSet.Subcomplex.lift_ι _ _)

include hL hfaces in
/-- Under the lift nerve weak equivalence, the actual degenerate successor
inclusion in the prefix filtration is right anodyne. -/
theorem isRightAnodyne_prefixFiltration_insert_degenerate
    (hσ : σ ∈ K.degenerate n) (hfresh : σ ∉ L n)
    (hg : simplicialGeometricWeakEquivalences (degenerateLiftNerveInclusion F σ)) :
    IsRightAnodyne (SSet.Subcomplex.homOfLE
      (prefixFiltration_mono F (subset_insertPrefix σ L))) := by
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  exact MorphismProperty.of_isPushout
    (isPushout_prefixAttachment_degenerate F σ hL hfaces hσ hfresh)
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_degeneratePrefixAttachmentBoundary F σ hg))

end Successor

end

end HigherToposTheory.DiagramDecomposition
