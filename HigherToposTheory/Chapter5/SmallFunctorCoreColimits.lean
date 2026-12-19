module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits

import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability

/-!
# Strict colimits of small functor simplicial set cores

The ordinary colimit calculation in the proof of (3) ⇒ (5) of
[HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=438)
(April 2017, printed p. 420) uses the core of the actual function simplicial
set. A small domain makes its cotensor preserve the specified colimit.
Finitely many witnessed equivalence edges can be lifted to one common stage.
The evaluation comparison adapts the lean-formalizations contributors’
[finite cotensor comparison](https://github.com/higher-category-formalization/lean-formalizations/blob/32c97649131366aac2c061604732b3854bd60489/LeanFormalizations/Quasicategories/FilteredColimitFiniteCotensor.lean#L29-L40)
under the Shared [Apache-2.0 license](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LICENSE-APACHE).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem hasCardinalLT_degree_of_isKappaSmall {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hK : IsKappaSmall K κ) (n : ℕ) : HasCardinalLT (K _⦋n⦌) κ := by
  have hPresentation : HasCardinalLT (Σ x : K.N, ⦋n⦌ ⟶ ⦋x.dim⦌) κ :=
    hasCardinalLT_sigma _ κ hK fun x ↦
      hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le
  refine hPresentation.of_surjective (fun ⟨x, f⟩ ↦ K.map f.op x.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem isKappaSmall_of_degree {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hK : ∀ n : ℕ, HasCardinalLT (K _⦋n⦌) κ) : IsKappaSmall K κ := by
  have hNat : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  refine (hasCardinalLT_sigma _ κ hNat hK).of_injective
    (fun x : K.N ↦ ⟨x.dim, x.simplex⟩) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : K.nonDegenerate n ↦ SSet.N.mk z.1 z.2)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

private theorem isKappaSmall_tensor_stdSimplex {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hK : IsKappaSmall K κ)
    (n : SimplexCategory) : IsKappaSmall (K ⊗ SSet.stdSimplex.obj n) κ := by
  apply isKappaSmall_of_degree hκ
  intro d
  change HasCardinalLT ((K _⦋d⦌) × (SSet.stdSimplex.{u}.obj n).obj (op ⦋d⦌)) κ
  let : Finite ((SSet.stdSimplex.{u}.obj n).obj (op ⦋d⦌)) :=
    Finite.of_equiv _ SSet.stdSimplex.objEquiv.symm
  exact hasCardinalLT_prod hκ.le (hasCardinalLT_degree_of_isKappaSmall hK d)
    (hasCardinalLT_of_finite _ κ hκ.le)

private theorem isKappaSmall_coherentIso {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) : IsKappaSmall SSet.coherentIso.{u} κ := by
  apply isKappaSmall_of_degree hκ
  intro n
  let : Finite (SSet.coherentIso.{u} _⦋n⦌) :=
    Finite.of_equiv _ (SSet.coherentIso.simplexVerticesEquiv n).symm
  exact hasCardinalLT_of_finite _ κ hκ.le

-- This is the evaluation comparison from Shared's FilteredColimitFiniteCotensor,
-- used with cardinal presentability rather than finite presentability.
private def smallIhomEvaluationIso (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    coyoneda.obj (op (K ⊗ SSet.stdSimplex.obj n.unop)) ≅
      ihom K ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n := by
  let evaluationIso :
      coyoneda.obj (op (SSet.stdSimplex.{u}.obj n.unop)) ≅
        (evaluation SimplexCategoryᵒᵖ (Type u)).obj n :=
    NatIso.ofComponents (fun _ ↦ SSet.yonedaEquiv.toIso) (by
      intro X Y f
      ext g
      exact SSet.yonedaEquiv_comp g f)
  exact ((ihom.adjunction K).compCoyonedaIso.app (op (SSet.stdSimplex.obj n.unop))) ≪≫
    Functor.isoWhiskerLeft (ihom K) evaluationIso

/-- Cotensor with a `κ`-small simplicial set preserves ordinary `κ`-filtered colimits. -/
theorem preservesCardinalFilteredColimits_ihom {K : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hK : IsKappaSmall K κ)
    (J : Type v) [Category.{w} J] [EssentiallySmall.{u} J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (ihom K) := by
  apply preservesColimitsOfShape_of_evaluation
  intro n
  let : IsCardinalPresentable (K ⊗ SSet.stdSimplex.obj n.unop) κ :=
    isCardinalPresentable_of_isKappaSmall (isKappaSmall_tensor_stdSimplex hκ hK n.unop)
  let : PreservesColimitsOfShape J (coyoneda.obj (op (K ⊗ SSet.stdSimplex.obj n.unop))) :=
    preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall _ κ J
  exact preservesColimitsOfShape_of_natIso (smallIhomEvaluationIso K n)


private theorem exists_stage_with_inverse {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    [c.pt.Quasicategory] (j : J) (x : (F.obj j) _⦋1⦌)
    (hx : Nonempty (Edge.mk' ((c.ι.app j).app (op ⦋1⦌) x)).InvStruct) :
    ∃ (k : J) (f : j ⟶ k), Nonempty (Edge.mk' ((F.map f).app (op ⦋1⦌) x)).InvStruct := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let edge : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso := yonedaEquiv.symm SSet.coherentIso.hom.edge
  let d := yonedaEquiv.symm ((c.ι.app j).app (op ⦋1⦌) x)
  have hd : Nonempty (Edge.mk' (yonedaEquiv d)).InvStruct := by
    dsimp only [d]
    rwa [Equiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (X := c.pt) d).mp hd
  obtain ⟨k, a, ha⟩ := exists_factor_of_isKappaSmall hc (isKappaSmall_coherentIso hκ) g
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌)
  let : HasColimitsOfShape J (Type u) := hasColimitsOfShape_of_essentiallySmall J (Type u)
  let : PreservesColimit F E := by dsimp [E]; infer_instance
  have hEq : (E.mapCocone c).ι.app j x = (E.mapCocone c).ι.app k (yonedaEquiv (edge ≫ a)) := by
    change (c.ι.app j).app _ x = (c.ι.app k).app _ (yonedaEquiv (edge ≫ a))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ha, hg, Equiv.apply_symm_apply]
  obtain ⟨l, f, b, h⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves E hc)).mp hEq
  refine ⟨l, f, ⟨(SSet.coherentIso.invStructHom.map (a ≫ F.map b)).ofEq ?_⟩⟩
  change (a ≫ F.map b).app _ SSet.coherentIso.hom.edge = (F.map f).app _ x
  change (F.map f).app _ x = (F.map b).app _ (yonedaEquiv (edge ≫ a)) at h
  rw [h, SSet.yonedaEquiv_comp, show yonedaEquiv edge = _ from Equiv.apply_symm_apply _ _]
  rfl

private theorem exists_stage_core_simplex {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    [c.pt.Quasicategory] (n : SimplexCategoryᵒᵖ) (x : (equivalenceCore c.pt : SSet.{u}).obj n) :
    ∃ (j : J) (y : (equivalenceCore (F.obj j) : SSet.{u}).obj n),
      (equivalenceCoreMap (c.ι.app j)).app n y = x := by
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  let : HasColimitsOfShape J (Type u) := hasColimitsOfShape_of_essentiallySmall J (Type u)
  let : PreservesColimit F E := by dsimp [E]; infer_instance
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves E hc) x.val
  change (c.ι.app j).app n y = x.val at hy
  have hedge (θ : ⦋1⦌ ⟶ n.unop) :
      ∃ (k : J) (f : j ⟶ k),
        Nonempty (Edge.mk' ((F.map f).app (op ⦋1⦌) ((F.obj j).map θ.op y))).InvStruct := by
    apply exists_stage_with_inverse hκ hc
    have h := NatTrans.naturality_apply (c.ι.app j) θ.op y
    rw [h, hy]
    exact x.property θ
  choose k f hf using hedge
  have hθ : HasCardinalLT (⦋1⦌ ⟶ n.unop) κ := hasCardinalLT_of_finite _ κ hκ.le
  obtain ⟨m, a, b, hab⟩ := IsCardinalFiltered.wideSpan f hθ
  refine ⟨m, ⟨(F.map b).app n y, ?_⟩, ?_⟩
  · intro θ
    obtain ⟨t⟩ := hf θ
    refine ⟨(t.map (F.map (a θ))).ofEq ?_⟩
    change (F.map (a θ)).app _ ((F.map (f θ)).app _ ((F.obj j).map θ.op y)) =
      (F.obj m).map θ.op ((F.map b).app n y)
    rw [← NatTrans.naturality_apply]
    simpa only [Functor.map_comp, NatTrans.comp_app, types_comp_apply] using
      congrArg (fun g : j ⟶ m ↦ (F.map g).app _ ((F.obj j).map θ.op y)) (hab θ)
  · apply Subtype.ext
    change (c.ι.app m).app n ((F.map b).app n y) = x.val
    rw [← types_comp_apply, ← NatTrans.comp_app, c.w, hy]

/-- The actual equivalence core sends the specified colimit of quasicategories to a colimit
in simplicial sets. Eventual invertibility only needs witnesses for the edges of one simplex. -/
def isColimit_equivalenceCoreMapCocone {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory) : IsColimit (equivalenceCoreFunctor.mapCocone c) := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : c.pt.Quasicategory := quasicategory_of_filtered_isColimit hc hF
  apply evaluationJointlyReflectsColimits
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  let : HasColimitsOfShape J (Type u) := hasColimitsOfShape_of_essentiallySmall J (Type u)
  let : PreservesColimit F E := by dsimp [E]; infer_instance
  change IsColimit (E.mapCocone (equivalenceCoreFunctor.mapCocone c))
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    obtain ⟨j, y, hy⟩ := exists_stage_core_simplex hκ hc n x
    exact ⟨j, y, hy.symm⟩
  · intro j k x y h
    have h' : (E.mapCocone c).ι.app j x.val = (E.mapCocone c).ι.app k y.val :=
      congrArg Subtype.val h
    obtain ⟨l, f, g, he⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves E hc)).mp h'
    exact ⟨l, f, g, Subtype.ext he⟩

/-- In the ordinary simplicial-set colimit calculation of HTT 5.4.1.2, the core
of the function simplicial set out of a `κ`-small domain preserves the given cocone. -/
def isColimit_smallFunctorCoreMapCocone {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {K : SSet.{u}} (hK : IsKappaSmall K κ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory) :
    IsColimit ((ihom K ⋙ equivalenceCoreFunctor).mapCocone c) := by
  let : PreservesColimitsOfShape J (ihom K) := preservesCardinalFilteredColimits_ihom hκ hK J
  exact isColimit_equivalenceCoreMapCocone hκ (isColimitOfPreserves (ihom K) hc)
    (fun j ↦ letI := hF j; functorSimplicialSet_quasicategory K (F.obj j))

/-- The canonical comparison sends the colimit injections to the actual cotensor-core legs. -/
@[reassoc]
theorem colimitSmallFunctorCoreComparison_ι {J : Type v} [Category.{w} J]
    [EssentiallySmall.{u} J] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : Cardinal.aleph0 < κ) {K : SSet.{u}} (hK : IsKappaSmall K κ)
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, (F.obj j).Quasicategory)
    [HasColimit (F ⋙ (ihom K ⋙ equivalenceCoreFunctor))] (j : J) :
    colimit.ι (F ⋙ (ihom K ⋙ equivalenceCoreFunctor)) j ≫
        (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
          (isColimit_smallFunctorCoreMapCocone hκ hK hc hF)).hom =
      equivalenceCoreMap ((ihom K).map (c.ι.app j)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

end

end HigherToposTheory
