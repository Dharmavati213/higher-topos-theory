module

public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
public import LeanFormalizations.Quasicategories.PosetNerveSubsets

import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.NecklaceCubes
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import LeanFormalizations.Quasicategories.SubdivisionRightCone
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Gluing the nerve of a cofinal suborder to the greatest vertex

[HTT Lemma 5.4.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=462)
(April 9, 2017, printed p. 444). The pushout of the two literal suborder
inclusions maps by an inner-anodyne extension into the ambient nerve.

For each vertex below the greatest one, the comma category of cofinal
vertices above it is filtered. Quillen's Theorem A therefore makes the base
inclusion right anodyne. The two nerves containing the greatest vertex are
right joins with a point, so the join pushout theorem applies with the
monomorphism from the empty simplicial set to a point.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.CofinalLinearOrderGluing

universe u

noncomputable section

variable {A : Type u} [LinearOrder A] [OrderTop A]

/-- The vertices other than the greatest vertex. -/
abbrev belowTop (A : Type u) [LE A] [OrderTop A] : Set A := {a | a ≠ ⊤}

variable (B : Set A)

/-- The cofinal suborder with the original greatest vertex added. -/
abbrev withTopVertices : Set A := insert ⊤ B

variable {B} (hB : B ⊆ belowTop A)

private def subsetFunctor {S T : Set A} (h : S ⊆ T) : S ⥤ T :=
  (show Monotone (Set.inclusion h) from fun _ _ e ↦ e).functor

/-- The nerve of the inclusion of `B` into the vertices below the greatest vertex. -/
def intoBase : nerve B ⟶ nerve (belowTop A) :=
  nerveMap (subsetFunctor hB)

/-- The nerve of the inclusion of `B` into `B` with the greatest vertex added. -/
def intoTop : nerve B ⟶ nerve (withTopVertices B) :=
  nerveMap (subsetFunctor (Set.subset_insert ⊤ B))

/-- The literal inclusion of the base into the ambient nerve. -/
abbrev baseInclusion : nerve (belowTop A) ⟶ nerve A :=
  LeanFormalizations.Quasicategories.nerveSubsetInclusion (belowTop A)

/-- The literal inclusion of `B` with the greatest vertex into the ambient nerve. -/
abbrev topInclusion : nerve (withTopVertices B) ⟶ nerve A :=
  LeanFormalizations.Quasicategories.nerveSubsetInclusion (withTopVertices B)

omit [OrderTop A] in
private theorem subset_comp {S T : Set A} (h : S ⊆ T) :
    nerveMap (subsetFunctor h) ≫ LeanFormalizations.Quasicategories.nerveSubsetInclusion T =
      LeanFormalizations.Quasicategories.nerveSubsetInclusion S := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change ((LeanFormalizations.Quasicategories.nerveSubsetInclusion T).app d
    ((nerveMap (subsetFunctor h)).app d x)).obj i = _
  simp only [LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj]
  rfl

/-- The literal simplicial pushout of the two nerve inclusions. -/
abbrev glued : SSet.{u} := pushout (intoBase hB) (intoTop (B := B))

/-- The comparison from the pushout induced by the original maps into the ambient nerve. -/
def comparison : glued hB ⟶ nerve A :=
  pushout.desc baseInclusion topInclusion ((subset_comp hB).trans (subset_comp _).symm)

@[reassoc (attr := simp)]
theorem inl_comparison :
    pushout.inl (intoBase hB) (intoTop (B := B)) ≫ comparison hB = baseInclusion :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_comparison :
    pushout.inr (intoBase hB) (intoTop (B := B)) ≫ comparison hB = topInclusion :=
  pushout.inr_desc _ _ _

omit [OrderTop A] in
private theorem mem_range_subset (T : Set A) {d : SimplexCategoryᵒᵖ} (x : (nerve A).obj d) :
    x ∈ (Subcomplex.range (LeanFormalizations.Quasicategories.nerveSubsetInclusion T)).obj d ↔
      ∀ i : Fin (d.unop.len + 1), x.obj i ∈ T := by
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj]
    exact (y.obj i).property
  · intro hx
    let vertices (i : Fin (d.unop.len + 1)) : T := ⟨x.obj i, hx i⟩
    let y : (nerve T).obj d := (show Monotone vertices from fun _ _ h ↦ leOfHom (x.map (homOfLE h))).functor
    refine ⟨y, ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)⟩
    rw [LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj]
    rfl

/-- The union of the two literal nerve subcomplexes in the ambient nerve. -/
abbrev union : (nerve A).Subcomplex :=
  Subcomplex.range baseInclusion ⊔ Subcomplex.range (topInclusion (B := B))

private theorem ranges_inf :
    Subcomplex.range (baseInclusion (A := A)) ⊓ Subcomplex.range (topInclusion (B := B)) =
      Subcomplex.range (intoBase hB ≫ baseInclusion) := by
  rw [intoBase, subset_comp]
  ext d x
  change (x ∈ (Subcomplex.range baseInclusion).obj d ∧
    x ∈ (Subcomplex.range (topInclusion (B := B))).obj d) ↔ _
  simp only [baseInclusion, topInclusion, mem_range_subset]
  exact ⟨fun ⟨h₀, h₁⟩ i ↦ (Set.mem_insert_iff.mp (h₁ i)).resolve_left (h₀ i),
    fun h ↦ ⟨fun i ↦ hB (h i), fun i ↦ Set.mem_insert_of_mem _ (h i)⟩⟩

private theorem isPushout_union :
    IsPushout (intoBase hB) (intoTop (B := B))
      ((union (B := B)).lift baseInclusion le_sup_left)
      ((union (B := B)).lift topInclusion le_sup_right) := by
  have : Mono (intoBase hB ≫ baseInclusion) := by
    rw [intoBase, subset_comp]
    infer_instance
  exact Subcomplex.isPushout_of_range_sup_inf (f := intoBase hB) (g := intoTop)
    (a := baseInclusion) (b := topInclusion) (Q := union) ⟨(subset_comp hB).trans (subset_comp _).symm⟩ rfl (ranges_inf hB)

/-- The actual simplicial pushout is the union of the two nerve subcomplexes. -/
def unionIso : glued hB ≅ (union (B := B) : SSet.{u}) :=
  (isPushout_union hB).isoPushout.symm

@[reassoc (attr := simp)]
theorem unionIso_hom_ι :
    (unionIso hB).hom ≫ (union (B := B)).ι = comparison hB := by
  apply (IsPushout.of_hasPushout (intoBase hB) (intoTop (B := B))).hom_ext
  · rw [← Category.assoc, unionIso, Iso.symm_hom,
      (isPushout_union hB).inl_isoPushout_inv, Subcomplex.lift_ι, inl_comparison]
  · rw [← Category.assoc, unionIso, Iso.symm_hom,
      (isPushout_union hB).inr_isoPushout_inv, Subcomplex.lift_ι, inr_comparison]

instance : Mono (comparison hB) := by
  rw [← unionIso_hom_ι]
  infer_instance

/-- A simplex is in the image of the comparison when all its vertices lie
in one of the two original suborders. -/
theorem mem_range_comparison_iff {d : SimplexCategoryᵒᵖ} (x : (nerve A).obj d) :
    x ∈ (Subcomplex.range (comparison hB)).obj d ↔
      (∀ i : Fin (d.unop.len + 1), x.obj i ∈ belowTop A) ∨
      (∀ i : Fin (d.unop.len + 1), x.obj i ∈ withTopVertices B) := by
  have hu : Subcomplex.range (union (B := B)).ι = union := Subfunctor.range_ι _
  rw [← unionIso_hom_ι, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top, hu]
  change (x ∈ (Subcomplex.range baseInclusion).obj d ∨
    x ∈ (Subcomplex.range (topInclusion (B := B))).obj d) ↔ _
  simp only [baseInclusion, topInclusion, mem_range_subset]

private theorem rightAnodyne_intoBase (hc : ∀ a : belowTop A, ∃ b : B, a.val ≤ b.val) :
    IsRightAnodyne (intoBase hB) := by
  let : Mono (intoBase hB) := by
    have : Mono (intoBase hB ≫ baseInclusion) := by
      rw [intoBase, subset_comp]
      infer_instance
    exact mono_of_mono (intoBase hB) baseInclusion
  rw [← isCofinal_iff_isRightAnodyne_of_mono, intoBase, isCofinal_nerveMap_iff]
  intro a
  let : Nonempty B := ⟨(hc a).choose⟩
  let F := subsetFunctor hB
  have hF : F.Final :=
    ((show Monotone (Set.inclusion hB) from fun _ _ e ↦ e).final_functor_iff).2 hc
  let : CategoryTheory.IsFiltered (StructuredArrow a F) :=
    (F.final_iff_isFiltered_structuredArrow.mp hF) a
  exact isWeaklyContractible_nerve_of_isFiltered

private instance : OrderTop (withTopVertices B) where
  top := ⟨⊤, Set.mem_insert _ _⟩
  le_top _ := le_top (α := A)

private def baseOrderIso : B ≃o belowTop (withTopVertices B) where
  toFun b := ⟨Set.inclusion (Set.subset_insert ⊤ B) b, fun e ↦ hB b.property (congrArg Subtype.val e)⟩
  invFun b := ⟨b.val.val, (Set.mem_insert_iff.mp b.val.property).resolve_left
    (fun e ↦ b.property (Subtype.ext e))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def coneIso : simplicialJoin (nerve B) (Δ[0] : SSet.{u}) ≅ nerve (withTopVertices B) :=
  simplicialJoinBifunctor.mapIso
      ((NecklaceCubes.nerveIsoOfOrderIso (baseOrderIso hB)).prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫
    LeanFormalizations.Quasicategories.posetNerveRightConeIso (withTopVertices B)

set_option backward.isDefEq.respectTransparency false in
private theorem coneIso_inl :
    simplicialJoinInl (nerve B) (Δ[0] : SSet.{u}) ≫ (coneIso hB).hom = intoTop := by
  let f := (NecklaceCubes.nerveIsoOfOrderIso (baseOrderIso hB)).hom
  let e := LeanFormalizations.Quasicategories.posetNerveRightConeIso (withTopVertices B)
  change simplicialJoinInl _ _ ≫ (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ e.hom) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  refine (congrArg (f ≫ ·) (LeanFormalizations.Quasicategories.posetNerveRightConeIso_inl
    (withTopVertices B))).trans ?_
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ Subtype.ext ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coneIso_inr :
    simplicialJoinInr (nerve B) (Δ[0] : SSet.{u}) ≫ (coneIso hB).hom =
    (SSet.const (ComposableArrows.mk₀ (⊤ : withTopVertices B)) :
      Δ[0] ⟶ nerve (withTopVertices B)) := by
  let f := (NecklaceCubes.nerveIsoOfOrderIso (baseOrderIso hB)).hom
  let e := LeanFormalizations.Quasicategories.posetNerveRightConeIso (withTopVertices B)
  change simplicialJoinInr _ _ ≫ (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ e.hom) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  exact LeanFormalizations.Quasicategories.posetNerveRightConeIso_inr (withTopVertices B)

omit [OrderTop A] in
private theorem join_hom_ext {X Y : SSet.{u}} {f g : simplicialJoin X Y ⟶ nerve A}
    (hl : simplicialJoinInl X Y ≫ f = simplicialJoinInl X Y ≫ g)
    (hr : simplicialJoinInr X Y ≫ f = simplicialJoinInr X Y ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let v := SimplexCategory.const ⦋0⦌ d i
  have restrict (t : simplicialJoin X Y ⟶ nerve A) :
      (t.app (op d) x).obj i = (t.app (op ⦋0⦌) ((simplicialJoin X Y).map v.op x)).obj 0 := by
    rw [NatTrans.naturality_apply]
    rfl
  rw [restrict f, restrict g]
  rcases simplicialJoin_vertex_mem_range X Y ((simplicialJoin X Y).map v.op x) with
    ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [← hy]
    exact congrArg (fun t : X ⟶ nerve A ↦ (t.app (op ⦋0⦌) y).obj 0) hl
  · rw [← hy]
    exact congrArg (fun t : Y ⟶ nerve A ↦ (t.app (op ⦋0⦌) y).obj 0) hr

set_option backward.isDefEq.respectTransparency false in
private theorem coneComparison :
    simplicialJoinBifunctor.map (intoBase hB ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.posetNerveRightConeIso A).hom =
      (coneIso hB).hom ≫ topInclusion := by
  apply join_hom_ext
  · calc
      _ = intoBase hB ≫ baseInclusion := by
        rw [reassoc_of% (simplicialJoinInl_naturality (intoBase hB) (𝟙 (Δ[0] : SSet.{u})))]
        exact congrArg (intoBase hB ≫ ·)
          (LeanFormalizations.Quasicategories.posetNerveRightConeIso_inl A)
      _ = _ := by rw [reassoc_of% (coneIso_inl hB), intoBase, intoTop, subset_comp, subset_comp]
  · calc
      _ = (SSet.const (ComposableArrows.mk₀ (⊤ : A)) : Δ[0] ⟶ nerve A) := by
        rw [reassoc_of% (simplicialJoinInr_naturality (intoBase hB) (𝟙 (Δ[0] : SSet.{u})))]
        exact LeanFormalizations.Quasicategories.posetNerveRightConeIso_inr A
      _ = _ := by
        rw [reassoc_of% (coneIso_inr hB), SSet.const_comp]
        congr 1
        apply ComposableArrows.ext₀
        exact (LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj (withTopVertices B)
          (d := op ⦋0⦌) (ComposableArrows.mk₀ (⊤ : withTopVertices B)) 0).symm

set_option backward.isDefEq.respectTransparency false in
/-- The literal comparison is inner anodyne. Cofinality allows the empty
suborder when there are no vertices below the greatest vertex. -/
theorem innerAnodyne_comparison (hc : ∀ a : belowTop A, ∃ b : B, a.val ≤ b.val) :
    SSet.innerAnodyneExtensions (comparison hB) := by
  let E := (⊥_ SSet.{u})
  let k : E ⟶ (Δ[0] : SSet.{u}) := initial.to _
  let e₀ := simplicialJoinRightUnitIso (E := E) initialIsInitial (nerve B)
  let e₁ := simplicialJoinRightUnitIso (E := E) initialIsInitial (nerve (belowTop A))
  let e₂ := (coneIso hB).symm
  let e := LeanFormalizations.Quasicategories.posetNerveRightConeIso A
  have po := (IsPushout.of_hasPushout (intoBase hB) (intoTop (B := B))).of_iso
    e₀ e₁ e₂ (Iso.refl (glued hB))
    (f' := simplicialJoinBifunctor.map (intoBase hB ×ₘ 𝟙 E))
    (g' := simplicialJoinBifunctor.map (𝟙 (nerve B) ×ₘ k))
    (inl' := e₁.inv ≫ pushout.inl _ _) (inr' := e₂.inv ≫ pushout.inr _ _) (by
      simpa only [e₀, e₁, simplicialJoinRightUnitIso_hom] using
        (simplicialJoinInl_naturality (intoBase hB) (𝟙 E)).symm) (by
      apply (cancel_mono (coneIso hB).hom).1
      simp only [e₀, e₂, simplicialJoinRightUnitIso_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, simplicialJoinInl_naturality, Category.id_comp,
        coneIso_inl]) (by simp) (by simp)
  have h := innerAnodyneExtensions_of_isPushout_rightAnodyne_join
    (intoBase hB) (rightAnodyne_intoBase hB hc) k po (v := comparison hB ≫ e.inv) (by
      apply (cancel_mono e.hom).1
      apply (cancel_epi e₁.hom).1
      calc
        _ = baseInclusion := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, inl_comparison]
          exact e₁.hom_inv_id_assoc _
        _ = _ := by
          change _ = simplicialJoinInl _ _ ≫
            (simplicialJoinBifunctor.map (𝟙 (nerve (belowTop A)) ×ₘ k) ≫ e.hom)
          rw [reassoc_of% (simplicialJoinInl_naturality (𝟙 (nerve (belowTop A))) k)]
          exact (LeanFormalizations.Quasicategories.posetNerveRightConeIso_inl A).symm) (by
      apply (cancel_mono e.hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, inr_comparison, e₂,
        Iso.symm_inv, e, coneComparison])
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    SSet.innerAnodyneExtensions.comp_mem _ _ h (MorphismProperty.of_isIso _ e.hom)

/-- HTT Lemma 5.4.6.2 for the original nerve inclusions and their actual simplicial pushout. -/
theorem isCategoricalEquivalence_comparison (hc : ∀ a : belowTop A, ∃ b : B, a.val ≤ b.val) :
    SimplicialMap.IsCategoricalEquivalence (comparison hB) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (innerAnodyne_comparison hB hc).categoricalEquivalence

end

end HigherToposTheory.CofinalLinearOrderGluing
