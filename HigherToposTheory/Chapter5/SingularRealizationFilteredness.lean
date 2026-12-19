module

public import HigherToposTheory.Chapter5.FilteredTopologicalCategories
public import HigherToposTheory.Chapter1.SingularHomotopyComparison
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import all HigherToposTheory.Chapter1.SingularSphereComparison
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts

/-!
# Filteredness under singularization and realization

[HTT Remark 5.3.1.6, April 9, 2017, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)
uses the actual singular and realization enrichments. We represent the
simplicial `n`-sphere by `∂Δ[n+1]`, correcting the printed dimension as
recorded in [Hub #2410](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2410).

The sphere-domain and cylinder comparisons identify each clause of the
singular transfer. For the realization transfer, the enriched unit has
actual simplicial homotopy inverses on Kan mapping spaces. A replacement
for a postcomposing vertex acts by a homotopic map on each sphere.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FilteredSimplicialCategory

/-- Postcompose in the actual enriched homs by the given vertex. -/
def postcompose {D : Type v} [EnrichedCategory SSet.{u} D] (x : D) {y z : D}
    (g : (y ⟶[SSet.{u}] z) _⦋0⦌) : (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  lift (𝟙 _) (SSet.const g) ≫ eComp SSet.{u} x y z

/-- The simplicial form of filteredness in HTT Remark 5.3.1.6. -/
def IsFiltered (D : Type v) [EnrichedCategory SSet.{u} D] : Prop :=
  (∀ (n : ℕ) (objects : Fin n → D), ∃ z : D, ∀ i,
    Nonempty ((objects i ⟶[SSet.{u}] z) _⦋0⦌)) ∧
    ∀ (x y : D) (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)),
      ∃ (z : D) (g : (y ⟶[SSet.{u}] z) _⦋0⦌) (b : (x ⟶[SSet.{u}] z) _⦋0⦌),
        Nonempty (SSet.Homotopy (f ≫ postcompose x g) (SSet.const b))

end FilteredSimplicialCategory

open FilteredSimplicialCategory SingularSphereComparison TopologicalCategory

private theorem singular_map_const {Y Z : CompactlyGeneratedWeakHausdorff.{u}} (z : Z.obj) :
    cgSingular.map (cgHom (ContinuousMap.const Y.obj z)) =
      SSet.const ((singularVertexEquiv Z).symm z) := by
  have hinj : Function.Injective (singularAdjoint (X := cgSingular.obj Y) (Y := Z)) := by
    intro a b h
    apply (cgGeometricRealizationAdjunction.homEquiv _ Z).symm.injective
    exact cgForgetToTopFullyFaithful.map_injective (TopCat.hom_ext h)
  apply hinj
  rw [← Category.id_comp (cgSingular.map (cgHom (ContinuousMap.const Y.obj z))),
    singularAdjoint_postcomp, singularAdjoint_const, Equiv.apply_symm_apply]
  ext x
  rfl

private theorem singular_postcompose (T : TopologicalCategory.{u, v}) (x : T) {y z : T}
    (g : homSpace y z) :
    postcompose (D := singularEnrichment T) x
        ((singularVertexEquiv (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z)).symm g) =
      cgSingular.map (cgHom (postcomposeHomSpace x g)) := by
  let V := CompactlyGeneratedWeakHausdorff.{u}
  let l := lift (𝟙 (x ⟶[V] y)) (cgHom (ContinuousMap.const _ g))
  change lift (𝟙 _) (SSet.const _) ≫
      (Functor.LaxMonoidal.μ cgSingular _ _) ≫ cgSingular.map (eComp V x y z) =
    cgSingular.map (l ≫ eComp V x y z)
  have hpair : lift (𝟙 _) (SSet.const ((singularVertexEquiv (y ⟶[V] z)).symm g)) ≫
      Functor.LaxMonoidal.μ cgSingular (x ⟶[V] y) (y ⟶[V] z) = cgSingular.map l := by
    let c := CartesianMonoidalCategory.prodComparisonIso cgSingular (x ⟶[V] y) (y ⟶[V] z)
    apply (cancel_mono c.hom).1
    rw [Category.assoc, show Functor.LaxMonoidal.μ cgSingular _ _ = c.inv from
      Functor.Monoidal.μ_of_cartesianMonoidalCategory _ _ _, c.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show c.hom ≫ fst _ _ = _ from
        CartesianMonoidalCategory.prodComparison_fst _ _ _, CartesianMonoidalCategory.lift_fst,
        ← Functor.map_comp, show l ≫ fst _ _ = 𝟙 _ from CartesianMonoidalCategory.lift_fst _ _]
      exact (cgSingular.map_id (x ⟶[V] y)).symm
    · rw [Category.assoc, show c.hom ≫ snd _ _ = _ from
        CartesianMonoidalCategory.prodComparison_snd _ _ _, CartesianMonoidalCategory.lift_snd,
        ← Functor.map_comp, show l ≫ snd _ _ = _ from CartesianMonoidalCategory.lift_snd _ _,
        singular_map_const]
  rw [← Category.assoc, hpair, Functor.map_comp]

private theorem singularSphereMapEquiv_nullhomotopic_iff (n : ℕ)
    {Y : CompactlyGeneratedWeakHausdorff.{u}} (f : (∂Δ[n + 1] : SSet.{u}) ⟶ cgSingular.obj Y) :
    (singularSphereMapEquiv n Y f).Nullhomotopic ↔
      ∃ b : (cgSingular.obj Y) _⦋0⦌, Nonempty (SSet.Homotopy f (SSet.const b)) := by
  rw [← singularAdjoint_nullhomotopic_iff]
  let e := realizedBoundarySphereHomeo.{u} n
  have he : singularSphereMapEquiv n Y f = (singularAdjoint f).comp e.symm := rfl
  rw [he]
  constructor
  · rintro ⟨b, ⟨H⟩⟩
    refine ⟨b, ⟨?_⟩⟩
    refine (H.comp (ContinuousMap.Homotopy.refl e)).cast ?_ (by ext x; rfl)
    ext x
    change (singularAdjoint f) (e.symm (e x)) = (singularAdjoint f) x
    rw [e.symm_apply_apply]
  · rintro ⟨b, ⟨H⟩⟩
    exact ⟨b, ⟨(H.comp (ContinuousMap.Homotopy.refl e.symm)).cast rfl (by ext x; rfl)⟩⟩

/-- A topological category is filtered precisely when its actual singular enrichment is filtered. -/
theorem isFiltered_singularEnrichment_iff (T : TopologicalCategory.{u, v}) :
    FilteredSimplicialCategory.IsFiltered.{u} (singularEnrichment T) ↔ T.IsFiltered := by
  let V := CompactlyGeneratedWeakHausdorff.{u}
  constructor
  · intro h
    constructor
    · intro n objects
      obtain ⟨z, hz⟩ := h.1 n objects
      exact ⟨z, fun i ↦ (hz i).map (singularVertexEquiv (objects i ⟶[V] z))⟩
    · intro x y n f
      let a := (singularSphereMapEquiv n (x ⟶[V] y)).symm f
      obtain ⟨z, g, b, hb⟩ := h.2 x y n a
      let p := singularVertexEquiv (y ⟶[V] z) g
      have hcomp := singular_postcompose T (show T from x) p
      rw [Equiv.symm_apply_apply] at hcomp
      have he := (singularSphereMapEquiv_nullhomotopic_iff n
        (a ≫ postcompose (D := singularEnrichment T) x g)).2 ⟨b, hb⟩
      rw [hcomp, singularSphereMapEquiv_postcompose] at he
      change ((postcomposeHomSpace x p).comp
        (singularSphereMapEquiv n (x ⟶[V] y) a)).Nullhomotopic at he
      rw [show singularSphereMapEquiv n (x ⟶[V] y) a = f from Equiv.apply_symm_apply _ _] at he
      exact ⟨z, p, he⟩
  · intro h
    constructor
    · intro n objects
      obtain ⟨z, hz⟩ := h.1 n objects
      exact ⟨z, fun i ↦ (hz i).map (singularVertexEquiv ((show T from objects i) ⟶[V] z)).symm⟩
    · intro x y n f
      obtain ⟨z, g, b, hb⟩ := h.2 x y n (singularSphereMapEquiv n ((show T from x) ⟶[V] y) f)
      let p := (singularVertexEquiv ((show T from y) ⟶[V] z)).symm g
      have hcomp := singular_postcompose T (show T from x) g
      have he : (singularSphereMapEquiv n ((show T from x) ⟶[V] z)
          (f ≫ postcompose (D := singularEnrichment T) x p)).Nullhomotopic := by
        rw [show postcompose (D := singularEnrichment T) x p = _ from hcomp,
          singularSphereMapEquiv_postcompose]
        exact ⟨b, hb⟩
      obtain ⟨q, hq⟩ := (singularSphereMapEquiv_nullhomotopic_iff n _).1 he
      exact ⟨z, p, q, hq⟩

private theorem map_postcompose {D : Type v} {E : Type w} [EnrichedCategory SSet.{u} D]
    [EnrichedCategory SSet.{u} E] (F : EnrichedFunctor SSet.{u} D E) (x : D) {y z : D}
    (g : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    postcompose x g ≫ F.map x z =
      F.map x y ≫ postcompose (F.obj x) ((F.map y z).app (op ⦋0⦌) g) := by
  have hpair : lift (𝟙 _) (SSet.const g) ≫ (F.map x y ⊗ₘ F.map y z) =
      F.map x y ≫ lift (𝟙 _) (SSet.const ((F.map y z).app (op ⦋0⦌) g)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  simp only [postcompose, Category.assoc]
  rw [F.map_comp, ← Category.assoc (lift (𝟙 _) (SSet.const g)), hpair, Category.assoc]

private theorem postcompose_homotopy_vertex {D : Type v} [EnrichedCategory SSet.{u} D]
    {K : SSet.{u}} {x y z : D} (a : K ⟶ (x ⟶[SSet.{u}] y))
    {g h : (y ⟶[SSet.{u}] z) _⦋0⦌}
    (H : SSet.Homotopy (SSet.const (X := Δ[0]) g) (SSet.const h)) :
    Nonempty (SSet.Homotopy (a ≫ postcompose x g) (a ≫ postcompose x h)) := by
  let t : K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  obtain ⟨H'⟩ := KanHomotopyCategory.homotopy_precomp t H
  have H' : SSet.Homotopy (SSet.const (X := K) g) (SSet.const h) := H'
  refine ⟨simplicialHomotopyOfCylinder
    (lift (fst K (Δ[1] : SSet.{u}) ≫ a) H'.h ≫ eComp SSet.{u} x y z) ?_ ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc]
    simp only [Category.assoc, SSet.ι₀_fst_assoc, H'.h₀, postcompose]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc]
    simp only [Category.assoc, SSet.ι₁_fst_assoc, H'.h₁, postcompose]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]

private theorem isFiltered_iff_of_homotopyEquivalences {D : Type v} {E : Type w}
    [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} D E) (ho : Function.Surjective F.obj)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex)
    (hF : ∀ x y, HasSimplicialHomotopyInverse (F.map x y)) :
    FilteredSimplicialCategory.IsFiltered.{u} D ↔ FilteredSimplicialCategory.IsFiltered.{u} E := by
  constructor
  · intro h
    constructor
    · intro n objects
      choose xs hx using fun i ↦ ho (objects i)
      obtain ⟨z, hz⟩ := h.1 n xs
      refine ⟨F.obj z, fun i ↦ ?_⟩
      rw [← hx i]
      exact (hz i).map ((F.map (xs i) z).app (op ⦋0⦌))
    · intro x y n a
      obtain ⟨x, rfl⟩ := ho x
      obtain ⟨y, rfl⟩ := ho y
      let K : SSet.{u} := ∂Δ[n + 1]
      obtain ⟨p, _, ⟨hp⟩⟩ := hF x y
      obtain ⟨z, g, b, ⟨hb⟩⟩ := h.2 x y n (a ≫ p)
      let g' := (F.map y z).app (op ⦋0⦌) g
      refine ⟨F.obj z, g', (F.map x z).app (op ⦋0⦌) b, ?_⟩
      have := hE (F.obj x) (F.obj z)
      obtain ⟨ha⟩ := KanHomotopyCategory.homotopy_precomp a hp
      have h₁ : Nonempty (SSet.Homotopy ((a ≫ p ≫ F.map x y) ≫ postcompose (F.obj x) g')
          (a ≫ postcompose (F.obj x) g')) := by
        simpa using KanHomotopyCategory.homotopy_postcomp ha (postcompose (F.obj x) g')
      have h₂ := KanHomotopyCategory.homotopy_postcomp hb (F.map x z)
      simp only [Category.assoc, map_postcompose, SSet.const_comp] at h₂
      exact (equivalence_simplicialHomotopy K _).trans
        ((equivalence_simplicialHomotopy K _).symm h₁) h₂
  · intro h
    constructor
    · intro n objects
      obtain ⟨z, hz⟩ := h.1 n (F.obj ∘ objects)
      obtain ⟨z, rfl⟩ := ho z
      refine ⟨z, fun i ↦ ?_⟩
      obtain ⟨p, _, _⟩ := hF (objects i) z
      exact (hz i).map (p.app (op ⦋0⦌))
    · intro x y n a
      let K : SSet.{u} := ∂Δ[n + 1]
      obtain ⟨z, g, b, ⟨hb⟩⟩ := h.2 (F.obj x) (F.obj y) n (a ≫ F.map x y)
      obtain ⟨z, rfl⟩ := ho z
      obtain ⟨q, _, ⟨hq⟩⟩ := hF y z
      obtain ⟨p, ⟨hp⟩, _⟩ := hF x z
      let g' := q.app (op ⦋0⦌) g
      refine ⟨z, g', p.app (op ⦋0⦌) b, ?_⟩
      have := hE (F.obj x) (F.obj z)
      have := hD x z
      obtain ⟨H⟩ := KanHomotopyCategory.homotopy_precomp
        (SSet.const (X := Δ[0]) g) hq
      have H : SSet.Homotopy (SSet.const (X := Δ[0]) ((F.map y z).app (op ⦋0⦌) g')) (SSet.const g) := by
        simpa [g'] using H
      have h₁ := postcompose_homotopy_vertex (a ≫ F.map x y) H
      have h₂ : Nonempty (SSet.Homotopy ((a ≫ postcompose x g') ≫ F.map x z)
          (SSet.const b)) := by
        rw [Category.assoc, map_postcompose, ← Category.assoc]
        exact (equivalence_simplicialHomotopy K _).trans h₁ ⟨hb⟩
      obtain ⟨hc⟩ := h₂
      have h₃ : Nonempty (SSet.Homotopy ((a ≫ postcompose x g') ≫ F.map x z ≫ p)
          (SSet.const (p.app (op ⦋0⦌) b))) := by
        simpa [Category.assoc] using KanHomotopyCategory.homotopy_postcomp hc p
      have h₄ : Nonempty (SSet.Homotopy ((a ≫ postcompose x g') ≫ F.map x z ≫ p)
          (a ≫ postcompose x g')) := by
        simpa using KanHomotopyCategory.homotopy_precomp (a ≫ postcompose x g') hp
      exact (equivalence_simplicialHomotopy K _).trans
        ((equivalence_simplicialHomotopy K _).symm h₄) h₃

/-- The actual compactly generated realization enrichment of a fibrant
simplicial category is filtered precisely when the original category is filtered. -/
theorem isFiltered_cgRealizationEnrichment_iff (D : Type v) [EnrichedCategory SSet.{u} D]
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    (cgRealizationEnrichment D).IsFiltered ↔ FilteredSimplicialCategory.IsFiltered.{u} D := by
  let T := cgRealizationEnrichment D
  rw [← isFiltered_singularEnrichment_iff T]
  symm
  refine isFiltered_iff_of_homotopyEquivalences (cgEnrichmentUnit D) (fun x ↦ ⟨x, rfl⟩)
    hD (singularEnrichmentHom_kanComplex T) ?_
  intro x y
  let A := x ⟶[SSet.{u}] y
  let B := cgSingular.obj (cgGeometricRealization.obj A)
  have : A.KanComplex := hD x y
  have : B.KanComplex := singularEnrichmentHom_kanComplex T x y
  let η : A ⟶ B := cgGeometricRealizationAdjunction.unit.app A
  change HasSimplicialHomotopyInverse η
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan η).1
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map η).1
    (cgGeometricRealization_unit_weakEquivalence (x ⟶[SSet.{u}] y))

end

end HigherToposTheory
