module

public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Strict endpoint identifications for interval adjunctions

The proof of HTT Proposition 5.2.2.8 uses an adjunction whose two endpoint
comparisons are isomorphisms. We transfer the associated left cylinder
along the common Cartesian correspondence of Proposition 5.2.1.3(3)
to the strict model of the same right functor.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (boundaryEndpointSimplex boundaryOneFamily
  boundaryOneFamily_app_endpoint boundaryOne_is_endpoint opEdgeMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "I" => (Δ[1] : SSet)

private theorem isCocartesianEdge_iff_of_equivalence_over {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (e : (I : SSet.{u}) ⟶ X) :
    IsCocartesianEdge (s ≫ p) e ↔ IsCocartesianEdge p (e ≫ s) := by
  have hComp : opFunctor.map (s ≫ p) = opFunctor.map s ≫ opFunctor.map p :=
    opFunctor.map_comp s p
  have hEdge : opEdgeMap (e ≫ s) = opEdgeMap e ≫ opFunctor.map s := by
    rw [opEdgeMap, opEdgeMap, opFunctor.map_comp, Category.assoc]
  have hp' := (categoricalFibrations_op_iff p).2 hp
  have hsp' := hComp ▸ (categoricalFibrations_op_iff (s ≫ p)).2 hsp
  have hs' := (categoricalEquivalences_op_iff s).2 hs
  unfold IsCocartesianEdge
  rw [hComp, hEdge]
  exact CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over _ _ hp' hsp' hs' _

/-- The actual left cylinder is carried in either direction along an
equivalence over the original interval and under its endpoint diagrams.
Cartesian fibrancy supplies categorical fibrancy for the relative lifting
argument. -/
theorem isAssociatedLeft_iff_of_equivalence {C D : SSet.{u}}
    (M₀ M : IntervalCorrespondence C D) (s : M₀.total ⟶ M.total) (f : C ⟶ D)
    (w : s ≫ M.projection = M₀.projection)
    (hs₀ : M₀.sourceInclusion ≫ s = M.sourceInclusion)
    (hs₁ : M₀.targetInclusion ≫ s = M.targetInclusion) (hs : categoricalEquivalences s)
    (h₀ : IsCartesianFibration M₀.projection) (h : IsCartesianFibration M.projection) :
    M₀.IsAssociatedLeft f ↔ M.IsAssociatedLeft f := by
  have hFib := h.categoricalFibrations
  have h₀Fib : categoricalFibrations (s ≫ M.projection) := w.symm ▸ h₀.categoricalFibrations
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨⟨F.hom ≫ s, ?_, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, w, F.over]
    · rw [← Category.assoc, F.atSource, hs₀]
    · rw [← Category.assoc, F.atTarget, Category.assoc, hs₁]
    · intro x
      rw [← Category.assoc]
      exact (isCocartesianEdge_iff_of_equivalence_over s M.projection hFib h₀Fib hs _).1
        (w.symm ▸ hF x)
  · rintro ⟨F, hF⟩
    obtain ⟨W, i, r, v, hi, hiEquiv, hr, hiv, hv⟩ :=
      CartesianIntervalCorrespondence.exists_retractedFactorization s M.projection h₀Fib hs
    have hrEquiv : categoricalEquivalences r := categoricalEquivalence_of_rlp_monomorphisms hr
    have hvEquiv : categoricalEquivalences v := categoricalEquivalences.of_precomp i v hiEquiv
      (hiv.symm ▸ categoricalEquivalences.id_mem _)
    have hrFib : categoricalFibrations (r ≫ M.projection) :=
      categoricalFibrations.comp_mem _ _ (fun _ _ q hq ↦ hr q hq.1) hFib
    have hvOver : v ≫ M₀.projection = r ≫ M.projection := by rw [← w, hv]
    let j := C ◁ (boundary 1).ι
    have hMonoApp (d : SimplexCategoryᵒᵖ) : Mono (j.app d) := by
      apply (mono_iff_injective _).2
      rintro ⟨a, x⟩ ⟨b, y⟩ e
      change (a, x.1) = (b, y.1) at e
      exact Prod.ext (congrArg (fun z : C.obj d × (I : SSet.{u}).obj d ↦ z.1) e)
        (Subtype.ext (congrArg (fun z : C.obj d × (I : SSet.{u}).obj d ↦ z.2) e))
    let : Mono j := NatTrans.mono_of_mono_app j
    let a := boundaryOneFamily M₀.sourceInclusion (f ≫ M₀.targetInclusion)
    have sq : CommSq (a ≫ i) j r F.hom := ⟨by
      rw [Category.assoc, hi]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨z, x⟩
      let k := stdSimplex.asOrderHom x.1 0
      have hx : x = boundaryEndpointSimplex k := boundaryOne_is_endpoint x
      change s.app d (a.app d (z, x)) = F.hom.app d (z, x.1)
      rw [hx, boundaryOneFamily_app_endpoint]
      by_cases hk : k = 0
      · rw [hk, ite_eq_left rfl]
        have hLeft := ConcreteCategory.congr_hom (NatTrans.congr_app F.atSource d) z
        have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ d) z
        exact hComp.trans hLeft.symm
      · have hk' : k = 1 := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) k hk
        rw [hk', ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        have hRight := ConcreteCategory.congr_hom (NatTrans.congr_app F.atTarget d) z
        have hComp := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Category.assoc f _ _ |>.trans (congrArg (f ≫ ·) hs₁)) d) z
        exact hComp.trans hRight.symm⟩
    obtain ⟨l⟩ := ((hr j inferInstance).sq_hasLift sq).exists_lift
    have hBoundary : j ≫ l.l ≫ v = a := by
      rw [← Category.assoc, l.fac_left, Category.assoc, hiv, Category.comp_id]
    have hEnd (k : Fin 2) : IntervalCorrespondence.intervalFace C k ≫ (l.l ≫ v) =
        if k = 0 then M₀.sourceInclusion else f ≫ M₀.targetInclusion := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      let x : (∂Δ[1] : SSet.{u}).obj d := boundaryEndpointSimplex k
      let pair : (C ⊗ (∂Δ[1] : SSet.{u})).obj d := (z, x)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hBoundary d) pair).trans
        (boundaryOneFamily_app_endpoint _ _ k z)
    refine ⟨⟨l.l ≫ v, ?_, hEnd 0, hEnd 1⟩, ?_⟩
    · rw [Category.assoc, hvOver, ← Category.assoc, l.fac_right, F.over]
    · intro x
      let e := IntervalCorrespondence.intervalEdge x ≫ l.l
      have he : IsCocartesianEdge M.projection (e ≫ r) := by
        dsimp only [e]
        rw [Category.assoc, l.fac_right]
        exact hF x
      have hrCart := (isCocartesianEdge_iff_of_equivalence_over r M.projection
        hFib hrFib hrEquiv e).2 he
      have hvCart := (isCocartesianEdge_iff_of_equivalence_over v M₀.projection
        h₀.categoricalFibrations (hvOver.symm ▸ hrFib) hvEquiv e).1 (hvOver.symm ▸ hrCart)
      simpa only [e, Category.assoc] using hvCart

/-- Every adjunction can be realized on the strict Cartesian
correspondence of its right functor, with the original associated left
functor. -/
theorem isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint
    {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    (CartesianIntervalCorrespondence.correspondence g).IsAssociatedLeft f := by
  obtain ⟨M, hF, hG⟩ := h
  let hC : C.Quasicategory := M.sourceQuasicategory
  let hD : D.Quasicategory := M.targetQuasicategory
  let N := CartesianIntervalCorrespondence.correspondence g
  have hN := CartesianIntervalCorrespondence.isCartesianFibration_correspondence g
  obtain ⟨W, a, b, hW, _, ha, hb, wa, wb, ha₀, hb₀, ha₁, hb₁⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence
      M.toIntervalCorrespondence N g M.cartesian hN hG (CartesianIntervalCorrespondence.isAssociatedRight g)
  have hFW := (isAssociatedLeft_iff_of_equivalence W M.toIntervalCorrespondence a f
    wa ha₀ ha₁ ha hW M.cartesian).2 hF
  exact (isAssociatedLeft_iff_of_equivalence W N b f wb hb₀ hb₁ hb hW hN).1 hFW

/-- For the strict Cartesian correspondence of the prescribed right
functor, an associated left cylinder supplies the full bicartesian
adjunction on the same interval. -/
theorem isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (g : D ⟶ C) :
    IsQuasicategoryLeftAdjoint f g ↔
      (CartesianIntervalCorrespondence.correspondence g).IsAssociatedLeft f := by
  refine ⟨isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint, fun hF ↦ ?_⟩
  let N := CartesianIntervalCorrespondence.correspondence g
  have hCart : IsCartesianFibration N.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence g
  let : InnerFibration N.projection := hCart.innerFibration
  exact ⟨{ toIntervalCorrespondence := N
           sourceQuasicategory := inferInstance
           targetQuasicategory := inferInstance
           cartesian := hCart
           cocartesian := N.isCocartesianFibration_of_associatedLeft hF },
    hF, CartesianIntervalCorrespondence.isAssociatedRight g⟩

end

end HigherToposTheory
