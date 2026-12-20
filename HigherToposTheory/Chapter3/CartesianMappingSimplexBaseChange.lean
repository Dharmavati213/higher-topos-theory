module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
public import HigherToposTheory.Chapter2.ProductSimplexTests
import HigherToposTheory.Chapter3.MarkedInternalHom
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import LeanFormalizations.Quasicategories.CartesianBaseChange
import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalenceRestriction

/-!
# Cartesian mapping-simplex approximations and base change

Applying the marked-family approximation to the empty family gives the
existence assertion. The second part of HTT Proposition 3.2.2.7 follows by restricting the
printed quasi-equivalence to each standard simplex and applying the
simplex test to the actual pullback comparison.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

public section

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories

noncomputable section

/-- The native comparison after restricting the printed diagram to a simplex. -/
def cartesianMappingSimplexComparisonRestriction {m n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (h : q ≫ p = cartesianMappingSimplexProjection D)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D) ⟶ pullback p (stdSimplex.map g) :=
  pullback.lift (cartesianMappingSimplexMap D g ≫ q) (cartesianMappingSimplexProjection _)
    (by rw [Category.assoc, h]; exact (isPullback_cartesianMappingSimplexMap D g).w)

@[reassoc (attr := simp)]
theorem cartesianMappingSimplexComparisonRestriction_fst {m n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (h : q ≫ p = cartesianMappingSimplexProjection D)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    cartesianMappingSimplexComparisonRestriction D p q h g ≫ pullback.fst p (stdSimplex.map g) =
      cartesianMappingSimplexMap D g ≫ q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem cartesianMappingSimplexComparisonRestriction_snd {m n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (h : q ≫ p = cartesianMappingSimplexProjection D)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    cartesianMappingSimplexComparisonRestriction D p q h g ≫ pullback.snd p (stdSimplex.map g) =
      cartesianMappingSimplexProjection (g.toOrderHom.toFunctor.op ⋙ D) :=
  pullback.lift_snd _ _ _

private theorem cartesianMappingSimplexMap_marked {m n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌)
    {e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D)}
    (he : e ∈ cartesianMappingSimplexMarkedEdges (g.toOrderHom.toFunctor.op ⋙ D)) :
    e ≫ cartesianMappingSimplexMap D g ∈ cartesianMappingSimplexMarkedEdges D := by
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have h : SSet.yonedaEquiv.symm (⟨f, x⟩ :
      (cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D)) _⦋1⦌) ≫
      cartesianMappingSimplexMap D g = SSet.yonedaEquiv.symm
        (⟨f ≫ g, x⟩ : (cartesianMappingSimplex D) _⦋1⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [h]
  exact (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D (f ≫ g) x).2
    ((cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm _ f x).1 he)

private theorem cartesianMappingSimplexVertexInclusion_map {m n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    ((cartesianMappingSimplexVertexFiberIso (g.toOrderHom.toFunctor.op ⋙ D) i).inv ≫
      pullback.fst (cartesianMappingSimplexProjection (g.toOrderHom.toFunctor.op ⋙ D))
        (cartesianMappingSimplexVertexMap i)) ≫ cartesianMappingSimplexMap D g =
    (cartesianMappingSimplexVertexFiberIso D (g.toOrderHom i)).inv ≫
      pullback.fst (cartesianMappingSimplexProjection D)
        (cartesianMappingSimplexVertexMap (g.toOrderHom i)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, cartesianMappingSimplexVertexFiberIso_inv_fst_app,
    cartesianMappingSimplexVertexFiberIso_inv_fst_app]
  exact Sigma.ext (SimplexCategory.const_comp d.unop g i) (heq_of_eq rfl)

private theorem cartesianMappingSimplexFiberComparison_restriction {m n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (h : q ≫ p = cartesianMappingSimplexProjection D)
    (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    cartesianMappingSimplexFiberComparison (g.toOrderHom.toFunctor.op ⋙ D)
      (pullback.snd p (stdSimplex.map g)) (cartesianMappingSimplexComparisonRestriction D p q h g)
      (cartesianMappingSimplexComparisonRestriction_snd D p q h g) i ≫
      (covariantMappingSimplexRestrictionVertexFiberIso p g i).hom =
    cartesianMappingSimplexFiberComparison D p q h (g.toOrderHom i) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, covariantMappingSimplexRestrictionVertexFiberIso_hom_fst,
      cartesianMappingSimplexFiberComparison_fst_assoc, cartesianMappingSimplexComparisonRestriction_fst,
      cartesianMappingSimplexFiberComparison_fst]
    simpa only [Category.assoc] using
      congrArg (fun f ↦ f ≫ q) (cartesianMappingSimplexVertexInclusion_map D g i)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The native printed quasi-equivalence pulls back to the restricted diagram along a simplex. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.restriction {m n : ℕ}
    {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : cartesianMappingSimplex D ⟶ X}
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    IsCartesianMappingSimplexQuasiEquivalence (g.toOrderHom.toFunctor.op ⋙ D)
      (pullback.snd p (stdSimplex.map g)) (cartesianMappingSimplexComparisonRestriction D p q h.overBase g) := by
  let P := IsPullback.of_hasPullback p (stdSimplex.map g)
  refine ⟨cartesianFibrations_of_isPullback P h.cartesian,
    cartesianMappingSimplexComparisonRestriction_snd D p q h.overBase g, ?_, ?_⟩
  · intro e he
    apply HigherToposTheory.isCartesianEdge_of_isPullback P
    rw [Category.assoc, cartesianMappingSimplexComparisonRestriction_fst, ← Category.assoc]
    exact h.carriesMarked _ (cartesianMappingSimplexMap_marked D g he)
  · intro i
    apply categoricalEquivalences.of_postcomp _ (covariantMappingSimplexRestrictionVertexFiberIso p g i).hom
      (categoricalEquivalences.of_isIso _)
    rw [cartesianMappingSimplexFiberComparison_restriction]
    exact h.fiberwise (g.toOrderHom i)

private theorem categoricalEquivalences_simplexBaseChange {m n : ℕ}
    {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : cartesianMappingSimplex D ⟶ X}
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    categoricalEquivalences (baseChangeMap h.overBase (stdSimplex.map g)) := by
  let pb := isPullback_cartesianMappingSimplexMap D g
  have he : pb.isoPullback.hom ≫ baseChangeMap h.overBase (stdSimplex.map g) =
      cartesianMappingSimplexComparisonRestriction D p q h.overBase g := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc]
  apply (categoricalEquivalences.cancel_left_of_respectsIso pb.isoPullback.hom _).1
  rw [he]
  exact categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence (h.restriction g)

private theorem categoricalEquivalences_canonicalBaseChange_iff {M X S T : SSet.{u}}
    {q : M ⟶ X} {p : X ⟶ S} {r : M ⟶ S} (h : q ≫ p = r) (v : T ⟶ S) :
    categoricalEquivalences (baseChangeMap (r := q) (q := p) rfl v) ↔
      categoricalEquivalences (baseChangeMap h v) := by
  subst r
  rfl

/-- The actual pullback comparison of a printed Cartesian mapping-simplex
quasi-equivalence is a categorical equivalence after arbitrary base change. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.categoricalEquivalences_baseChangeMap {n : ℕ}
    {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : cartesianMappingSimplex D ⟶ X}
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) {T : SSet.{u}} (t : T ⟶ Δ[n]) :
    categoricalEquivalences (baseChangeMap h.overBase t) := by
  apply (categoricalEquivalences_canonicalBaseChange_iff h.overBase t).1
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
  refine (categoricalEquivalence_baseChangeMap_iff_simplex_tests q p).2 (fun m v ↦ ?_) t
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply (categoricalEquivalences_canonicalBaseChange_iff h.overBase v).2
  obtain ⟨g, rfl⟩ := stdSimplex.fullyFaithful.map_surjective v
  exact categoricalEquivalences_simplexBaseChange h g

/-- Every Cartesian fibration over a standard simplex admits a printed
mapping-simplex quasi-equivalence. This is HTT Proposition 3.2.2.7(1). -/
theorem exists_cartesianMappingSimplexQuasiEquivalence {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) :
    ∃ (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (q : cartesianMappingSimplex D ⟶ X),
      IsCartesianMappingSimplexQuasiEquivalence D p q := by
  let h := MarkedSSet.isInitialFlatBoundaryZero.isInitialObj
    (tensorRight (MarkedSSet.sharp.obj (Δ[n] : SSet.{u})))
  let s := h.to (MarkedSSet.natural p hp)
  obtain ⟨D, _, f, _, hf, _⟩ := exists_cartesianMappingSimplexApproximation hp s (h.hom_ext _ _)
  exact ⟨D, f.hom, hf⟩

end

end HigherToposTheory
