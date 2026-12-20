module

public import HigherToposTheory.Chapter3.CocartesianSliceExponentials

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Relative slice exponentials

In [HTT Corollary 3.2.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=205)
(April 2017, p. 187), the internal hom over the base is obtained from
postcomposition on exponentials of the objects freely mapped into the slice.
The section used for base change is induced by the identity map of the base.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

public section

universe u

noncomputable section

namespace HigherToposTheory.RelativeSliceExponentials

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
  simplicialSliceMonoidalClosed

variable {S X Y K : SSet.{u}}

/-- The literal internal hom between two simplicial sets over the base. -/
abbrev exponential (p : X ⟶ S) (q : Y ⟶ S) : Over S :=
  (ihom (Over.mk p)).obj (Over.mk q)

/-- The representing equivalence for strict maps over the base. Its domain
tensor on the right uses the actual pullback of `p` and `k`. -/
def transposeEquiv (p : X ⟶ S) (q : Y ⟶ S) (k : K ⟶ S) :
    (Over.mk k ⟶ exponential p q) ≃ ((Over.mk p) ⊗ (Over.mk k) ⟶ Over.mk q) :=
  ((ihom.adjunction (Over.mk p)).homEquiv _ _).symm

private abbrev graph (q : Y ⟶ S) :
    Over.mk q ⟶ (Over.star S).obj Y :=
  (Over.forgetAdjStar S).unit.app (Over.mk q)

private abbrev toBase (q : Y ⟶ S) : Over.mk q ⟶ Over.mk (𝟙 S) :=
  Over.homMk q (Category.comp_id _)

/-- The comparison from the relative exponential to the absolute exponential over the base. -/
def toAbsolute (p : X ⟶ S) (q : Y ⟶ S) :
    exponential p q ⟶ (ihom (Over.mk p)).obj ((Over.star S).obj Y) :=
  (ihom (Over.mk p)).map (graph q)

private theorem transpose_graph {T : Over S} {q : Y ⟶ S} (e : T ⟶ Over.mk q) :
    ((Over.forgetAdjStar S).homEquiv T Y).symm (e ≫ graph q) = e.left := by
  let A := Over.forgetAdjStar S
  have h : (graph q).left ≫ A.counit.app Y = 𝟙 Y :=
    A.left_triangle_components (Over.mk q)
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_counit]
  change e.left ≫ ((graph q).left ≫ A.counit.app Y) = e.left
  rw [h]
  exact Category.comp_id e.left

private theorem isPullback_graph (q : Y ⟶ S) :
    IsPullback (graph q) (toBase q)
      ((Over.star S).map q) (graph (𝟙 S)) := by
  have w : graph q ≫ (Over.star S).map q = toBase q ≫ graph (𝟙 S) :=
    ((Over.forgetAdjStar S).unit.naturality (toBase q)).symm
  let A := Over.forgetAdjStar S
  let lift (c : PullbackCone ((Over.star S).map q) (graph (𝟙 S))) :
      c.pt ⟶ Over.mk q :=
    Over.homMk ((A.homEquiv c.pt Y).symm c.fst) (by
      change (A.homEquiv c.pt Y).symm c.fst ≫ q = c.pt.hom
      rw [← A.homEquiv_naturality_right_symm, c.condition, transpose_graph]
      exact (Category.comp_id c.snd.left).symm.trans (Over.w c.snd))
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift (fun c => ?_)
    (fun _ => Over.mkIdTerminal.hom_ext _ _) (fun c m h₁ _ => ?_))
  · apply (A.homEquiv c.pt Y).symm.injective
    rw [transpose_graph]
    rfl
  · apply Over.OverMorphism.ext
    rw [← transpose_graph m, h₁]
    rfl

private def terminalIso (p : X ⟶ S) :
    exponential p (𝟙 S) ≅ Over.mk (𝟙 S) :=
  (Over.mkIdTerminal.isTerminalObj (ihom (Over.mk p))).uniqueUpToIso Over.mkIdTerminal

/-- The section of the absolute exponential into the base selected by the
structure map of `X`. -/
def baseSection (p : X ⟶ S) : S ⟶ ((ihom (Over.mk p)).obj ((Over.star S).obj S)).left :=
  ((terminalIso p).inv ≫ toAbsolute p (𝟙 S)).left

theorem baseSection_over (p : X ⟶ S) :
    baseSection p ≫ (CocartesianSliceExponentials.exponential p S).hom = 𝟙 S :=
  Over.w ((terminalIso p).inv ≫ toAbsolute p (𝟙 S))

/-- The inclusion of the relative exponential exhibits the literal
base-change square for postcomposition with `q`. -/
theorem isPullback_toAbsolute (p : X ⟶ S) (q : Y ⟶ S) :
    IsPullback (toAbsolute p q).left (exponential p q).hom
      (CocartesianSliceExponentials.postcompose p q) (baseSection p) := by
  let F := ihom (Over.mk p)
  have h := (isPullback_graph q).map F
  have h' : IsPullback (toAbsolute p q)
      (Over.mkIdTerminal.from (exponential p q))
      (F.map ((Over.star S).map q)) ((terminalIso p).inv ≫ toAbsolute p (𝟙 S)) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (terminalIso p) (Iso.refl _)
      (by simp [F, toAbsolute])
      (Over.mkIdTerminal.hom_ext _ _)
      (by simp)
      (by simp [F, toAbsolute])
  simpa [baseSection, F, CocartesianSliceExponentials.postcompose,
    CocartesianSliceExponentials.postcomposeOver] using h'.map (Over.forget S)

/-- Adjunction on the relative exponential and the adjunction through the
absolute exponential give the same map to `Y`. -/
theorem transposeEquiv_toAbsolute (p : X ⟶ S) (q : Y ⟶ S) (k : K ⟶ S)
    (e : Over.mk k ⟶ exponential p q) :
    CocartesianSliceExponentials.transposeEquiv p k Y (e ≫ toAbsolute p q) =
      (transposeEquiv p q k e).left := by
  change ((Over.forgetAdjStar S).homEquiv _ _).symm
    (uncurry (e ≫ toAbsolute p q)) = (transposeEquiv p q k e).left
  rw [toAbsolute, uncurry_natural_right]
  exact transpose_graph (uncurry e)

/-- The chosen section transposes to the structure map on the actual pullback. -/
theorem transposeEquiv_baseSection (p : X ⟶ S) :
    CocartesianSliceExponentials.transposeEquiv p (𝟙 S) S
      (Over.homMk (baseSection p) (baseSection_over p)) = pullback.fst p (𝟙 S) ≫ p := by
  have h : Over.homMk (baseSection p) (baseSection_over p) =
      (terminalIso p).inv ≫ toAbsolute p (𝟙 S) :=
    Over.OverMorphism.ext rfl
  rw [h, transposeEquiv_toAbsolute]
  have hw := Over.w (transposeEquiv p (𝟙 S) (𝟙 S) (terminalIso p).inv)
  exact (Category.comp_id _).symm.trans hw

/-- The map of the actual pullbacks corresponding to a relative family. -/
def pullbackTranspose {p : X ⟶ S} {q : Y ⟶ S} {k : K ⟶ S}
    (e : Over.mk k ⟶ exponential p q) : pullback p k ⟶ pullback q k :=
  pullback.lift (transposeEquiv p q k e).left (pullback.snd p k) (by
    have h := Over.w (transposeEquiv p q k e)
    change (transposeEquiv p q k e).left ≫ q = pullback.fst p k ≫ p at h
    exact h.trans pullback.condition)

@[reassoc (attr := simp)]
theorem pullbackTranspose_fst {p : X ⟶ S} {q : Y ⟶ S} {k : K ⟶ S}
    (e : Over.mk k ⟶ exponential p q) :
    pullbackTranspose e ≫ pullback.fst q k = (transposeEquiv p q k e).left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullbackTranspose_snd {p : X ⟶ S} {q : Y ⟶ S} {k : K ⟶ S}
    (e : Over.mk k ⟶ exponential p q) :
    pullbackTranspose e ≫ pullback.snd q k = pullback.snd p k :=
  pullback.lift_snd _ _ _

/-- HTT Corollary 3.2.2.13(1). The relative exponential is coCartesian. -/
theorem isCocartesianFibration_exponential {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (exponential p q).hom := by
  apply (isCocartesianFibration_iff_shared _).2
  exact cocartesianFibrations_of_isPullback (isPullback_toAbsolute p q)
    ((isCocartesianFibration_iff_shared _).1
      (CocartesianSliceExponentials.isCocartesianFibration_postcompose p q hp hq))

set_option backward.isDefEq.respectTransparency false in
/-- HTT Corollary 3.2.2.13(2). The marked edges are detected on the actual
map between the source and target pullbacks. -/
theorem isCocartesianEdge_exponential_iff {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCocartesianFibration q)
    {k : (Δ[1] : SSet.{u}) ⟶ S} (e : Over.mk k ⟶ exponential p q) :
    IsCocartesianEdge (exponential p q).hom e.left ↔
      ∀ a : Δ[1] ⟶ pullback p k, IsCartesianEdge (pullback.snd p k) a →
        IsCocartesianEdge (pullback.snd q k) (a ≫ pullbackTranspose e) := by
  let g := e ≫ toAbsolute p q
  let k' := g.left ≫ (CocartesianSliceExponentials.exponential p Y).hom
  let i : pullback p k' ≅ pullback p k :=
    pullback.congrHom (rfl : p = p) (Over.w g)
  have hf : i.hom ≫ pullback.fst p k = pullback.fst p k' := by
    simp [i, k', pullback.congrHom_hom]
  have hs : i.hom ≫ pullback.snd p k = pullback.snd p k' := by
    simp [i, k', pullback.congrHom_hom]
  have hSource (b : (Δ[1] : SSet.{u}) ⟶ pullback p k') :
      IsCartesianEdge (pullback.snd p k) (b ≫ i.hom) ↔
        IsCartesianEdge p (b ≫ pullback.fst p k') := by
    rw [hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p k)]
    simp only [Category.assoc, hf]
  have hTarget (b : (Δ[1] : SSet.{u}) ⟶ pullback p k') :
      IsCocartesianEdge (pullback.snd q k) ((b ≫ i.hom) ≫ pullbackTranspose e) ↔
        IsCocartesianEdge q (b ≫ CocartesianSliceExponentials.simplexTranspose p g.left) := by
    have he := CocartesianSliceExponentials.simplexTranspose_comp_eq g b (b ≫ i.hom)
      (by rw [Category.assoc, hf]) (by rw [Category.assoc, hs])
    change _ = (b ≫ i.hom) ≫ CocartesianSliceExponentials.transposeEquiv p k Y
      (e ≫ toAbsolute p q) at he
    rw [transposeEquiv_toAbsolute] at he
    rw [CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hq
      (IsPullback.of_hasPullback q k)]
    simpa only [Category.assoc, pullbackTranspose_fst] using
      (show IsCocartesianEdge q ((b ≫ i.hom) ≫ (transposeEquiv p q k e).left) ↔
          IsCocartesianEdge q (b ≫ CocartesianSliceExponentials.simplexTranspose p g.left) by rw [he])
  rw [CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
    (CocartesianSliceExponentials.isCocartesianFibration_postcompose p q hp hq)
    (isPullback_toAbsolute p q)]
  change IsCocartesianEdge (CocartesianSliceExponentials.postcompose p q) g.left ↔ _
  rw [CocartesianSliceExponentials.isCocartesianEdge_iff_isSpecialEdge hp hq]
  constructor
  · intro h a ha
    let b := a ≫ i.inv
    have hb : b ≫ i.hom = a := by simp [b]
    have hCart := (hSource b).1 (hb.symm ▸ ha)
    exact hb ▸ (hTarget b).2 (h b hCart)
  · intro h b hb
    exact (hTarget b).1 (h (b ≫ i.hom) ((hSource b).2 hb))

end HigherToposTheory.RelativeSliceExponentials
