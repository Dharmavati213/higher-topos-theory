module

public import HigherToposTheory.Chapter2.OvercategoryEssentialImage
public import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension

import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.JoinEndpointExtension
import LeanFormalizations.Quasicategories.JoinTriangleEquivalence

/-!
# First outer horn extension along a categorical equivalence

HTT Lemma 2.4.6.2 (April 2017, p. 136) extends a first outer horn with
invertible initial edge and a prescribed boundary of its missing face.
The missing face is the image of a simplex in the source quasicategory.
-/

public section

open CategoryTheory SSet
open HigherToposTheory (boundaryConeInitialEdge boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso
  exists_overcategoryJoin_equivalence_to_postcomp exists_overcategoryJoin_extension_of_image_initialEquivalence)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The boundary of the face opposite vertex zero, included in the first outer horn. -/
@[expose]
noncomputable def _root_.HigherToposTheory.firstOuterHornBaseBoundary (n : ℕ) :
    (∂Δ[n] : SSet.{u}) ⟶ Λ[n + 1, 0] :=
  simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[n] ≫ (prefixPointJoinBoundaryIso n).hom

/-- The boundary map follows the actual coface opposite vertex zero. -/
@[reassoc]
theorem _root_.HigherToposTheory.firstOuterHornBaseBoundary_ι (n : ℕ) :
    HigherToposTheory.firstOuterHornBaseBoundary.{u} n ≫ (horn (n + 1) 0).ι =
      (boundary n).ι ≫ stdSimplex.δ (0 : Fin (n + 2)) := by
  rw [HigherToposTheory.firstOuterHornBaseBoundary, Category.assoc, prefixPointJoinBoundaryIso_hom_ι]
  change simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[n] ≫
    simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (boundary n).ι) ≫ (prefixPointJoinStdIso n).hom = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, prefixPointJoinStdIso_base]

/-- HTT Lemma 2.4.6.2. An outer horn in the target of a categorical equivalence extends
with its missing face equal to the image of a simplex extending the prescribed source boundary. -/
theorem _root_.HigherToposTheory.exists_firstOuterHornExtension_of_categoricalEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (n : ℕ)
    (p : C ⟶ D) (hp : HigherToposTheory.SimplicialMap.IsCategoricalEquivalence p)
    (f₀ : (∂Δ[0 + n + 1] : SSet.{u}) ⟶ C) (h₀ : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ D)
    (w : HigherToposTheory.firstOuterHornBaseBoundary (0 + n + 1) ≫ h₀ = f₀ ≫ p)
    (hEdge : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (HigherToposTheory.firstOuterHornInitialEdge n ≫ h₀))))) :
    ∃ (f : (Δ[0 + n + 1] : SSet.{u}) ⟶ C) (h : (Δ[0 + n + 2] : SSet.{u}) ⟶ D),
      stdSimplex.δ (0 : Fin (0 + n + 3)) ≫ h = f ≫ p ∧
      (boundary (0 + n + 1)).ι ≫ f = f₀ ∧ (horn (0 + n + 2) 0).ι ≫ h = h₀ := by
  have hInitial := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 hEdge
  let e := prefixPointJoinBoundaryIso.{u} (0 + n + 1)
  let s := prefixPointJoinStdIso.{u} (0 + n + 1)
  let k := (boundary.{u} (0 + n + 1)).ι
  let b₀ : simplicialJoin (Δ[0] : SSet.{u}) ∂Δ[0 + n + 1] ⟶ D := e.hom ≫ h₀
  have hb₀ : simplicialJoinInr Δ[0] ∂Δ[0 + n + 1] ≫ b₀ = f₀ ≫ p :=
    (Category.assoc _ _ _).symm.trans w
  have cones :
      ∃ (a : simplicialJoin (Δ[0] : SSet.{u}) ∂Δ[0 + n + 1] ⟶ C)
        (b : simplicialJoin (Δ[1] : SSet.{u}) ∂Δ[0 + n + 1] ⟶ D),
        simplicialJoinInr Δ[0] ∂Δ[0 + n + 1] ≫ a = f₀ ∧
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ b = b₀ ∧
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ b = a ≫ p ∧
        Nonempty (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] ∂Δ[0 + n + 1] ≫ b))).InvStruct :=
    exists_overcategoryJoin_equivalence_to_postcomp f₀ p hp b₀ hb₀
  obtain ⟨a, b, ha, hb₀', hb₁, hFree⟩ := cones
  let v := SSet.yonedaEquiv.symm (boundaryFirstVertex.{u} (0 + n))
  let q := (simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v)
  have hq (i : Fin 2) :
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ v) ≫ b =
      q ≫ simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (∂Δ[0 + n + 1] : SSet.{u})) ≫ b := by
    dsimp only [q]
    rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ v)),
      ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  have hq₀ : q ≫ e.hom = HigherToposTheory.firstOuterHornInitialEdge n := by
    simpa only [q, e, v, boundaryConeInitialEdge] using
      boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso.{u} n
  have hLong :
      Nonempty (Edge.mk' (SSet.yonedaEquiv
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ v) ≫ b))).InvStruct := by
    rw [hq, hb₀']
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (q ≫ e.hom ≫ h₀))).InvStruct
    rwa [← Category.assoc, hq₀]
  have hSecond := nonempty_invStruct_join_secondEndpoint v b hFree hLong
  have haImage : Nonempty (Edge.mk' (SSet.yonedaEquiv (q ≫ a ≫ p))).InvStruct := by
    rwa [hq, hb₁] at hSecond
  have sourceExtension : ∃ aFull : simplicialJoin (Δ[0] : SSet.{u}) Δ[0 + n + 1] ⟶ C,
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ aFull = a :=
    exists_overcategoryJoin_extension_of_image_initialEquivalence n p hp a haImage
  obtain ⟨aFull, haFull⟩ := sourceExtension
  have compat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ (aFull ≫ p) =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (∂Δ[0 + n + 1] : SSet.{u})) ≫ b := by
    rw [← Category.assoc, haFull, hb₁]
  obtain ⟨H, hH₁, hHB⟩ := exists_extension_join_terminalEndpoint k (aFull ≫ p) b compat
  let f := simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0 + n + 1] ≫ aFull
  let arm := simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0 + n + 1] : SSet.{u}))
  let h := s.inv ≫ arm ≫ H
  refine ⟨f, h, ?_, ?_, ?_⟩
  · have hBase : stdSimplex.δ (0 : Fin (0 + n + 3)) ≫ s.inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0 + n + 1] := by
      change stdSimplex.δ _ ≫ (prefixPointJoinStdIso (0 + n + 1)).inv = _
      rw [← prefixPointJoinStdIso_base (0 + n + 1), Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hInr (i : Fin 2) :
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0 + n + 1] ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0 + n + 1] : SSet.{u})) =
          simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0 + n + 1] := by
      rw [simplicialJoinInr_naturality, Category.id_comp]
    calc
      stdSimplex.δ 0 ≫ h = simplicialJoinInr Δ[1] Δ[0 + n + 1] ≫ H := by
        dsimp only [h, arm]
        rw [← Category.assoc (stdSimplex.δ _), hBase, ← Category.assoc, hInr]
      _ = f ≫ p := by
        rw [← hInr 0, Category.assoc, hH₁, ← Category.assoc]
  · dsimp only [f]
    rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) k,
      Category.assoc, haFull, ha]
  · apply (cancel_epi e.hom).1
    rw [← Category.assoc, prefixPointJoinBoundaryIso_hom_ι]
    change (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ s.hom) ≫
      s.inv ≫ arm ≫ H = b₀
    rw [Category.assoc, s.hom_inv_id_assoc]
    have hComm :
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ arm =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (∂Δ[0 + n + 1] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ k) := by
      dsimp only [arm]
      simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, hComm, Category.assoc, hHB, hb₀']

end LeanFormalizations.Quasicategories
