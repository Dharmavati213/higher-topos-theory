module

public import HigherToposTheory.Chapter4.CofinalComposition
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.SectionSpaceGluing
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Finite nonsingular graph attachment

[HTT Variant 4.2.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=274)
(April 2017, printed p. 256). Given a lift of the attaching map to a finite
nonsingular simplicial set, attaching along its graph in the product with
the standard simplex gives a finite nonsingular simplicial set. The actual
map to the original attachment is cofinal when the map from the lifted base
is cofinal. The boundary lift is an input to this step.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem nonsingular_tensor (X Y : SSet.{u}) [X.Nonsingular] [Y.Nonsingular] :
    (X ⊗ Y).Nonsingular where
  mono := by
    intro n ⟨x, hx⟩
    have h : x ∈ (⨆ (s : X.N) (t : Y.N),
        (Subcomplex.ofSimplex s.simplex).prod (Subcomplex.ofSimplex t.simplex) :
          (X ⊗ Y).Subcomplex).obj (op ⦋n⦌) := by
      rw [iSup_subcomplexOfSimplex_prod_eq_top]
      exact Set.mem_univ _
    simp only [Subcomplex.ofSimplexProd_eq_range, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range] at h
    obtain ⟨s, t, z, rfl⟩ := h
    let f := yonedaEquiv.symm s.simplex
    let g := yonedaEquiv.symm t.simplex
    have : Mono f := Nonsingular.mono' _ s.nonDegenerate
    have : Mono g := Nonsingular.mono' _ t.nonDegenerate
    have : Mono (f ⊗ₘ g) := by
      rw [NatTrans.mono_iff_mono_app]
      intro m
      rw [mono_iff_injective]
      intro a b hab
      exact Prod.ext
        (injective_of_mono (f.app m) (congrArg Prod.fst hab))
        (injective_of_mono (g.app m) (congrArg Prod.snd hab))
    have hz := (nonDegenerate_iff_of_mono (f ⊗ₘ g) z).1 hx
    have := Nonsingular.mono' z hz
    change Mono (yonedaEquiv.symm ((f ⊗ₘ g).app (op ⦋n⦌) z))
    rw [← yonedaEquiv_symm_comp]
    infer_instance

private theorem nonsingular_pushout {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C)
    [Mono f] [Mono g] [B.Nonsingular] [C.Nonsingular] : (pushout f g).Nonsingular where
  mono := by
    intro n ⟨x, hx⟩
    let sq := IsPushout.of_hasPushout f g
    have := Adhesive.mono_of_isPushout_of_mono_right sq
    have := Adhesive.mono_of_isPushout_of_mono_left sq
    have hn := sq.map ((evaluation _ _).obj (op ⦋n⦌))
    obtain ⟨y, rfl⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout hn x
    · have e : y ∈ B.nonDegenerate n := (nonDegenerate_iff_of_mono (pushout.inl f g) y).1 hx
      have := Nonsingular.mono' y e
      change Mono (yonedaEquiv.symm ((pushout.inl f g).app (op ⦋n⦌) y))
      rw [← yonedaEquiv_symm_comp]
      infer_instance
    · have e : z ∈ C.nonDegenerate n := (nonDegenerate_iff_of_mono (pushout.inr f g) z).1 hx
      have := Nonsingular.mono' z e
      change Mono (yonedaEquiv.symm ((pushout.inr f g).app (op ⦋n⦌) z))
      rw [← yonedaEquiv_symm_comp]
      infer_instance

/-- The graph of a boundary lift, using the actual inclusion of the boundary as its
second component. -/
def boundaryLiftGraph {n : ℕ} {L : SSet.{u}} (l : (boundary n : SSet.{u}) ⟶ L) :
    (boundary n : SSet.{u}) ⟶ L ⊗ (Δ[n] : SSet.{u}) :=
  lift l (boundary n).ι

/-- The first projection of the graph recovers the supplied lift. -/
@[reassoc, simp]
theorem boundaryLiftGraph_fst {n : ℕ} {L : SSet.{u}} (l : (boundary n : SSet.{u}) ⟶ L) :
    boundaryLiftGraph l ≫ fst _ _ = l :=
  lift_fst _ _

/-- The second projection of the graph is the actual boundary inclusion. -/
@[reassoc, simp]
theorem boundaryLiftGraph_snd {n : ℕ} {L : SSet.{u}} (l : (boundary n : SSet.{u}) ⟶ L) :
    boundaryLiftGraph l ≫ snd _ _ = (boundary n).ι :=
  lift_snd _ _

instance {n : ℕ} {L : SSet.{u}} (l : (boundary n : SSet.{u}) ⟶ L) :
    Mono (boundaryLiftGraph l) :=
  mono_of_mono_fac (boundaryLiftGraph_snd l)

/-- The simplex attached along the graph of a boundary lift. -/
abbrev nonsingularGraphAttachment {n : ℕ} {L : SSet.{u}} (l : (boundary n : SSet.{u}) ⟶ L) :=
  pushout (boundaryLiftGraph l) (boundary n).ι

instance {n : ℕ} {L : SSet.{u}} [L.Finite] (l : (boundary n : SSet.{u}) ⟶ L) :
    (nonsingularGraphAttachment l).Finite :=
  finite_of_epi (coprod.desc (pushout.inl _ _) (pushout.inr _ _))

instance {n : ℕ} {L : SSet.{u}} [L.Nonsingular] (l : (boundary n : SSet.{u}) ⟶ L) :
    (nonsingularGraphAttachment l).Nonsingular := by
  have : (L ⊗ (Δ[n] : SSet.{u})).Nonsingular := nonsingular_tensor _ _
  exact nonsingular_pushout (boundaryLiftGraph l) (boundary n).ι

private theorem isCofinal_fst_stdSimplex (L : SSet.{u}) (n : ℕ) :
    IsCofinal (fst L (Δ[n] : SSet.{u})) := by
  have h := (isRightAnodyne_const_stdSimplex_last.{u} n).whiskerLeft L
  apply (isCofinal_comp_iff (isCofinal_of_isRightAnodyne h) _).1
  rw [whiskerLeft_fst]
  have : IsIso (fst L (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
      ⟨tensorProductIsBinaryProduct L (Δ[0] : SSet.{u})⟩
  exact isCofinal_of_isIso _

/-- The map to the original simplex attachment. On the product it is projection followed
by the base map, and on the attached simplex it is the original simplex inclusion. -/
def nonsingularGraphAttachmentMap {n : ℕ} {L K : SSet.{u}}
    (l : (boundary n : SSet.{u}) ⟶ L) (p : L ⟶ K)
    (a : (boundary n : SSet.{u}) ⟶ K) (h : l ≫ p = a) :
    nonsingularGraphAttachment l ⟶ pushout a (boundary n).ι :=
  pushout.desc (fst L (Δ[n] : SSet.{u}) ≫ p ≫ pushout.inl _ _)
    (pushout.inr _ _) (by
      rw [← Category.assoc, ← Category.assoc, boundaryLiftGraph, lift_fst, h,
        pushout.condition])

/-- The comparison restricts on the product to the projection followed by the base map. -/
@[reassoc, simp]
theorem nonsingularGraphAttachmentMap_inl {n : ℕ} {L K : SSet.{u}}
    (l : (boundary n : SSet.{u}) ⟶ L) (p : L ⟶ K)
    (a : (boundary n : SSet.{u}) ⟶ K) (h : l ≫ p = a) :
    pushout.inl (boundaryLiftGraph l) (boundary n).ι ≫ nonsingularGraphAttachmentMap l p a h =
      fst L (Δ[n] : SSet.{u}) ≫ p ≫ pushout.inl a (boundary n).ι := by
  rw [nonsingularGraphAttachmentMap, pushout.inl_desc]

/-- The comparison preserves the actual inclusion of the attached simplex. -/
@[reassoc, simp]
theorem nonsingularGraphAttachmentMap_inr {n : ℕ} {L K : SSet.{u}}
    (l : (boundary n : SSet.{u}) ⟶ L) (p : L ⟶ K)
    (a : (boundary n : SSet.{u}) ⟶ K) (h : l ≫ p = a) :
    pushout.inr (boundaryLiftGraph l) (boundary n).ι ≫ nonsingularGraphAttachmentMap l p a h =
      pushout.inr a (boundary n).ι := by
  rw [nonsingularGraphAttachmentMap, pushout.inr_desc]

/-- Cofinality of the graph attachment comparison along a specified lift. -/
theorem isCofinal_nonsingularGraphAttachmentMap {n : ℕ} {L K : SSet.{u}}
    (l : (boundary n : SSet.{u}) ⟶ L) {p : L ⟶ K} (hp : IsCofinal p)
    (a : (boundary n : SSet.{u}) ⟶ K) (h : l ≫ p = a) :
    IsCofinal (nonsingularGraphAttachmentMap l p a h) := by
  apply (isCofinal_iff_isRightCofinal _).2
  refine isRightCofinal_of_isPushout (IsPushout.of_hasPushout a (boundary n).ι)
    (IsPushout.of_hasPushout (boundaryLiftGraph l) (boundary n).ι)
    (αA := 𝟙 _) (αB := 𝟙 _) (αT := fst L (Δ[n] : SSet.{u}) ≫ p)
    (nonsingularGraphAttachmentMap l p a h) ?_ (by simp) ?_ ?_ ?_ ?_ ?_
  · rw [boundaryLiftGraph_fst_assoc, h, Category.id_comp]
  · rw [nonsingularGraphAttachmentMap_inl, Category.assoc]
  · rw [nonsingularGraphAttachmentMap_inr, Category.id_comp]
  · exact (isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso _)
  · exact (isCofinal_iff_isRightCofinal _).1 (isCofinal_of_isIso _)
  · exact (isCofinal_iff_isRightCofinal _).1 ((isCofinal_fst_stdSimplex L n).comp hp)

end

end HigherToposTheory
