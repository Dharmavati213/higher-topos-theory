module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces

/-!
# Naturally marked mapping objects over the point

For quasicategories with their natural markings over the point, every simplicial
family is marked with a flat parameter. The actual flat marked mapping space
over the point is therefore the ordinary simplicial exponential. This is the
comparison used at vertex fibers in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- A quasicategory over the point with its equivalences marked by the natural marking. -/
noncomputable abbrev naturalOverPoint (X : SSet.{u}) [X.Quasicategory] :
    MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (natural _ (isCartesianFibration_toPoint X)) (stdSimplex.isTerminalObj₀.from X)

private theorem comp_mem_naturalOverPoint {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) {e : (Δ[1] : SSet.{u}) ⟶ X} (he : e ∈ (naturalOverPoint X).left.marked) :
    e ≫ f ∈ (naturalOverPoint Y).left.marked := by
  let d := Edge.mk' (yonedaEquiv e)
  have hd : yonedaEquiv.symm d.edge = e := Equiv.symm_apply_apply _ _
  have : IsIso (HomotopyCategory.homMk d) :=
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ d).1 (hd.symm ▸ he)
  have hm : yonedaEquiv.symm (d.map f).edge = e ≫ f := by
    change yonedaEquiv.symm ((Edge.mk' (yonedaEquiv e)).map f).edge = _
    rw [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Equiv.symm_apply_apply]
  change IsCartesianEdge (stdSimplex.isTerminalObj₀.from Y) (e ≫ f)
  rw [← hm, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀,
    ← mapHomotopyCategory_map_homMk]
  exact Functor.map_isIso (mapHomotopyCategory f) _

/-- Every simplicial family between quasicategories over the point preserves the natural
markings when the parameter has the flat marking. -/
theorem isMarkedTensorHom_naturalOverPoint_flat {X Y K : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⊗ K ⟶ Y) :
    IsMarkedTensorHom (naturalOverPoint X).left (flat.obj K) (naturalOverPoint Y).left f := by
  intro c hx hk
  obtain ⟨v, hv⟩ := (mem_flat_marked_iff K _).1 hk
  let j : X ⟶ X ⊗ K := lift (𝟙 X) (SSet.const v)
  have hj : (c ≫ fst X K) ≫ j = c := by
    apply CartesianMonoidalCategory.hom_ext
    · change ((c ≫ fst X K) ≫ lift (𝟙 X) (SSet.const v)) ≫ fst X K = c ≫ fst X K
      rw [Category.assoc, lift_fst, Category.comp_id]
    · change ((c ≫ fst X K) ≫ lift (𝟙 X) (SSet.const v)) ≫ snd X K = c ≫ snd X K
      rw [Category.assoc, lift_snd, SSet.comp_const]
      exact hv
  have hcomp : (c ≫ fst X K) ≫ (j ≫ f) = c ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hj)
  exact hcomp ▸ comp_mem_naturalOverPoint (j ≫ f) hx

private theorem ihomSubcomplex_naturalOverPoint_eq_top (X Y : SSet.{u})
    [X.Quasicategory] [Y.Quasicategory] :
    ihomSubcomplex (naturalOverPoint X).left (naturalOverPoint Y).left = ⊤ := by
  apply top_unique
  intro n a _
  exact (mem_ihomSubcomplex_iff _ _ a).2 (isMarkedTensorHom_naturalOverPoint_flat _)

private theorem flatMapOver_naturalOverPoint_eq_top (X Y : SSet.{u})
    [X.Quasicategory] [Y.Quasicategory] :
    flatMapOver (naturalOverPoint X) (naturalOverPoint Y) = ⊤ := by
  apply top_unique
  intro n a _
  exact (mem_flatMapOver_iff _ _ a).2 (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The actual flat mapping object over the point is the ordinary function space via
its two defining subcomplex inclusions. -/
noncomputable def flatMapOverPointIso (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (flatMapOver (naturalOverPoint X) (naturalOverPoint Y) : SSet.{u}) ≅ (ihom X).obj Y :=
  (Subcomplex.eqToIso (flatMapOver_naturalOverPoint_eq_top X Y) ≪≫ Subcomplex.topIso _) ≪≫
    (Subcomplex.eqToIso (ihomSubcomplex_naturalOverPoint_eq_top X Y) ≪≫ Subcomplex.topIso _)

theorem flatMapOverPointIso_hom (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (flatMapOverPointIso X Y).hom = (flatMapOver (naturalOverPoint X) (naturalOverPoint Y)).ι ≫
      (ihomSubcomplex (naturalOverPoint X).left (naturalOverPoint Y).left).ι := by
  rw [flatMapOverPointIso]
  simp only [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]
  rfl

end HigherToposTheory.MarkedSSet
