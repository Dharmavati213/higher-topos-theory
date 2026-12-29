import HigherToposTheory.Chapter2.OvercategoryEssentialImage

/-! A target cone with the other vertex of the walking isomorphism as its apex. -/

open CategoryTheory HigherToposTheory SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories (kanComplex_standardPoint
  simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr)

example :
    ∃ e : (Δ[1] : SSet.{0}) ⟶ coherentIso.{0},
      stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const coherentIso.x₁ ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = coherentIso.sourceInclusion ∧
      (stdSimplex.δ (1 : Fin 2) ≫ e) ≠ (stdSimplex.δ (0 : Fin 2) ≫ e) ∧
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let : KanComplex (Δ[0] : SSet.{0}) := kanComplex_standardPoint
  let : Quasicategory coherentIso.{0} := inferInstanceAs (Quasicategory (nerve WalkingIso))
  let p := coherentIso.sourceInclusion.{0}
  let h : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ coherentIso.{0} :=
    (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm coherentIso.inv.edge
  have hleft : simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := simplicialJoinStdIso_zero_zero_inl
  have hright : simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := simplicialJoinStdIso_zero_zero_inr
  have hh : simplicialJoinInr Δ[0] Δ[0] ≫ h = 𝟙 _ ≫ p := by
    dsimp only [h]
    rw [← Category.assoc, hright, Category.id_comp]
    exact coherentIso.inv.δ_zero_yonedaEquiv_symm.trans
      ((SSet.yonedaEquiv_symm_zero coherentIso.x₀).trans coherentIso.sourceInclusion_eq_const.symm)
  obtain ⟨a, b, _, hsource, htarget, hb⟩ := exists_overcategoryJoin_equivalence_to_postcomp
    (𝟙 (Δ[0] : SSet.{0})) p (.of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion)
    h hh
  let e := simplicialJoinInl Δ[1] Δ[0] ≫ b
  have hface (i : Fin 2) : stdSimplex.δ i ≫ e =
      simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialJoinBifunctor.map
        (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ b) := by
    dsimp only [e]
    rw [← Category.assoc, ← simplicialJoinInl_naturality (stdSimplex.δ i) (𝟙 Δ[0]),
      Category.assoc]
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const coherentIso.x₁ := by
    rw [hface, hsource]
    dsimp only [h]
    rw [← Category.assoc, hleft]
    exact coherentIso.inv.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ e = p := by
    rw [hface, htarget, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInl _ _ ≫ a) (𝟙 _), Category.id_comp]
  refine ⟨e, h₀, h₁, ?_, hb⟩
  rw [h₀, h₁]
  change SSet.const coherentIso.x₁ ≠ coherentIso.sourceInclusion
  rw [coherentIso.sourceInclusion_eq_const]
  intro equal
  have eq := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0} ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) equal
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at eq
  exact Bool.false_ne_true eq.symm
