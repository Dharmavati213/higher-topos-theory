module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import all HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Associated functors of Cartesian interval correspondences

HTT Proposition 5.2.1.4 (April 2017, printed pp. 338–339,
[PDF pp. 356–357](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=356)).
The final evaluation of the space of Cartesian sections is a trivial Kan
fibration. A section over the prescribed final diagram yields the source
diagram, and any two such lifts are coherently homotopic over that final diagram.
A coherent change of the source is composed with the family by an inner horn
lift over the base triangle with vertices 0, 0, 1. Its first edge is invertible
and its last edge is Cartesian, so its long edge is Cartesian.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

open AssociatedRelativeOvercategory
open LeanFormalizations.Quasicategories
  (functionSpaceIsoClass_eq_of_coherentCylinder exists_coherentCylinder_of_functionSpaceIsoClass_eq)

variable {C D : SSet.{u}} (M : IntervalCorrespondence C D)

private theorem exists_sections_at_target (hp : IsCartesianFibration M.projection) :
    ∃ F : D ⟶ Sections hp, F ≫ sectionEvaluation hp 1 = M.target := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms (sectionEvaluation_final_rlp hp)
  exact ⟨M.target ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

private theorem isAssociatedRight_iff_sectionFamily (hp : IsCartesianFibration M.projection)
    (g : D ⟶ C) :
    M.IsAssociatedRight g ↔ ∃ F : D ⟶ Sections hp,
      F ≫ sectionEvaluation hp 0 = g ≫ M.source ∧
      F ≫ sectionEvaluation hp 1 = M.target := by
  constructor
  · rintro ⟨G, hG⟩
    let F := sectionsOfFamily hp G.hom G.over hG
    refine ⟨F, ?_, ?_⟩
    · apply fiberHom_ext
      rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily]
      exact G.atSource
    · apply fiberHom_ext
      rw [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily]
      exact G.atTarget
  · rintro ⟨F, h0, h1⟩
    refine ⟨⟨sectionFamily hp F, sectionFamily_over hp F, ?_, ?_⟩, sectionFamily_cartesian hp F⟩
    · rw [← sectionEvaluation_fst, ← Category.assoc, h0]
      exact Category.assoc _ _ _
    · rw [← sectionEvaluation_fst, ← Category.assoc, h1]

/-- A Cartesian interval correspondence with the actual zero fiber represented
by an isomorphism has an associated right functor. -/
theorem exists_isAssociatedRight_of_isIso_source [IsIso M.source]
    (hp : IsCartesianFibration M.projection) : ∃ g : D ⟶ C, M.IsAssociatedRight g := by
  obtain ⟨F, hF⟩ := M.exists_sections_at_target hp
  refine ⟨F ≫ sectionEvaluation hp 0 ≫ inv M.source,
    (M.isAssociatedRight_iff_sectionFamily hp _).2 ⟨F, ?_, hF⟩⟩
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem quasicategory_fiber (hp : IsCartesianFibration M.projection) (i : Fin 2) :
    (correspondenceFiber M.projection i).Quasicategory := by
  let : InnerFibration M.projection := hp.innerFibration
  exact quasicategory_of_innerFibration (pullback.snd M.projection (vertex i))

/-- Any two right functors associated to the same Cartesian interval
correspondence represent the same isomorphism class in the functor quasicategory. -/
theorem areHomotopic_of_isAssociatedRight [C.Quasicategory]
    (hp : IsCartesianFibration M.projection)
    {g g' : D ⟶ C} (hg : M.IsAssociatedRight g) (hg' : M.IsAssociatedRight g') :
    AreHomotopic g g' := by
  obtain ⟨F, hF0, hF1⟩ := (M.isAssociatedRight_iff_sectionFamily hp g).1 hg
  obtain ⟨F', hF'0, hF'1⟩ := (M.isAssociatedRight_iff_sectionFamily hp g').1 hg'
  obtain ⟨H, h0, h1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (sectionEvaluation_final_rlp hp) hF1 hF'1
  let : (correspondenceFiber M.projection 0).Quasicategory := M.quasicategory_fiber hp 0
  have h : AreHomotopic (g ≫ M.source) (g' ≫ M.source) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder (H ≫ sectionEvaluation hp 0)
        (by rw [← Category.assoc, h0, hF0]) (by rw [← Category.assoc, h1, hF'0]))
  obtain ⟨r, hr, _⟩ := (categoricalEquivalences_iff_exists_inverse M.source).1 M.sourceEquivalence
  have retract (f : D ⟶ C) : AreHomotopic ((f ≫ M.source) ≫ r) f := by
    have e := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
    simpa only [Category.assoc, Category.comp_id] using e.comp_left f
  exact (retract g).symm.trans ((h.comp_right r).trans (retract g'))

private theorem isAssociatedRight_of_homotopic_source
    (hp : IsCartesianFibration M.projection) (F : D ⟶ Sections hp)
    (hF : F ≫ sectionEvaluation hp 1 = M.target) (g : D ⟶ C)
    (h : AreHomotopic (g ≫ M.source) (F ≫ sectionEvaluation hp 0)) :
    M.IsAssociatedRight g := by
  let : (correspondenceFiber M.projection 0).Quasicategory := M.quasicategory_fiber hp 0
  obtain ⟨H, hH0, hH1⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let L := (D ◁ j) ≫ H ≫ pullback.fst _ _
  let R := sectionFamily hp F
  have hEndpoint (i : Fin 2) :
      intervalFace D i ≫ (D ◁ j) =
        lift (𝟙 D) (SSet.const (if i = 0 then coherentIso.x₀ else coherentIso.x₁)) := by
    rw [intervalFace, lift_whiskerLeft]
    congr 1
    let u : D ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from D
    fin_cases i
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : D ⟶ Δ[1]) ≫ j =
        SSet.const coherentIso.x₀
      have h : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const coherentIso.x₀ := by
        dsimp only [j]
        rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      simpa only [← Category.assoc, stdSimplex.δ_one_eq_const, SSet.comp_const] using
        congrArg (u ≫ ·) h
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : D ⟶ Δ[1]) ≫ j =
        SSet.const coherentIso.x₁
      have h : stdSimplex.δ (0 : Fin 2) ≫ j = SSet.const coherentIso.x₁ := by
        dsimp only [j]
        rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      simpa only [← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.comp_const] using
        congrArg (u ≫ ·) h
  have hL0 : intervalFace D 0 ≫ L = g ≫ M.sourceInclusion := by
    dsimp only [L]
    rw [← Category.assoc, ← Category.assoc, hEndpoint, ite_eq_left rfl, hH0, Category.assoc]
  have hJoin : (ι₁ : D ⟶ D ⊗ Δ[1]) ≫ L = ι₀ ≫ R := by
    change intervalFace D 1 ≫ L = intervalFace D 0 ≫ R
    dsimp only [L]
    rw [← Category.assoc, ← Category.assoc, hEndpoint, ite_eq_right one_ne_zero, hH1]
    exact sectionEvaluation_fst hp 0 F
  have hLover : L ≫ M.projection = snd D (Δ[1] : SSet.{u}) ≫
      (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) := by
    simp only [L, Category.assoc, pullback.condition, SSet.comp_const,
      stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const]
  let G := innerHornGlue L R hJoin
  let b : D ⊗ (Δ[2] : SSet.{u}) ⟶ Δ[1] := snd _ _ ≫ stdSimplex.σ (0 : Fin 2)
  let i : (D ⊗ (Λ[2, 1] : SSet.{u})) ⟶ D ⊗ Δ[2] := D ◁ (horn 2 1).ι
  have hδ2 : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ0 : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq G i M.projection b := ⟨by
    apply (horn₂₁.isPushout.map (tensorLeft D)).hom_ext
    · change (D ◁ horn₂₁.ι₀₁) ≫ G ≫ M.projection = (D ◁ horn₂₁.ι₀₁) ≫ i ≫ b
      dsimp only [G, i, b]
      rw [← Category.assoc, whiskerLeft_ι₀₁_innerHornGlue, hLover,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hδ2, whiskerLeft_snd_assoc]
    · change (D ◁ horn₂₁.ι₁₂) ≫ G ≫ M.projection = (D ◁ horn₂₁.ι₁₂) ≫ i ≫ b
      dsimp only [G, i, b]
      rw [← Category.assoc, whiskerLeft_ι₁₂_innerHornGlue, sectionFamily_over,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hδ0, whiskerLeft_snd_assoc,
        stdSimplex_δ_zero_comp_σ_zero, Category.comp_id]⟩
  let : InnerFibration M.projection := hp.innerFibration
  have hi : innerAnodyneExtensions i :=
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerLeft D
  obtain ⟨T⟩ := ((hi _ (mem_innerFibrations M.projection)).sq_hasLift sq).exists_lift
  have hT0 : (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ T.l = R := by
    rw [← hδ0, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.fac_left]
    exact whiskerLeft_ι₁₂_innerHornGlue L R hJoin
  have hT2 : (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ T.l = L := by
    rw [← hδ2, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.fac_left]
    exact whiskerLeft_ι₀₁_innerHornGlue L R hJoin
  refine ⟨⟨(D ◁ stdSimplex.δ (1 : Fin 3)) ≫ T.l, ?_, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, T.fac_right]
    dsimp only [b]
    rw [whiskerLeft_snd_assoc, stdSimplex_δ_one_comp_σ_zero, Category.comp_id]
  · change (ι₀ : D ⟶ D ⊗ Δ[1]) ≫ _ = _
    rw [← Category.assoc, ι₀_whiskerLeft_δ₁, Category.assoc, hT2]
    exact hL0
  · have hend : intervalFace D 1 ≫ (D ◁ stdSimplex.δ (1 : Fin 3)) =
        intervalFace D 1 ≫ (D ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
      congr 1
    rw [← Category.assoc, hend, Category.assoc, hT0, ← sectionEvaluation_fst,
      ← Category.assoc, hF]
  · intro y
    let σ : (Δ[2] : SSet.{u}) ⟶ M.total := lift (SSet.const y) (𝟙 _) ≫ T.l
    have hface (k : Fin 3) :
        stdSimplex.δ k ≫ σ = intervalEdge y ≫ (D ◁ stdSimplex.δ k) ≫ T.l := by
      dsimp only [σ]
      rw [← Category.assoc, ← Category.assoc, intervalEdge, comp_lift, lift_whiskerLeft]
      simp only [SSet.comp_const, Category.comp_id, Category.id_comp]
    have hLast : IsCartesianEdge M.projection (stdSimplex.δ 0 ≫ σ) := by
      rw [hface, hT0]
      exact sectionFamily_cartesian hp F y
    have hFirst : IsCartesianEdge M.projection (stdSimplex.δ 2 ≫ σ) := by
      rw [hface, hT2]
      let e := lift (SSet.const y) (𝟙 (coherentIso : SSet.{u})) ≫ H ≫ pullback.fst _ _
      have he : intervalEdge y ≫ L = j ≫ e := by
        dsimp only [L, e]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          intervalEdge, comp_lift, lift_whiskerLeft]
        simp only [SSet.comp_const, Category.id_comp, Category.comp_id]
      rw [he]
      apply (isCartesianEdge_iff_shared _ _).2
      apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
      exact ⟨(coherentIso.invStructHom.map e).ofEq (by
        dsimp only [j]
        rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl)⟩
    rw [← hface]
    exact (hp.isCartesianEdge_first_iff_long σ hLast).1 hFirst

/-- The existence clause of HTT Proposition 5.2.1.4. Both endpoint
comparisons are the specified categorical equivalences. -/
theorem exists_isAssociatedRight [C.Quasicategory]
    (hp : IsCartesianFibration M.projection) : ∃ g : D ⟶ C, M.IsAssociatedRight g := by
  obtain ⟨F, hF⟩ := M.exists_sections_at_target hp
  let : (correspondenceFiber M.projection 0).Quasicategory := M.quasicategory_fiber hp 0
  obtain ⟨r, _, hr⟩ := (categoricalEquivalences_iff_exists_inverse M.source).1 M.sourceEquivalence
  refine ⟨F ≫ sectionEvaluation hp 0 ≫ r, M.isAssociatedRight_of_homotopic_source hp F hF _ ?_⟩
  have e := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  simpa only [Category.assoc, Category.comp_id] using e.comp_left (F ≫ sectionEvaluation hp 0)

/-- The uniqueness clause of HTT Proposition 5.2.1.4. Once an associated
functor is given, another functor is associated precisely when they are
equivalent in the functor quasicategory. -/
theorem isAssociatedRight_iff_areHomotopic [C.Quasicategory]
    (hp : IsCartesianFibration M.projection) {g g' : D ⟶ C} (hg : M.IsAssociatedRight g) :
    M.IsAssociatedRight g' ↔ AreHomotopic g' g := by
  refine ⟨fun hg' ↦ M.areHomotopic_of_isAssociatedRight hp hg' hg, fun h ↦ ?_⟩
  obtain ⟨F, h0, h1⟩ := (M.isAssociatedRight_iff_sectionFamily hp g).1 hg
  apply M.isAssociatedRight_of_homotopic_source hp F h1 g'
  rw [h0]
  exact h.comp_right M.source

end HigherToposTheory.IntervalCorrespondence
