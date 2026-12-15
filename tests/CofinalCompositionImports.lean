import HigherToposTheory.Chapter4.CofinalComposition

/-! Narrow-import regressions for HTT Proposition 4.1.1.3(2) and Corollaries
4.1.1.13 and 4.1.2.2. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CofinalCompositionImportTests

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) := (SSet.const (vertex.{u} i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])

private theorem isCofinal_point_one : HigherToposTheory.IsCofinal (point.{u} 1) := by
  rw [show point.{u} 1 = stdSimplex.δ 0 from stdSimplex.δ_zero_eq_const.symm]
  exact isCofinal_terminalEndpoint

private theorem point_zero_ne_point_one : point.{u} 0 ≠ point 1 := fun h ↦ by
  have h' := congrArg SSet.yonedaEquiv h
  simp only [point, SSet.yonedaEquiv_const] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

private instance (X : SSet.{u}) (f : (Δ[0] : SSet.{u}) ⟶ X) : Mono f :=
  ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩

-- Proposition 4.1.1.3(2): composition and one-sided cancellation, with the
-- shared theorem as the underlying statement.
example {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : HigherToposTheory.IsCofinal f)
    (g : K' ⟶ K'') :
    HigherToposTheory.IsCofinal (f ≫ g) ↔ HigherToposTheory.IsCofinal g :=
  isCofinal_comp_iff hf g

example {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : HigherToposTheory.IsCofinal f)
    (g : K' ⟶ K'') :
    LeanFormalizations.Quasicategories.IsRightCofinal (f ≫ g) ↔
      LeanFormalizations.Quasicategories.IsRightCofinal g := by
  rw [← isCofinal_iff_isRightCofinal, ← isCofinal_iff_isRightCofinal]
  exact isCofinal_comp_iff hf g

-- Composition after a first factor that is not right anodyne: the collapse
-- Δ[1] ⟶ Δ[0] is cofinal but not a monomorphism.
example (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    HigherToposTheory.IsCofinal (c ≫ point 1) :=
  (isCofinal_stdSimplexOne_toPoint c).comp isCofinal_point_one

-- Cancellation along the same first factor: since {0} ⊆ Δ[1] is not cofinal,
-- neither is the composite of the collapse with it.
example (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    ¬ HigherToposTheory.IsCofinal (c ≫ stdSimplex.{u}.δ (1 : Fin 2)) := fun h ↦
  not_isCofinal_initialEndpoint ((isCofinal_comp_iff (isCofinal_stdSimplexOne_toPoint c) _).1 h)

-- Corollary 4.1.1.13 for the collapse, which is not a monomorphism, so that the
-- trivial Kan fibration factor of 4.1.1.12 is not an isomorphism.
example (K : SSet.{u}) (c : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    HigherToposTheory.IsCofinal (K ◁ c) :=
  (isCofinal_stdSimplexOne_toPoint c).whiskerLeft K

-- Corollary 4.1.1.13 on Δ[1] × {1} ⊆ Δ[1] × Δ[1], which is cofinal and not
-- an isomorphism.
example : HigherToposTheory.IsCofinal ((Δ[1] : SSet.{u}) ◁ point 1) ∧
    ¬ IsIso ((Δ[1] : SSet.{u}) ◁ point 1) := by
  refine ⟨isCofinal_point_one.whiskerLeft _, fun _ ↦ point_zero_ne_point_one ?_⟩
  have h₀ : (lift (point.{u} 0) (point 0) ≫ inv ((Δ[1] : SSet.{u}) ◁ point 1)) ≫
      ((Δ[1] : SSet.{u}) ◁ point 1) ≫ snd _ _ = point 0 := by
    rw [Category.assoc, IsIso.inv_hom_id_assoc, lift_snd]
  have h₁ : (lift (point.{u} 0) (point 0) ≫ inv ((Δ[1] : SSet.{u}) ◁ point 1)) ≫
      ((Δ[1] : SSet.{u}) ◁ point 1) ≫ snd _ _ = point 1 := by
    rw [whiskerLeft_snd, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ snd _ _) (𝟙 _), Category.id_comp]
  exact h₀.symm.trans h₁

-- Corollary 4.1.1.13 for an arbitrary factor K.
example {S S' : SSet.{u}} (p : S ⟶ S') (hp : HigherToposTheory.IsCofinal p) (K : SSet.{u}) :
    HigherToposTheory.IsCofinal (K ◁ p) :=
  hp.whiskerLeft K

-- Corollary 4.1.2.2 on {1} ⊆ Δ[1] followed by the diagonal Δ[1] ⟶ Δ[1] × Δ[1].
-- The composite is the vertex (1, 1), which is right anodyne by 4.1.1.13. The
-- conclusion is that the diagonal, which is not an isomorphism, is right anodyne.
example : IsRightAnodyne (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _)) ∧
    ¬ IsIso (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _)) := by
  let d := lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _)
  have : Mono d := mono_of_mono_fac (lift_fst _ _)
  have hi : IsRightAnodyne (point.{u} 1) := by
    rw [← isCofinal_iff_isRightAnodyne_of_mono]
    exact isCofinal_point_one
  let r : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have : IsIso r := ⟨⟨fst _ _, lift_fst _ _, by
    ext
    simp [r]⟩⟩
  have e : point.{u} 1 ≫ d = point 1 ≫ r ≫ ((Δ[1] : SSet.{u}) ◁ point 1) := by
    ext
    · simp [d, r]
    · simp only [d, r, Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (point 1 ≫ _) (𝟙 _),
        Category.id_comp, Category.comp_id]
  have hid : IsRightAnodyne (point.{u} 1 ≫ d) := by
    rw [← isCofinal_iff_isRightAnodyne_of_mono, e]
    exact isCofinal_point_one.comp
      ((isCofinal_of_isIso r).comp (isCofinal_point_one.whiskerLeft _))
  refine ⟨isRightAnodyne_of_comp hi hid, fun _ ↦ point_zero_ne_point_one ?_⟩
  have h : fst (Δ[1] : SSet.{u}) Δ[1] = snd _ _ := by
    rw [← cancel_epi d]
    simp [d]
  calc point.{u} 0 = lift (point 0) (point 1) ≫ fst _ _ := (lift_fst _ _).symm
    _ = point 1 := by rw [h, lift_snd]

end CofinalCompositionImportTests
