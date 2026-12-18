import HigherToposTheory.Chapter2.EquivalencePrismStages

/-! The two stages applied to the second projection of the standard square. -/

open CategoryTheory HigherToposTheory SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

example :
    let p := snd (Δ[1] : SSet.{0}) Δ[1]
    let f₀ := (initialPrism 1).ι ≫ p
    (∃ g : (prismStage 1 1 : SSet.{0}) ⟶ Δ[1], initialPrismToStageOne 1 ≫ g = f₀) ∧
    ∃ f : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1],
      (initialPrism 1).ι ≫ f = f₀ ∧
      SSet.ι₀ ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∧
      SSet.ι₁ ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  intro p f₀
  let : (Δ[1] : SSet.{0}).Quasicategory := by
    let e := stdSimplex.isoNerve.{0} 1
    constructor
    intro n i f h₀ hn
    obtain ⟨g, hg⟩ := Quasicategory.hornFilling h₀ hn (f ≫ e.hom)
    exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩
  refine ⟨exists_extension_initialPrism_stageOne 1 f₀, ?_⟩
  let a := (prismStage 1 1).ι ≫ p
  let b := prismSimplex (0 : Fin 2) ≫ p
  have h : (horn 2 (0 : Fin 3)).ι ≫ b = prismAttachingMap (0 : Fin 2) ≫ a := by
    dsimp only [a, b]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ p) (prismAttachingMap_comp_inclusion.{0} (0 : Fin 2)).symm
  obtain ⟨f, hf, _, htop⟩ := exists_extension_prism_of_stageOne 1 a b h
  have hinit : (initialPrism 1).ι ≫ f = f₀ := by
    have hi := initialPrismToStageOne_ι.{0} 1
    rw [← hi, Category.assoc, hf]
    change _ = (initialPrism 1).ι ≫ p
    dsimp only [a]
    rw [← Category.assoc, hi]
  have hbottom : Subcomplex.range (SSet.ι₀ (X := (Δ[1] : SSet.{0}))) ≤ initialPrism 1 := by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    apply (Subcomplex.mem_unionProd_iff _ _ _).2
    left
    rw [initialEndpoint, stdSimplex.mem_face_iff]
    intro j
    exact Finset.mem_singleton.mpr (SSet.ι₀_app_snd_apply x j)
  let bot := (initialPrism 1).lift SSet.ι₀ hbottom
  have hbot : bot ≫ (initialPrism 1).ι = SSet.ι₀ := Subcomplex.lift_ι _ _
  refine ⟨f, hinit, ?_, ?_⟩
  · rw [← hbot, Category.assoc, hinit]
    change bot ≫ (initialPrism 1).ι ≫ p = _
    rw [← Category.assoc, hbot]
    exact SSet.ι₀_snd _
  · rw [htop]
    dsimp only [b]
    rw [← Category.assoc, prismSimplex_zero_topFace]
    exact SSet.ι₁_snd _
