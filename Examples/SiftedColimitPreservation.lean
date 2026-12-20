import HigherToposTheory

/-! A public-root witness for HTT Proposition 5.5.8.6 with a varying interval diagram. -/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples

noncomputable section

private abbrev interval := (Δ[1] : SSet.{u})
private abbrev last : (Δ[0] : SSet.{u}) ⟶ interval.{u} :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1))

private theorem isCofinal_intervalDiagonal :
    IsCofinal (lift (𝟙 interval.{u}) (𝟙 interval.{u})) := by
  have hv : IsCofinal last.{u} := isCofinal_of_isRightAnodyne (isRightAnodyne_stdSimplex_lastVertex 1)
  apply (isCofinal_comp_iff hv _).1
  let e : interval.{u} ≅ interval.{u} ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
      inv := fst _ _
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have he : last ≫ lift (𝟙 interval.{u}) (𝟙 interval.{u}) =
      last ≫ e.hom ≫ (interval.{u} ◁ last) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e]
    · have h : last.{u} ≫ stdSimplex.isTerminalObj₀.from interval.{u} = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [e, Category.assoc, Category.id_comp, Category.comp_id,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd_assoc] using (congrArg (· ≫ last.{u}) h).symm
  rw [he]
  let : IsIso e.hom := e.isIso_hom
  exact hv.comp ((isCofinal_of_isIso e.hom).comp (hv.whiskerLeft _))

/-- Both projections of the input diagram are the identity of the interval.
The image of its supplied product colimit cone still has distinct values at
the two vertices. -/
example :
    ∃ c : simplicialJoin interval.{u} Δ[0] ⟶ interval.{u} ⊗ interval.{u},
      simplicialJoinInl interval.{u} Δ[0] ≫ c = lift (𝟙 _) (𝟙 _) ∧
      IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ fst interval.{u} interval.{u}) ∧
      (simplicialJoinInl interval.{u} Δ[0] ≫ c ≫ fst interval.{u} interval.{u}).app (Opposite.op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) ≠
        (simplicialJoinInl interval.{u} Δ[0] ≫ c ≫ fst interval.{u} interval.{u}).app (Opposite.op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) := by
  let : (interval.{u} ⊗ interval.{u}).Quasicategory :=
    { hornFilling' := fun _ _ p h₀ hₙ ↦ by
        obtain ⟨q, hq⟩ := Quasicategory.hornFilling h₀ hₙ (p ≫ fst _ _)
        obtain ⟨r, hr⟩ := Quasicategory.hornFilling h₀ hₙ (p ≫ snd _ _)
        refine ⟨lift q r, ?_⟩
        apply CartesianMonoidalCategory.hom_ext <;> simp [hq, hr] }
  obtain ⟨c, hbase, hc⟩ := exists_isColimitDiagram_stdSimplex 1
    (lift (𝟙 interval.{u}) (𝟙 interval.{u}))
  refine ⟨c, hbase, hc, ?_, ?_⟩
  · exact isColimitDiagram_postcomp_of_preservesSiftedColimitsSeparately
      ⟨stdSimplex.obj₀Equiv.symm 0⟩ isCofinal_intervalDiagonal
      (exists_isColimitDiagram_stdSimplex 1) (exists_isColimitDiagram_stdSimplex 1)
      (exists_isColimitDiagram_stdSimplex 1) (fst interval interval)
      (fun _ _ h ↦ isColimitDiagram_postcomp_stdSimplex _ 1 _ h)
      (fun _ _ h ↦ isColimitDiagram_postcomp_stdSimplex _ 1 _ h) c hc
  · rw [← Category.assoc, hbase, CartesianMonoidalCategory.lift_fst]
    exact fun h ↦ Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h)

end

end HigherToposTheory.Examples
