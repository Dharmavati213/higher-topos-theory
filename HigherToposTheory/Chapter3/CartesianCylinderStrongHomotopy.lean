module

public import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.CartesianIntervalMarkedEdge
import HigherToposTheory.Chapter3.SharpMappingCoherentExtensions

/-!
# Strong homotopies from Cartesian cylinders

In the converse of [HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174),
a cylinder whose vertical edges are Cartesian determines a strong homotopy
between its prescribed naturally marked endpoints.
-/

public section

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

private theorem flatVertex_of_cylinder {S : SSet.{u}} {A B : MarkedSSetOver S}
    (H : A.left.obj ⊗ (Δ[1] : SSet.{u}) ⟶ B.left.obj)
    (e : (Δ[1] : SSet.{u}) ⟶ (flatMapOver A B : SSet.{u}))
    (hE : (flatMapOverEquiv Δ[1] A B e).1.hom = (β_ A.left.obj (Δ[1] : SSet.{u})).inv ≫ H)
    (s : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (f : A ⟶ B)
    (hf : lift (𝟙 A.left.obj) (SSet.const (SSet.yonedaEquiv s)) ≫ H = f.left.hom) :
    s ≫ e = flatMapOverVertexEquiv A B f := by
  have hSwap : (s ▷ A.left.obj) ≫ (β_ A.left.obj (Δ[1] : SSet.{u})).inv =
      snd (Δ[0] : SSet.{u}) A.left.obj ≫ lift (𝟙 A.left.obj) (SSet.const (SSet.yonedaEquiv s)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.braiding_inv_snd,
        CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_snd,
        SSet.comp_const]
      have hs : s = SSet.const (SSet.yonedaEquiv s) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      simpa only [SSet.comp_const] using congrArg (fst _ A.left.obj ≫ ·) hs
  apply (flatMapOverEquiv Δ[0] A B).injective
  apply Subtype.ext
  rw [flatMapOverEquiv_comp_parameter, flatMapOverEquiv_vertex]
  apply MarkedSSet.hom_ext
  simp only [comp_hom, whiskerRight_hom, snd_hom]
  change (s ▷ A.left.obj) ≫ (flatMapOverEquiv Δ[1] A B e).1.hom = snd _ _ ≫ f.left.hom
  rw [hE, ← Category.assoc, hSwap, Category.assoc, hf]

/-- A Cartesian cylinder over the base with specified marked endpoints gives a
strong homotopy between the same marked maps. -/
theorem stronglyHomotopic_of_cartesianCylinder {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f g : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (hBase : H ≫ q = fst _ _ ≫ p)
    (hZero : SSet.ι₀ ≫ H = f.left.hom) (hOne : SSet.ι₁ ≫ H = g.left.hom)
    (hVertical : ∀ x : X _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H)) :
    StronglyHomotopic f g := by
  let A : MarkedSSetOver S := Over.mk (naturalHom p hp)
  let B : MarkedSSetOver S := Over.mk (naturalHom q hq)
  have hMarked : IsMarkedTensorHom (natural p hp) (sharp.obj Δ[1]) (natural q hq) H := by
    apply (isMarkedTensorHom_natural_sharpInterval_iff hp hq H).2
    refine ⟨fun t e he ↦ ?_, hVertical⟩
    have hLift : lift e (SSet.const t) = e ≫ lift (𝟙 X) (SSet.const t) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [hLift, Category.assoc]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · change IsCartesianEdge q (e ≫ SSet.ι₀ ≫ H)
      rw [hZero]
      exact f.left.map_mem he
    · change IsCartesianEdge q (e ≫ SSet.ι₁ ≫ H)
      rw [hOne]
      exact g.left.map_mem he
  obtain ⟨e, he⟩ := exists_sharpMapOverEdge_of_markedInterval hp hq H hBase hMarked
  let flatEdge := e ≫ (sharpMapOver A B).ι
  have hFlat : (flatMapOverEquiv Δ[1] A B flatEdge).1.hom = (β_ X (Δ[1] : SSet.{u})).inv ≫ H := by
    change (flatMapOverEquiv Δ[1] A B (e ≫ (sharpMapOver A B).ι)).1.hom = _
    rw [flatMapOverEquiv_comp_sharpMapOver_ι, comp_hom, whiskerRight_hom]
    let transpose : (Δ[1] : SSet.{u}) ⊗ X ⟶ Y := (sharpMapOverEquiv Δ[1] A B e).1.hom
    change ((𝟙 (Δ[1] : SSet.{u})) ▷ X) ≫ transpose = _
    rw [id_whiskerRight, Category.id_comp]
    exact he
  have hEnd₀ : lift (𝟙 X) (SSet.const (SSet.yonedaEquiv
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) ≫ H = f.left.hom := by
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    exact hZero
  have hEnd₁ : lift (𝟙 X) (SSet.const (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) ≫ H = g.left.hom := by
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    exact hOne
  obtain ⟨K, _, h₀, h₁⟩ := exists_coherentExtension_of_sharpMapOverEdge A hq e
  exact (stronglyHomotopic_iff_coherentIso f g).2
    ⟨K, h₀.trans (flatVertex_of_cylinder H flatEdge hFlat (stdSimplex.δ 1) f hEnd₀),
      h₁.trans (flatVertex_of_cylinder H flatEdge hFlat (stdSimplex.δ 0) g hEnd₁)⟩

end HigherToposTheory.MarkedSSet
