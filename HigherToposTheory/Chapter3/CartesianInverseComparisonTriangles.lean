module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
# Cartesian comparison triangles for a prescribed inverse

In the inverse-preservation step of HTT Proposition 3.1.3.5, compare a chosen Cartesian edge
with the image of a Cartesian lift whose target is related by a vertical Cartesian edge.
The two triangles have a common long edge. Their images in the base are the target and
source degeneracies of the chosen base edge.
-/

@[expose] public section

open CategoryTheory MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem firstFace_targetDegeneracy :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl

private theorem longFace_targetDegeneracy :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

private theorem lastFace_targetDegeneracy :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

private theorem target_longFace :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (by decide)

/-- Let a map of Cartesian fibrations over `S` preserve Cartesian edges. Given a Cartesian edge
`g` in the target and a vertical Cartesian edge `ε` from the image of `x` to the target of `g`,
lift the base edge of `g` into `x`. Compose the image of the lift with `ε` over the target
degeneracy. Compare the resulting long edge to `g` over the source degeneracy. The comparison's
first edge is Cartesian and lies over the degenerate edge at the source of the base edge. -/
theorem IsCartesianFibration.exists_cartesian_comparison_triangles {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p)
    (hCart : ∀ u : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p u → IsCartesianEdge q (u ≫ f))
    {g ε : (Δ[1] : SSet.{u}) ⟶ Y} (hg : IsCartesianEdge q g) (hε : IsCartesianEdge q ε)
    {x : (Δ[0] : SSet.{u}) ⟶ X}
    (hεsrc : stdSimplex.δ (1 : Fin 2) ≫ ε = x ≫ f)
    (hεtgt : stdSimplex.δ (0 : Fin 2) ≫ ε = stdSimplex.δ (0 : Fin 2) ≫ g)
    (hεbase : ε ≫ q = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ g ≫ q) :
    ∃ (u : (Δ[1] : SSet.{u}) ⟶ X) (t₁ t₂ : (Δ[2] : SSet.{u}) ⟶ Y),
      IsCartesianEdge p u ∧
      stdSimplex.δ (0 : Fin 2) ≫ u = x ∧ u ≫ p = g ≫ q ∧
      stdSimplex.δ 2 ≫ t₁ = u ≫ f ∧ stdSimplex.δ 0 ≫ t₁ = ε ∧
      t₁ ≫ q = stdSimplex.σ (1 : Fin 2) ≫ g ≫ q ∧
      IsCartesianEdge q (stdSimplex.δ 1 ≫ t₁) ∧
      stdSimplex.δ 0 ≫ t₂ = g ∧ stdSimplex.δ 1 ≫ t₂ = stdSimplex.δ 1 ≫ t₁ ∧
      t₂ ≫ q = stdSimplex.σ (0 : Fin 2) ≫ g ≫ q ∧
      IsCartesianEdge q (stdSimplex.δ 2 ≫ t₂) ∧
      (stdSimplex.δ 2 ≫ t₂) ≫ q =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ g ≫ q := by
  have hx : x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ g ≫ q := by
    have hδ : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    rw [← hf, ← Category.assoc, ← hεsrc, Category.assoc, hεbase, ← Category.assoc, hδ,
      Category.id_comp]
  obtain ⟨u, hutgt, hubase, hu⟩ := hp.2 (g ≫ q) x hx
  have : InnerFibration q := hq.innerFibration
  let H := horn₂₁.isPushout.{u}
  let d := H.desc (u ≫ f) ε (by rw [← Category.assoc, hutgt, hεsrc])
  have sq : CommSq d (horn 2 1).ι q (stdSimplex.σ 1 ≫ g ≫ q) := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, Category.assoc, hf, hubase, ← Category.assoc,
        horn.ι_ι, ← Category.assoc, firstFace_targetDegeneracy, Category.id_comp]
    · rw [← Category.assoc, H.inr_desc, ← Category.assoc, horn.ι_ι,
        ← Category.assoc, lastFace_targetDegeneracy, Category.assoc, hεbase]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations q) _
    (horn_ι_mem_innerHornInclusions (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < Fin.last 2))).sq_hasLift sq |>.exists_lift
  let t₁ := l.l
  have ht₁first : stdSimplex.δ 2 ≫ t₁ = u ≫ f := by
    dsimp only [t₁]
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left, H.inl_desc]
  have ht₁last : stdSimplex.δ 0 ≫ t₁ = ε := by
    dsimp only [t₁]
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left, H.inr_desc]
  have ht₁base : t₁ ≫ q = stdSimplex.σ 1 ≫ g ≫ q := l.fac_right
  have hLong : IsCartesianEdge q (stdSimplex.δ 1 ≫ t₁) :=
    (hq.isCartesianEdge_first_iff_long t₁ (ht₁last ▸ hε)).1 (ht₁first ▸ hCart u hu)
  have hLongBase : (stdSimplex.δ 1 ≫ t₁) ≫ q = g ≫ q := by
    rw [Category.assoc, ht₁base, ← Category.assoc, longFace_targetDegeneracy, Category.id_comp]
  have hLongTarget : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ 1 ≫ t₁) =
      stdSimplex.δ (0 : Fin 2) ≫ g := by
    rw [← Category.assoc, target_longFace, Category.assoc, ht₁last, hεtgt]
  obtain ⟨t₂, ht₂last, ht₂long, ht₂base⟩ :=
    exists_triangle_of_isCartesianEdge q hg hLongTarget.symm hLongBase.symm
  rw [hLongBase] at ht₂base
  refine ⟨u, t₁, t₂, hu, hutgt, hubase, ht₁first, ht₁last, ht₁base, hLong, ht₂last,
    ht₂long, ht₂base, (hq.isCartesianEdge_first_iff_long t₂ (ht₂last ▸ hg)).2
      (ht₂long ▸ hLong), ?_⟩
  rw [Category.assoc, ht₂base, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]

end HigherToposTheory
