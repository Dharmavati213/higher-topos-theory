module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences

/-!
# Cartesian-edge preservation under base change

A map that carries Cartesian edges to Cartesian edges does so on the actual pullbacks.
For Cartesian fibrations the converse can be tested along the standard edges of the base.
This supplies the preservation hypothesis when restricting a comparison to a standard simplex
in HTT Proposition 3.1.3.5.
-/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For a Cartesian fibration, the Cartesian property of an edge in any pullback is equivalent
to the Cartesian property of its image. The reverse of base-change stability follows from
detection of locally Cartesian edges in the pullback. -/
theorem IsCartesianFibration.isCartesianEdge_iff_of_isPullback
    {X' X S' S : SSet.{u}} {r : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (hp : IsCartesianFibration p) (pb : IsPullback r p' p g) (e : (Δ[1] : SSet.{u}) ⟶ X') :
    IsCartesianEdge p' e ↔ IsCartesianEdge p (e ≫ r) :=
  ⟨fun he ↦ hp.isCartesianEdge_of_isLocallyCartesianEdge
    ((isLocallyCartesianEdge_iff_of_isPullback pb e).1 he.isLocallyCartesianEdge),
    isCartesianEdge_of_isPullback pb e⟩

/-- The actual base-change map preserves Cartesian edges when the original comparison does
and the original source map is a Cartesian fibration. -/
theorem IsCartesianFibration.isCartesianEdge_comp_baseChangeMap
    {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p)
    {f : X ⟶ Y} (hf : f ≫ q = p) (g : T ⟶ S)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (e : (Δ[1] : SSet.{u}) ⟶ pullback p g) (he : IsCartesianEdge (pullback.snd p g) e) :
    IsCartesianEdge (pullback.snd q g) (e ≫ baseChangeMap hf g) := by
  apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback q g)
  rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
  exact hPreserves _ ((hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p g) e).1 he)

/-- Preservation of Cartesian edges by a map of Cartesian fibrations is detected by the actual
base changes along all edges of the base. To recover preservation on an edge of the source,
lift that edge to the pullback along its own projection to the base. -/
theorem isCartesianEdge_preservation_iff_baseChange_standardEdge
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) {f : X ⟶ Y} (hf : f ≫ q = p) :
    (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) ↔
      ∀ (g : (Δ[1] : SSet.{u}) ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ pullback p g),
        IsCartesianEdge (pullback.snd p g) e →
          IsCartesianEdge (pullback.snd q g) (e ≫ baseChangeMap hf g) := by
  refine ⟨fun h g e he ↦ hp.isCartesianEdge_comp_baseChangeMap hf g h e he, ?_⟩
  intro h e he
  let g := e ≫ p
  let e' : (Δ[1] : SSet.{u}) ⟶ pullback p g :=
    pullback.lift e (𝟙 _) (Category.id_comp g).symm
  have heFst : e' ≫ pullback.fst p g = e := pullback.lift_fst _ _ _
  have he' : IsCartesianEdge (pullback.snd p g) e' :=
    isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p g) e' (by rw [heFst]; exact he)
  have hImage := (hq.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q g) _).1
    (h g e' he')
  rwa [Category.assoc, baseChangeMap_fst, ← Category.assoc, heFst] at hImage

end HigherToposTheory
