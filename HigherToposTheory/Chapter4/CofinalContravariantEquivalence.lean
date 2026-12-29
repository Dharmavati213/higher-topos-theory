module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence

/-!
# Cofinal maps and contravariant equivalences

[HTT Proposition 4.1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=248)
(April 2017, p. 230) characterizes a cofinal map by the contravariant
equivalence it induces in the slice over its target, or over any subsequent
base. The proof uses the actual right-anodyne factorization and strict fiber
comparison.
-/

open CategoryTheory Limits MorphismProperty LeanFormalizations.Quasicategories SSet
open scoped Simplicial

public section

universe u

namespace HigherToposTheory

variable {A B C : SSet.{u}}

/-- HTT Proposition 4.1.2.5(1) implies (2), expressed for a map in the slice. -/
theorem IsCofinal.contravariantHEquivalence {P Q : Over C} {f : P ⟶ Q}
    (h : IsCofinal f.left) : contravariantHEquivalences C f := by
  obtain ⟨E, i, g, hi, hg, hfac⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations f.left).1 h
  let gOver : Over.mk (g ≫ Q.hom) ⟶ Q := Over.homMk g rfl
  let iOver : P ⟶ Over.mk (g ≫ Q.hom) :=
    Over.homMk i (by
      change i ≫ g ≫ Q.hom = P.hom
      rw [← Category.assoc, hfac, Over.w f])
  have hw : iOver ≫ gOver = f := Over.OverMorphism.ext hfac
  rw [← hw]
  exact contravariantHEquivalences_of_comp
    (contravariantHEquivalences_of_isRightAnodyne iOver hi)
    (contravariantHEquivalences_of_rlp_monomorphisms gOver (by
      change (monomorphisms SSet.{u}).rlp g
      rwa [SSet.rlp_monomorphisms]))

/-- A map is cofinal exactly when its map to the terminal object of the
slice over its target is a contravariant equivalence. -/
theorem isCofinal_iff_contravariantHEquivalence_over_target (f : A ⟶ B) :
    IsCofinal f ↔ contravariantHEquivalences B
      (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 B)) := by
  refine ⟨fun h => IsCofinal.contravariantHEquivalence h, fun h => ?_⟩
  let F := factorizationData rightAnodyneExtensions rightFibrations f
  let i : Over.mk f ⟶ Over.mk F.p := Over.homMk F.i F.fac
  let p : Over.mk F.p ⟶ Over.mk (𝟙 B) := Over.homMk F.p (Category.comp_id _)
  have hw : i ≫ p = (Over.homMk f (Category.comp_id f) : Over.mk f ⟶ Over.mk (𝟙 B)) :=
    Over.OverMorphism.ext F.fac
  have hi : IsRightAnodyne F.i := (isRightAnodyne_iff_rightAnodyneExtensions _).2 F.hi
  have hp : contravariantHEquivalences B p :=
    contravariantHEquivalences_of_precomp
      (contravariantHEquivalences_of_isRightAnodyne i hi) (hw.symm ▸ h)
  have hB : rightFibrations (𝟙 B) := rightFibrations.of_isIso _
  have hFibers := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences p F.hp hB hp
  have hlift : (monomorphisms SSet.{u}).rlp F.p := by
    apply rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap F.p (𝟙 B) F.p p.w F.hp
    intro v
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (pullback (𝟙 B) v).KanComplex :=
      kanComplex_pullback_of_rightFibrations (𝟙 B) hB v
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
      (rightFibrations.of_isPullback (isPullback_vertexFiberMap F.p (𝟙 B) F.p p.w v) F.hp)
      (hFibers v)
  rw [SSet.rlp_monomorphisms] at hlift
  exact (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations f).2
    ⟨F.Z, F.i, F.p, hi, hlift, F.fac⟩

/-- HTT Proposition 4.1.2.5. Cofinality is equivalent to contravariant
equivalence over every subsequent base. -/
theorem isCofinal_iff_contravariantHEquivalence_over_every_base (f : A ⟶ B) :
    IsCofinal f ↔ ∀ (C : SSet.{u}) (j : B ⟶ C), contravariantHEquivalences C
      (Over.homMk f rfl : Over.mk (f ≫ j) ⟶ Over.mk j) := by
  refine ⟨fun h _ _ => IsCofinal.contravariantHEquivalence h, fun h => ?_⟩
  apply (isCofinal_iff_contravariantHEquivalence_over_target f).2
  simpa only [Category.comp_id] using h B (𝟙 B)

end HigherToposTheory
