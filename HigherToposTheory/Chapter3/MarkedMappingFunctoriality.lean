module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces

/-!
# Functoriality of marked mapping objects in a slice

Postcomposition is defined by postcomposing marked evaluations over the base.
The two operations respect identity and composition of slice maps. These are
used when testing inverse homotopies in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- Postcomposition with a marked map over the base acts on the actual slice mapping object. -/
noncomputable def markedMapOverPostcomp (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S}
    (g : Y ⟶ Z) : markedMapOver X Y ⟶ markedMapOver X Z :=
  (markedMapOverEquiv X Z _).symm
    ⟨(markedMapOverEquiv X Y _ (𝟙 _)).1 ≫ g.left, by
      rw [Category.assoc, Over.w g, (markedMapOverEquiv X Y _ (𝟙 _)).2]⟩

/-- The transpose of a postcomposed family is the original transpose followed by the given
marked map. -/
theorem markedMapOverEquiv_comp_postcomp (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S}
    (g : Y ⟶ Z) {K : MarkedSSet.{u}} (a : K ⟶ markedMapOver X Y) :
    (markedMapOverEquiv X Z K (a ≫ markedMapOverPostcomp X g)).1 =
      (markedMapOverEquiv X Y K a).1 ≫ g.left := by
  rw [markedMapOverEquiv_comp, markedMapOverPostcomp, Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc, ← markedMapOverEquiv_comp, Category.comp_id]

private theorem markedMapOverEquiv_precomp {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (Z : MarkedSSetOver S) :
    (markedMapOverEquiv X Z _ (markedMapOverPrecomp f Z)).1 =
      f.left ▷ markedMapOver Y Z ≫ (markedMapOverEquiv Y Z _ (𝟙 _)).1 := by
  simpa only [Category.id_comp] using markedMapOverEquiv_comp_precomp f Z (𝟙 _)

@[simp]
theorem markedMapOverPrecomp_id (X Z : MarkedSSetOver S) :
    markedMapOverPrecomp (𝟙 X) Z = 𝟙 _ := by
  apply (markedMapOverEquiv X Z _).injective
  apply Subtype.ext
  rw [markedMapOverEquiv_precomp, Over.id_left, id_whiskerRight, Category.id_comp]

/-- Precomposition sends a composite in the marked slice to the reversed composite. -/
theorem markedMapOverPrecomp_comp {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (T : MarkedSSetOver S) :
    markedMapOverPrecomp (f ≫ g) T = markedMapOverPrecomp g T ≫ markedMapOverPrecomp f T := by
  apply (markedMapOverEquiv X T _).injective
  apply Subtype.ext
  rw [markedMapOverEquiv_comp_precomp, markedMapOverEquiv_precomp, markedMapOverEquiv_precomp,
    Over.comp_left, comp_whiskerRight, Category.assoc]

private theorem markedMapOverEquiv_postcomp (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S}
    (g : Y ⟶ Z) :
    (markedMapOverEquiv X Z _ (markedMapOverPostcomp X g)).1 =
      (markedMapOverEquiv X Y _ (𝟙 _)).1 ≫ g.left := by
  simpa only [Category.id_comp] using markedMapOverEquiv_comp_postcomp X g (𝟙 _)

@[simp]
theorem markedMapOverPostcomp_id (X Y : MarkedSSetOver S) :
    markedMapOverPostcomp X (𝟙 Y) = 𝟙 _ := by
  apply (markedMapOverEquiv X Y _).injective
  apply Subtype.ext
  rw [markedMapOverEquiv_postcomp, Over.id_left, Category.comp_id]

/-- Postcomposition sends a composite in the marked slice to the composite in the same order. -/
theorem markedMapOverPostcomp_comp (X : MarkedSSetOver S) {Y Z T : MarkedSSetOver S}
    (f : Y ⟶ Z) (g : Z ⟶ T) :
    markedMapOverPostcomp X (f ≫ g) = markedMapOverPostcomp X f ≫ markedMapOverPostcomp X g := by
  apply (markedMapOverEquiv X T _).injective
  apply Subtype.ext
  rw [markedMapOverEquiv_comp_postcomp, markedMapOverEquiv_postcomp, markedMapOverEquiv_postcomp,
    Over.comp_left, Category.assoc]

end HigherToposTheory.MarkedSSet
