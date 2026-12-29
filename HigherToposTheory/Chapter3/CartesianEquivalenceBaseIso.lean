module

public import HigherToposTheory.Chapter3.CartesianEquivalences
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

/-!
# Cartesian equivalences under isomorphism of the base

Postcomposition with an isomorphism of simplicial bases preserves the over-base
equations for flat mapping objects and the natural markings of the fibrations
used to test Cartesian equivalences. This applies to the double opposite in
[HTT Remark 3.1.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {S T : SSet.{u}}

/-- Postcomposition by the marked isomorphism leaves the flat mapping subcomplex unchanged. -/
theorem flatMapOver_map_baseIso (e : S ≅ T) (X Y : MarkedSSetOver S) :
    flatMapOver ((Over.map (sharp.map e.hom)).obj X) ((Over.map (sharp.map e.hom)).obj Y) =
      flatMapOver X Y := by
  ext n σ
  rw [mem_flatMapOver_iff, mem_flatMapOver_iff]
  change _ ≫ (Y.hom.hom ≫ e.hom) = _ ≫ (X.hom.hom ≫ e.hom) ↔ _
  simp only [← Category.assoc, cancel_mono]
  rfl

/-- The mapping-object isomorphism over the old and new base fixes the parameter simplices. -/
def flatMapOverBaseIso (e : S ≅ T) (X Y : MarkedSSetOver S) :
    (flatMapOver X Y : SSet.{u}) ≅
      (flatMapOver ((Over.map (sharp.map e.hom)).obj X)
        ((Over.map (sharp.map e.hom)).obj Y) : SSet.{u}) :=
  SSet.Subcomplex.eqToIso (flatMapOver_map_baseIso e X Y).symm

@[reassoc (attr := simp)]
theorem flatMapOverBaseIso_hom_ι (e : S ≅ T) (X Y : MarkedSSetOver S) :
    (flatMapOverBaseIso e X Y).hom ≫
      (flatMapOver ((Over.map (sharp.map e.hom)).obj X)
        ((Over.map (sharp.map e.hom)).obj Y)).ι = (flatMapOver X Y).ι := by
  unfold flatMapOverBaseIso
  simp

/-- The comparison transports the same marked family over the isomorphic base. -/
theorem flatMapOverEquiv_comp_baseIso (e : S ≅ T) (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : K ⟶ (flatMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv K ((Over.map (sharp.map e.hom)).obj X)
      ((Over.map (sharp.map e.hom)).obj Y) (g ≫ (flatMapOverBaseIso e X Y).hom)).1 =
      (flatMapOverEquiv K X Y g).1 := by
  rw [flatMapOverEquiv_apply_coe, flatMapOverEquiv_apply_coe, Category.assoc,
    flatMapOverBaseIso_hom_ι]
  rfl

/-- Precomposition with a marked slice map commutes with the base comparison. -/
theorem flatMapOverBaseIso_naturality (e : S ≅ T) {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (Z : MarkedSSetOver S) :
    (flatMapOverBaseIso e Y Z).hom ≫
        flatMapOverPrecomp ((Over.map (sharp.map e.hom)).map f)
          ((Over.map (sharp.map e.hom)).obj Z) =
      flatMapOverPrecomp f Z ≫ (flatMapOverBaseIso e X Z).hom := by
  apply (flatMapOverEquiv _ _ _).injective
  apply Subtype.ext
  have hY := flatMapOverEquiv_comp_baseIso e _ Y Z (𝟙 (flatMapOver Y Z : SSet.{u}))
  rw [Category.id_comp] at hY
  rw [flatMapOverEquiv_comp_precomp, flatMapOverEquiv_comp_baseIso, hY]
  have h := flatMapOverEquiv_comp_precomp f Z (𝟙 (flatMapOver Y Z : SSet.{u}))
  rw [Category.id_comp] at h
  change flat.obj _ ◁ f.left ≫ _ = _
  exact h.symm

private theorem mk_eq_of_marked_eq {A : SSet.{u}} (q : A ⟶ T)
    {M N : Set ((Δ[1] : SSet.{u}) ⟶ A)} (hM : ∀ x, SSet.const x ∈ M)
    (hN : ∀ x, SSet.const x ∈ N) (h : M = N) :
    MarkedSSetOver.mk ⟨A, M, hM⟩ q = MarkedSSetOver.mk ⟨A, N, hN⟩ q := by
  subst N
  rfl

/-- The test object of a naturally marked Cartesian fibration is transported to the canonical
presentation for the composite with an isomorphic base. -/
theorem map_baseIso_natural {A : SSet.{u}} (e : S ≅ T) {p : A ⟶ S} {q : A ⟶ T}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) (h : p ≫ e.hom = q) :
    (Over.map (sharp.map e.hom)).obj (MarkedSSetOver.mk (natural p hp) p) =
      MarkedSSetOver.mk (natural q hq) q := by
  subst q
  let := hp.innerFibration
  have hmark : (natural p hp).marked = (natural (p ≫ e.hom) hq).marked := by
    ext a
    exact isPCartesianEdge_iff_isCartesianEdge_comp p e.hom a
      (isCartesianEdge_of_isIso e.hom (a ≫ p))
  change MarkedSSetOver.mk (natural p hp) (p ≫ e.hom) =
    MarkedSSetOver.mk (natural (p ≫ e.hom) hq) (p ≫ e.hom)
  exact mk_eq_of_marked_eq (p ≫ e.hom) _ _ hmark

private theorem isCategoricalEquivalence_precomp_map_baseIso_iff (e : S ≅ T)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (Z : MarkedSSetOver S) :
    SimplicialMap.IsCategoricalEquivalence
        (flatMapOverPrecomp ((Over.map (sharp.map e.hom)).map f)
          ((Over.map (sharp.map e.hom)).obj Z)) ↔
      SimplicialMap.IsCategoricalEquivalence (flatMapOverPrecomp f Z) := by
  have hX := SimplicialMap.IsCategoricalEquivalence.of_isIso (flatMapOverBaseIso e X Z).hom
  have hY := SimplicialMap.IsCategoricalEquivalence.of_isIso (flatMapOverBaseIso e Y Z).hom
  constructor
  · intro hf
    apply hX.of_postcomp
    rw [← flatMapOverBaseIso_naturality]
    exact hY.comp hf
  · intro hf
    apply hY.of_precomp
    rw [flatMapOverBaseIso_naturality]
    exact hf.comp hX

/-- Postcomposition with a simplicial base isomorphism preserves and reflects Cartesian
equivalences of marked slice maps. -/
theorem isCartesianEquivalence_map_baseIso_iff (e : S ≅ T) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) :
    IsCartesianEquivalence ((Over.map (sharp.map e.hom)).map f) ↔
      IsCartesianEquivalence f := by
  constructor
  · intro hf A p hp
    have hq := isCartesianFibration_comp hp (isCartesianFibration_of_isIso e.hom)
    apply (isCategoricalEquivalence_precomp_map_baseIso_iff e f
      (MarkedSSetOver.mk (natural p hp) p)).1
    rw [map_baseIso_natural e hp hq rfl]
    exact hf _ hq
  · intro hf A q hq
    let p := q ≫ e.inv
    have hp : IsCartesianFibration p :=
      isCartesianFibration_comp hq (isCartesianFibration_of_isIso e.inv)
    have heq : p ≫ e.hom = q := by simp [p]
    rw [← map_baseIso_natural e hp hq heq]
    exact (isCategoricalEquivalence_precomp_map_baseIso_iff e f _).2 (hf p hp)

end HigherToposTheory.MarkedSSet
