module

public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter2.ContravariantSimplicialModel
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment

/-!
# The inclusion of contravariantly bifibrant objects into right fibrations

[HTT Lemma 2.2.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101),
April 2017, printed p. 83. The two subcategories carry the simplicial
enrichment of the original slice. A fibrant replacement of a right
fibration compares to it by a simplicial homotopy equivalence over the base.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SimplicialUnstraightening MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-- The original terminal triangle in the simplicial slice. -/
def contravariantTerminalTriangle {S : SSet.{u}} (A : Over S) : A ⟶ Over.mk (𝟙 S) :=
  Over.homMk A.hom (Category.comp_id _)

private theorem contravariantTerminalTriangle_unique {S : SSet.{u}} (A : Over S)
    (f : A ⟶ Over.mk (𝟙 S)) : f = contravariantTerminalTriangle A := by
  apply Over.OverMorphism.ext
  exact (Category.comp_id f.left).symm.trans (Over.w f)

private def contravariantSliceIsTerminal (S : SSet.{u}) : IsTerminal (Over.mk (𝟙 S)) :=
  IsTerminal.ofUniqueHom contravariantTerminalTriangle contravariantTerminalTriangle_unique

/-- The original full slice subcategory on right fibrations. -/
abbrev RightFibrationSlice (S : SSet.{u}) :=
  ObjectProperty.FullSubcategory (fun A : Over S ↦ rightFibrations A.hom)

/-- The full slice subcategory whose terminal triangles are contravariant
fibrations. Every object of the contravariant model is cofibrant. -/
abbrev ContravariantBifibrantSlice (S : SSet.{u}) :=
  ObjectProperty.FullSubcategory (fun A : Over S ↦ contravariantHFibrations S
    (contravariantTerminalTriangle A))

/-- For every model with the printed classes this is exactly the original
bifibrant-object predicate. -/
theorem contravariantTerminalTriangle_fibration_iff_bifibrant {S : SSet.{u}}
    [ModelCategory (Over S)] (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hF : fibrations (Over S) = contravariantHFibrations S) (A : Over S) :
    contravariantHFibrations S (contravariantTerminalTriangle A) ↔
      IsCofibrant A ∧ IsFibrant A := by
  have cof : IsCofibrant A := by
    rw [isCofibrant_iff, cofibration_iff, hC, contravariantCofibrations_iff]
    exact (initialIsInitial.isInitialObj (Over.forget S)).mono_from _
  rw [← hF, ← fibration_iff, ← isFibrant_iff_of_isTerminal _ (contravariantSliceIsTerminal S)]
  exact ⟨fun h ↦ ⟨cof, h⟩, And.right⟩

/-- A full subcategory of the given slice retains its original enriched homs. -/
@[expose, instance_reducible]
def sliceFullEnrichment {S : SSet.{u}} (P : ObjectProperty (Over S)) :
    EnrichedCategory SSet.{u} P.FullSubcategory where
  Hom A B := sliceEnrichedMapping A.obj B.obj
  id A := eId SSet A.obj
  comp A B C := eComp SSet A.obj B.obj C.obj
  id_comp A B := EnrichedCategory.id_comp A.obj B.obj
  comp_id A B := EnrichedCategory.comp_id A.obj B.obj
  assoc A B C D := EnrichedCategory.assoc A.obj B.obj C.obj D.obj

instance rightFibrationSliceEnrichment (S : SSet.{u}) :
    EnrichedCategory SSet.{u} (RightFibrationSlice S) := sliceFullEnrichment _

instance contravariantBifibrantSliceEnrichment (S : SSet.{u}) :
    EnrichedCategory SSet.{u} (ContravariantBifibrantSlice S) := sliceFullEnrichment _

/-- A bifibrant object has the original right fibration as its structure map. -/
theorem rightFibration_of_bifibrantSlice {S : SSet.{u}}
    (A : ContravariantBifibrantSlice S) : rightFibrations A.obj.hom :=
  (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_hom_of_contravariantHFibrations _ A.property)

/-- The original inclusion of the contravariantly bifibrant objects, with
identity action on the original simplicial mapping objects. -/
@[expose] def contravariantBifibrantToRightFibration (S : SSet.{u}) :
    EnrichedFunctor SSet.{u} (ContravariantBifibrantSlice S) (RightFibrationSlice S) where
  obj A := ⟨A.obj, rightFibration_of_bifibrantSlice A⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp A B C := by
    change eComp SSet A.obj B.obj C.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet A.obj B.obj C.obj
    simp

/-- The right-fibration hom is the actual space of sections of the target
structure map along the source structure map. -/
def rightFibrationSliceHomIso {S : SSet.{u}} (A B : RightFibrationSlice S) :
    (A ⟶[SSet.{u}] B) ≅ sectionSpace B.obj.hom A.obj.hom :=
  (sliceSimplicialSectionIso A.obj B.obj).symm

private theorem whisker_δ_one (A : SSet.{u}) :
    A ◁ stdSimplex.δ (1 : Fin 2) = fst A Δ[0] ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const,
      stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem whisker_δ_zero (A : SSet.{u}) :
    A ◁ stdSimplex.δ (0 : Fin 2) = fst A Δ[0] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, SSet.comp_const,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]

private abbrev sliceComponentMap {S : SSet.{u}} {A B : RightFibrationSlice S}
    (f : A.obj ⟶ B.obj) : (of A : ComponentCategory.{u} (RightFibrationSlice S)) ⟶ of B :=
  homMk (sliceZeroHomEquiv A.obj B.obj f)

set_option backward.isDefEq.respectTransparency false in
private theorem sliceComponentMap_id {S : SSet.{u}} (A : RightFibrationSlice S) :
    sliceComponentMap (𝟙 A.obj) = 𝟙 (of A) := by
  unfold sliceComponentMap
  rw [← homMk_id A]
  apply congrArg (homMk (x := A) (y := A))
  apply Subtype.ext
  change fst A.obj.left Δ[0] ≫ 𝟙 _ = fst _ _
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem sliceComponentMap_comp {S : SSet.{u}} {A B C : RightFibrationSlice S}
    (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) :
    sliceComponentMap f ≫ sliceComponentMap g = sliceComponentMap (f ≫ g) := by
  unfold sliceComponentMap
  rw [homMk_comp]
  apply congrArg (homMk (x := A) (y := C))
  apply Subtype.ext
  change CartesianMonoidalCategory.lift (fst A.obj.left Δ[0] ≫ f.left)
      (CartesianMonoidalCategory.snd A.obj.left Δ[0]) ≫ fst B.obj.left Δ[0] ≫ g.left =
    fst A.obj.left Δ[0] ≫ (f ≫ g).left
  rw [CartesianMonoidalCategory.lift_fst_assoc, Over.comp_left, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem sliceComponentMap_of_homotopic {S : SSet.{u}}
    {A B : RightFibrationSlice S} {f g : A.obj ⟶ B.obj}
    (h : SimplicialHomotopicOver f g) : sliceComponentMap f = sliceComponentMap g := by
  obtain ⟨H, hH⟩ := h
  let e : (sliceEnrichedMapping A.obj B.obj) _⦋1⦌ := ⟨H.h, hH⟩
  apply SSet.π₀.sound
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    change (A.obj.left ◁ stdSimplex.δ (1 : Fin 2)) ≫ H.h = fst A.obj.left Δ[0] ≫ f.left
    rw [whisker_δ_one, Category.assoc, H.h₀]
  · apply Subtype.ext
    change (A.obj.left ◁ stdSimplex.δ (0 : Fin 2)) ≫ H.h = fst A.obj.left Δ[0] ≫ g.left
    rw [whisker_δ_zero, Category.assoc, H.h₁]

private theorem sliceComponentIso {S : SSet.{u}} {A B : RightFibrationSlice S}
    (f : A.obj ⟶ B.obj) (h : HasSimplicialHomotopyInverseOver f) :
    Nonempty ((of A : ComponentCategory.{u} (RightFibrationSlice S)) ≅ of B) := by
  obtain ⟨g, hfg, hgf⟩ := h
  exact ⟨
    { hom := sliceComponentMap f
      inv := sliceComponentMap g
      hom_inv_id := (sliceComponentMap_comp f g).trans
        ((sliceComponentMap_of_homotopic hfg).trans (sliceComponentMap_id A))
      inv_hom_id := (sliceComponentMap_comp g f).trans
        ((sliceComponentMap_of_homotopic hgf).trans (sliceComponentMap_id B)) }⟩

/-- The actual terminal factorization gives a bifibrant representative and
a specified slice homotopy inverse to its original replacement arrow. -/
theorem exists_contravariantBifibrantReplacement {S : SSet.{u}} (A : RightFibrationSlice S) :
    ∃ (B : ContravariantBifibrantSlice S) (f : A.obj ⟶ B.obj),
      contravariantCofibrations S f ∧ contravariantHEquivalences S f ∧
        HasSimplicialHomotopyInverseOver f := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
  let := M
  let d := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S))
    (contravariantTerminalTriangle A.obj)
  have hB : contravariantHFibrations S (contravariantTerminalTriangle d.Z) := by
    rw [← contravariantTerminalTriangle_unique d.Z d.p, ← hF]
    exact d.hp
  let B : ContravariantBifibrantSlice S := ⟨d.Z, hB⟩
  have hc : contravariantCofibrations S d.i := by
    have hi : cofibrations (Over S) d.i := d.hi.1
    rwa [hC] at hi
  have hw : contravariantHEquivalences S d.i := by
    have hi : weakEquivalences (Over S) d.i := d.hi.2
    rwa [hW] at hi
  have hpoint := (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence
    d.i A.property (rightFibration_of_bifibrantSlice B)).1 hw
  have hinv : HasSimplicialHomotopyInverseOver d.i :=
    ((rightFibrationPointwiseEquivalence_tfae d.i A.property
      (rightFibration_of_bifibrantSlice B)).out 1 2).1 hpoint
  exact ⟨B, d.i, hc, hw, hinv⟩

/-- The original inclusion is an equivalence of simplicial categories.
The argument works over any base, so it includes every standard simplex. -/
theorem contravariantBifibrantToRightFibration_isGeometricEquivalence (S : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (contravariantBifibrantToRightFibration S) := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff (contravariantBifibrantToRightFibration S)).2
  refine ⟨fun A B ↦ ?_, ⟨fun A ↦ ?_⟩⟩
  · change IsIso (simplicialGeometricWeakEquivalences.Q.map (𝟙 _))
    exact Functor.map_isIso _ _
  · let A' : RightFibrationSlice S := A
    obtain ⟨B, f, _, _, hf⟩ := exists_contravariantBifibrantReplacement A'
    let B' := (contravariantBifibrantToRightFibration S).obj B
    obtain ⟨e⟩ := sliceComponentIso (A := A') (B := B') f hf
    exact ⟨of B, ⟨e.symm⟩⟩

/-- **HTT Lemma 2.2.3.9.** The literal inclusion over the standard simplex. -/
theorem contravariantBifibrantToRightFibration_simplex (n : ℕ) :
    SimplicialFunctor.IsGeometricEquivalence
      (contravariantBifibrantToRightFibration (Δ[n] : SSet.{u})) :=
  contravariantBifibrantToRightFibration_isGeometricEquivalence _

end

end HigherToposTheory
