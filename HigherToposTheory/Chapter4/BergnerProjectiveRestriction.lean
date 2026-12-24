module

public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenEquivalence
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import HigherToposTheory.Chapter1.EnrichedDiagramModels

/-!
# Projective restriction along the Bergner cofibrant replacement

Simplicial sets with the Kan–Quillen model structure form an excellent model
category (HTT Example A.3.2.18). Thus HTT Proposition A.3.3.8, in the form
`RestrictionEquivalence.restrictionLocalization_isEquivalence`, applies to the
literal enriched restriction along the Bergner replacement. The comparison
applies to the projective models chosen for the original chunk, via their
pointwise weak-equivalence equations.

Ported from Book PR #1343 (box A), adapted to `main`.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
open HigherToposTheory.JoyalBergner HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

universe s a h

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] [IsLocallyPresentable.{s} A]
  (T : EnrichedTensors SSet.{s} A) (S : EnrichedCotensors SSet.{s} A)

include S in
/-- This is the Bergner replacement map on the actual strict enriched index.
The chosen projective models can be those of the chunk construction. -/
theorem bergnerCofibrantReplacementLiteralRestriction
    [ModelCategory SmallSimplicialCategory.{s}] (D : SmallSimplicialCategory.{s})
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    ∀ (Mc : ProjectiveModel C T) (Md : ProjectiveModel D T),
      letI := Mc.model
      letI := Md.model
      (modelLocalizedRestriction p Mc.weakEquivalences_eq Md.weakEquivalences_eq).IsEquivalence := by
  intro C p Mc Md
  let := Mc.model
  let := Md.model
  have hgen : bergnerGenerators.rlp p := by
    rw [← rlp_weakSaturation.{s}, ← hC, cofibrations_rlp]
    exact mem_trivialFibrations p
  obtain ⟨hobj, hhom⟩ := (bergnerGenerators_rlp_iff p).1 hgen
  have hp : enrichedWeakEquivalences SSet.{s} p := by
    apply enrichedWeakEquivalences_of_surjective _ _ hobj
    intro x y
    have h := hhom x y
    change (cofibrations SSet.{s}).rlp _ at h
    rw [cofibrations_rlp] at h
    exact ((mem_trivialFibrations_iff _).1 h).2
  have he := RestrictionEquivalence.restrictionLocalization_isEquivalence T S
    isExcellentModelCategory_kan hT I J hI hJ p hp
  exact (modelLocalizedRestriction_isEquivalence_iff p Mc.weakEquivalences_eq
    Md.weakEquivalences_eq).2 he

include S in
/-- Literal restriction along the actual replacement preserves and reflects
isomorphism classes in the two chosen projective localizations. -/
theorem bergnerCofibrantReplacement_diagramIso_iff
    [ModelCategory SmallSimplicialCategory.{s}] (D : SmallSimplicialCategory.{s})
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    ∀ (Mc : ProjectiveModel C T) (Md : ProjectiveModel D T),
      letI := Mc.model
      letI := Md.model
      let Lc := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
      let Ld := (weakEquivalences (EnrichedFunctorCategory SSet D A)).Q
      ∀ F G, Nonempty (Lc.obj ((EnrichedFunctorCategory.restriction A p).obj F) ≅ Lc.obj ((EnrichedFunctorCategory.restriction A p).obj G)) ↔
        Nonempty (Ld.obj F ≅ Ld.obj G) := by
  intro C p Mc Md
  let := Mc.model
  let := Md.model
  let L := modelLocalizedRestriction p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let e := modelLocalizedRestrictionComparison p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let : L.IsEquivalence := bergnerCofibrantReplacementLiteralRestriction T S D hC hT I J hI hJ Mc Md
  intro Lc Ld F G
  exact ⟨fun ⟨i⟩ ↦ ⟨L.asEquivalence.fullyFaithfulFunctor.preimageIso
    (e.app F ≪≫ i ≪≫ (e.app G).symm)⟩,
    fun ⟨i⟩ ↦ ⟨(e.app F).symm ≪≫ L.mapIso i ≪≫ e.app G⟩⟩

include S in
/-- Every diagram on the actual replacement descends up to a projective
weak-equivalence class. The isomorphism is to the literal restriction
of a diagram on the original index. -/
theorem exists_projectiveDiagram_of_bergnerCofibrantReplacement
    [ModelCategory SmallSimplicialCategory.{s}] (D : SmallSimplicialCategory.{s})
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{s} I] [IsSmall.{s} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    ∀ (Mc : ProjectiveModel C T) (Md : ProjectiveModel D T),
      letI := Mc.model
      letI := Md.model
      let Lc := (weakEquivalences (EnrichedFunctorCategory SSet C A)).Q
      ∀ G, ∃ F, Nonempty (Lc.obj ((EnrichedFunctorCategory.restriction A p).obj F) ≅ Lc.obj G) := by
  intro C p Mc Md
  let := Mc.model
  let := Md.model
  let Wd := weakEquivalences (EnrichedFunctorCategory SSet D A)
  let L := modelLocalizedRestriction p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let e := modelLocalizedRestrictionComparison p Mc.weakEquivalences_eq Md.weakEquivalences_eq
  let : L.IsEquivalence := bergnerCofibrantReplacementLiteralRestriction T S D hC hT I J hI hJ Mc Md
  intro Lc G
  obtain ⟨F, hF⟩ := (Localization.Construction.objEquiv Wd).surjective
    (L.asEquivalence.inverse.obj (Lc.obj G))
  exact ⟨F, ⟨(e.app F).symm ≪≫ L.mapIso (eqToIso hF) ≪≫
    L.asEquivalence.counitIso.app (Lc.obj G)⟩⟩


end

end HigherToposTheory.StrictSimplicialDiagrams
