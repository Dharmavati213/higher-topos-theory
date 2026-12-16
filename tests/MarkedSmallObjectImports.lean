import HigherToposTheory.Chapter3.MarkedSmallObject

/-!
Narrow-import regressions for the small object argument for marked anodyne maps (HTT Remark
3.1.1.3, last clause) and Corollary 3.1.1.7. Run with
`lake env lean -DwarningAsError=true tests/MarkedSmallObjectImports.lean` after building the Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe w u

namespace MarkedSmallObjectImportTests

noncomputable section

example {C : Type*} [Category* C] (G : MorphismProperty C) [HasSmallObjectArgument.{w} G] :
    weakSaturation.{w} G = G.rlp.llp :=
  weakSaturation_eq_llp_rlp G

example (X : SSet.{u}) [X.Finite] : Countable X.S := inferInstance

example {J : Type u} [SmallCategory J] {F : J ⥤ MarkedSSet.{u}} {c : Cocone F}
    (hc : IsColimit c) {e : (Δ[1] : SSet.{u}) ⟶ c.pt.obj} (he : e ∈ c.pt.marked) :
    ∃ (k : J) (e' : (Δ[1] : SSet.{u}) ⟶ (F.obj k).obj),
      e' ∈ (F.obj k).marked ∧ e' ≫ (c.ι.app k).hom = e :=
  exists_marked_of_isColimit hc he

example (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : MarkedSSet.{u})
    [IsCardinalPresentable X.obj κ] (hX : HasCardinalLT X.marked κ) :
    IsCardinalPresentable X κ :=
  isCardinalPresentable_of_hasCardinalLT_marked κ X hX

example (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : MarkedSSet.{u})
    (hX : HasCardinalLT X.obj.S κ) : IsCardinalPresentable X κ :=
  isCardinalPresentable_of_hasCardinalLT κ X hX

example (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : MarkedSSet.{u}) [Countable X.obj.S]
    (hκ : Cardinal.aleph0 < κ) : IsCardinalPresentable X κ :=
  isCardinalPresentable_of_countable κ X hκ

example {ι : Type u} (K : ι → SSet.{u}) :
    markedAnodyneGeneratorsOf K = innerHornGenerators ⊔ lastHornGenerators ⊔
      compositionGenerators ⊔ ofHoms fun i ↦ flatToSharp.app (K i) :=
  rfl

example {ι : Type u} (K : ι → SSet.{u}) : IsSmall.{u} (markedAnodyneGeneratorsOf K) :=
  inferInstance

example {ι : Type u} (K : ι → SSet.{u}) [∀ i, Countable (K i).S] (κ : Cardinal.{u})
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) {A B : MarkedSSet.{u}} {i : A ⟶ B}
    (hi : markedAnodyneGeneratorsOf K i) : IsCardinalPresentable A κ :=
  isCardinalPresentable_of_markedAnodyneGeneratorsOf K κ hκ hi

example {ι : Type u} (K : ι → SSet.{u}) [∀ i, Countable (K i).S] (κ : Cardinal.{u})
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (hκ : Cardinal.aleph0 < κ) :
    IsCardinalForSmallObjectArgument (markedAnodyneGeneratorsOf K) κ :=
  isCardinalForSmallObjectArgument_markedAnodyneGeneratorsOf K κ hκ

example {ι : Type u} (K : ι → SSet.{u}) [∀ i, Countable (K i).S] :
    HasSmallObjectArgument.{u} (markedAnodyneGeneratorsOf K) :=
  inferInstance

example {ι : Type u} (K : ι → SSet.{u}) [∀ i, Countable (K i).S] [∀ i, (K i).KanComplex]
    (hK : ∀ (L : SSet.{u}) [L.KanComplex] [Countable L.S], ∃ i, Nonempty (K i ≅ L)) :
    (markedAnodyneGeneratorsOf K).rlp.llp = markedAnodyne :=
  llp_rlp_markedAnodyneGeneratorsOf K hK

example : ∃ G : MorphismProperty MarkedSSet.{u}, IsSmall.{u} G ∧ HasSmallObjectArgument.{u} G ∧
    weakSaturation.{u} G = markedAnodyne :=
  exists_hasSmallObjectArgument_weakSaturation_eq_markedAnodyne

example : markedAnodyne.{u}.rlp.llp = markedAnodyne := llp_rlp_markedAnodyne

example : markedAnodyneGenerators.{u}.rlp.llp = markedAnodyne := llp_rlp_markedAnodyneGenerators

example : HasFunctorialFactorization markedAnodyne.{u} markedAnodyne.{u}.rlp := inferInstance

example {A B : MarkedSSet.{u}} (j : A ⟶ B) :
    markedAnodyne j ↔
      ∀ ⦃X S : MarkedSSet.{u}⦄ (p : X ⟶ S), CartesianConditions p → HasLiftingProperty j p :=
  markedAnodyne_iff_forall_cartesianConditions j

example : markedAnodyne.{u} (markSubcomplexToSharp Λ[2, 2]) :=
  markedAnodyne_markSubcomplexToSharp_horn_two_two

end

end MarkedSmallObjectImportTests
