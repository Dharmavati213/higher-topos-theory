module

public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Compatible Kan-fibration replacement of a diagram map

The filtered homotopy pullback calculation in
[HTT Proposition 5.3.3.3(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412)
(April 9, 2017, printed pp. 394–395) uses squares of Kan complexes. Factoring
a leg by the horn small-object argument in the ordinary functor category
keeps its replacement compatible with all transition maps.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

/-- Factor a natural transformation between diagrams of Kan complexes, with a Kan
fibration on the right and an anodyne map with a simplicial homotopy inverse on
the left at every stage. The intermediate Kan complexes form one diagram, so
both factors commute with its transition maps. -/
theorem exists_compatibleKanFibrationReplacement {I : Type v} [Category.{w} I]
    {A S : I ⥤ SSet.{u}} (f : A ⟶ S)
    (hA : ∀ j, (A.obj j).KanComplex) (hS : ∀ j, (S.obj j).KanComplex) :
    ∃ (W : I ⥤ SSet.{u}) (i : A ⟶ W) (p : W ⟶ S), i ≫ p = f ∧
      ∀ j, (W.obj j).KanComplex ∧ SSet.anodyneExtensions (i.app j) ∧
        HasSimplicialHomotopyInverse (i.app j) ∧ Fibration (p.app j) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let F := factorizationData (J.rlp.llp.functorCategory I) (J.rlp.functorCategory I) f
  refine ⟨F.Z, F.i, F.p, F.fac, fun j ↦ ?_⟩
  have : (A.obj j).KanComplex := hA j
  have : (S.obj j).KanComplex := hS j
  have hp : Fibration (F.p.app j) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (F.hp j)
  have hW : (F.Z.obj j).KanComplex := isFibrant_of_fibration (F.p.app j)
  have hi : SSet.anodyneExtensions (F.i.app j) := F.hi j
  obtain ⟨r, hr, H, h₀, h₁, -⟩ := exists_relativeDeformationRetraction_of_anodyne (F.i.app j) hi
  exact ⟨hW, hi, hasSimplicialHomotopyInverse_of_strictRetraction _ r hr H h₀ h₁, hp⟩

end HigherToposTheory
