module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Kan groupoid completion

[HTT Remark 1.2.5.5, printed p. 36](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=54).
A weak equivalence to a Kan complex has the groupoid-completion universal
property: restriction along it is a simplicial homotopy equivalence on
the mapping spaces into every Kan complex. This applies to the actual
realization–singular unit. The ordinary inclusion of Kan complexes into
quasicategories has no left adjoint.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- The actual restriction map into a Kan complex has a simplicial homotopy
inverse whenever the map of source simplicial sets is a geometric weak equivalence. -/
theorem hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence
    {A B : SSet.{u}} {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f)
    (Q : SSet.{u}) [Q.KanComplex] : HasSimplicialHomotopyInverse ((pre f).app Q) := by
  have hReplacement : SimplicialMap.IsCategoricalEquivalence (kanReplacement.map f) :=
    .of_categoricalEquivalences _
      ((isIso_toKanHomotopyCategory_map_iff_categoricalEquivalences_kanReplacement_map f).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf))
  have hUnit (X : SSet.{u}) :
      SimplicialMap.IsCategoricalEquivalence ((pre (kanReplacementUnit.app X)).app Q) :=
    .of_categoricalEquivalences _ (SSet.categoricalEquivalence_of_rlp_monomorphisms
      ((anodyneExtensions_kanReplacementUnit X).rlp_pre (Q := Q)))
  have hSquare : (pre (kanReplacementUnit.app B)).app Q ≫ (pre f).app Q =
      (pre (kanReplacement.map f)).app Q ≫ (pre (kanReplacementUnit.app A)).app Q := by
    simpa only [Functor.id_map, pre_map, NatTrans.comp_app] using
      congrArg (fun g : A ⟶ kanReplacement.obj B ↦ (pre g).app Q)
        (kanReplacementUnit.naturality f)
  have hPre : SimplicialMap.IsCategoricalEquivalence ((pre f).app Q) := by
    apply (hUnit B).of_precomp
    rw [hSquare]
    exact (hReplacement.functorSimplicialSet_precomp Q).comp (hUnit A)
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    hPre.categoricalEquivalences

/-- Testing restriction on the actual mapping spaces into Kan complexes
detects geometric weak equivalences. -/
theorem simplicialGeometricWeakEquivalences_iff_pre_kanHomotopyEquivalence
    {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialGeometricWeakEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.KanComplex],
      HasSimplicialHomotopyInverse ((pre f).app Q) := by
  refine ⟨fun h Q _ ↦ hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence h Q, ?_⟩
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_kanTests]
  exact fun h Q _ ↦ bijective_hoIsoClasses_of_kanHomotopyInverse (h Q)

/-- Restriction along the realization–singular unit is a homotopy equivalence
on the actual functor simplicial sets with Kan target. -/
theorem hasSimplicialHomotopyInverse_pre_singularRealizationUnit
    (A Q : SSet.{u}) [Q.KanComplex] :
    HasSimplicialHomotopyInverse ((pre (sSetTopAdj.unit.app A)).app Q) :=
  hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_unit A) Q

/-- The weak equivalence from a quasicategory to the singular simplicial set
of its realization is categorical precisely when the quasicategory is Kan. -/
theorem isCategoricalEquivalence_singularRealizationUnit_iff
    (A : SSet.{u}) [A.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (sSetTopAdj.unit.app A) ↔ A.KanComplex := by
  let _ := singularSet_kanComplex (toTop.obj A)
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_kanComplex_and_isIso (A := A) (B := TopCat.toSSet.obj (toTop.obj A))]
  exact and_iff_left (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_unit A))

/-- The standard interval has a forward edge and no reverse edge, so it is
a quasicategory that fails the Kan condition. -/
theorem not_kanComplex_stdSimplex_one : ¬ (Δ[1] : SSet.{u}).KanComplex := by
  intro h
  let f := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let _ := kanComplex_standardPoint.{u}
  have hIso := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f
    (simplicialGeometricWeakEquivalences_stdSimplex f)
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    (.of_categoricalEquivalences _ ((categoricalEquivalences_iff_kanComplex_and_isIso f).2 ⟨h, hIso⟩))

/-- A left adjoint to the ordinary inclusion of Kan complexes into
quasicategories would have an invertible unit at the standard interval.
The unit would factor its monomorphic Kan replacement and would be epic
because every simplicial set embeds in a Kan complex. -/
theorem kanInclusion_hasNoLeftAdjoint
    (hle : (SSet.KanComplex : ObjectProperty SSet.{u}) ≤ SSet.Quasicategory) :
    ¬ ∃ L : SSet.QCat.{u} ⥤ KanCat.{u},
      Nonempty (L ⊣ ObjectProperty.ιOfLE hle) := by
  rintro ⟨L, ⟨adj⟩⟩
  let A : SSet.QCat.{u} := ⟨Δ[1], inferInstance⟩
  let η := (adj.unit.app A).hom
  have restriction (K : KanCat.{u}) :
      Function.Bijective (fun g : (L.obj A).obj ⟶ K.obj ↦ η ≫ g) := by
    constructor
    · intro g g' h
      have h' : (ObjectProperty.homMk g : L.obj A ⟶ K) = ObjectProperty.homMk g' := by
        apply (adj.homEquiv A K).injective
        rw [adj.homEquiv_unit, adj.homEquiv_unit]
        exact ObjectProperty.hom_ext _ h
      exact congrArg (fun k : L.obj A ⟶ K ↦ k.hom) h'
    · intro f
      let g := (adj.homEquiv A K).symm
        (ObjectProperty.homMk f : A ⟶ (ObjectProperty.ιOfLE hle).obj K)
      refine ⟨g.hom, ?_⟩
      have h := adj.homEquiv_unit A K g
      change (adj.homEquiv A K) ((adj.homEquiv A K).symm _) = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact (congrArg (fun k : A ⟶ (ObjectProperty.ιOfLE hle).obj K ↦ k.hom) h).symm
  have replacement_mono (X : SSet.{u}) : Mono (kanReplacementUnit.app X) :=
    anodyneExtensions_le_monomorphisms _ (anodyneExtensions_kanReplacementUnit X)
  let replacement (X : SSet.{u}) : KanCat.{u} :=
    ⟨kanReplacement.obj X, kanComplex_kanReplacement X⟩
  let _ : Mono (kanReplacementUnit.app A.obj) := replacement_mono A.obj
  obtain ⟨g, hg⟩ := (restriction (replacement A.obj)).surjective
    (kanReplacementUnit.app A.obj)
  let _ : Mono η := mono_of_mono_fac hg
  let _ : Epi η := ⟨fun {Y} a b hab ↦ by
    let j := kanReplacementUnit.app Y
    let _ : Mono j := replacement_mono Y
    apply (cancel_mono j).1
    apply (restriction (replacement Y)).injective
    change η ≫ a ≫ j = η ≫ b ≫ j
    rw [← Category.assoc, ← Category.assoc, hab]⟩
  let _ : IsIso η := isIso_of_mono_of_epi η
  let _ : ((L ⋙ ObjectProperty.ιOfLE hle).obj A).obj.KanComplex := (L.obj A).property
  exact not_kanComplex_stdSimplex_one (isFibrant_of_fibration η)

end HigherToposTheory
