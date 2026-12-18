module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import Mathlib.Topology.Homotopy.Equiv

import HigherToposTheory.Chapter1.SingularWeakEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Whitehead's theorem for simplicial realizations

The realized prism identifies continuous homotopies out of a realization
with simplicial homotopies between the adjoints into a singular complex.
Consequently a weak homotopy equivalence induces a bijection on homotopy
classes of maps out of any realization. A weak equivalence between
realizations therefore has a continuous homotopy inverse.

This is the realized-space case of Whitehead's theorem described in
[HTT §1.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=34)
and supplies a comparison for the topological model of spaces in
[HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Topology unitInterval

universe u

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

private theorem rightEndpoint_comp_braiding {A : SSet.{u}} (right : Bool) :
    (if right then SSet.ι₁ else SSet.ι₀) ≫ (β_ A (Δ[1] : SSet.{u})).hom =
      RealizedPrism.face A right := by
  rw [← RealizedPrism.face_comp_braiding_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A continuous homotopy out of a realization gives an ordinary simplicial
homotopy of the adjoint maps into the singular complex. -/
def singularAdjointHomotopy {A : SSet.{u}} {Y : TopCat.{u}} {f g : |A| ⟶ Y}
    (H : f.hom.Homotopy g.hom) :
    SSet.Homotopy ((sSetTopAdj.homEquiv A Y) f) ((sSetTopAdj.homEquiv A Y) g) := by
  let k : |(Δ[1] : SSet.{u}) ⊗ A| ⟶ Y :=
    TopCat.ofHom ((H : C(I × |A|, Y)).comp (RealizedPrism.homeo A))
  let a := sSetTopAdj.homEquiv _ _ k
  have he (right : Bool) : RealizedPrism.face A right ≫ a =
      (sSetTopAdj.homEquiv A Y) (if right then g else f) := by
    rw [← sSetTopAdj.homEquiv_naturality_left]
    apply congrArg (sSetTopAdj.homEquiv A Y)
    apply TopCat.ext
    intro x
    change H (RealizedPrism.homeo A (toTop.map (RealizedPrism.face A right) x)) = _
    rw [RealizedPrism.homeo_face]
    cases right
    · exact H.map_zero_left x
    · exact H.map_one_left x
  refine simplicialHomotopyOfCylinder ((β_ A (Δ[1] : SSet.{u})).hom ≫ a) ?_ ?_
  · rw [← Category.assoc]
    exact (congrArg (fun f' : A ⟶ Δ[1] ⊗ A ↦ f' ≫ a)
      (rightEndpoint_comp_braiding false)).trans (he false)
  · rw [← Category.assoc]
    exact (congrArg (fun f' : A ⟶ Δ[1] ⊗ A ↦ f' ≫ a)
      (rightEndpoint_comp_braiding true)).trans (he true)

/-- A simplicial homotopy into a singular complex gives a continuous
homotopy between the corresponding maps out of the realization. -/
def realizationAdjointHomotopy {A : SSet.{u}} {Y : TopCat.{u}} {f g : A ⟶ TopCat.toSSet.obj Y}
    (H : SSet.Homotopy f g) :
    ((sSetTopAdj.homEquiv A Y).symm f).hom.Homotopy
      ((sSetTopAdj.homEquiv A Y).symm g).hom := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, TopCat.hom_comp, TopCat.hom_comp]
  exact (ContinuousMap.Homotopy.refl (sSetTopAdj.counit.app Y).hom).comp
    (realizeSimplicialHomotopy H)

/-- Continuous homotopies out of a realization correspond to ordinary
simplicial cylinder homotopies between the adjoint maps. -/
theorem homotopic_iff_singularAdjoint {A : SSet.{u}} {Y : TopCat.{u}} (f g : |A| ⟶ Y) :
    f.hom.Homotopic g.hom ↔
      Nonempty (SSet.Homotopy ((sSetTopAdj.homEquiv A Y) f) ((sSetTopAdj.homEquiv A Y) g)) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨singularAdjointHomotopy H⟩
  · rintro ⟨H⟩
    refine ⟨?_⟩
    simpa only [Equiv.symm_apply_apply] using realizationAdjointHomotopy H

private theorem singularMap_hasHomotopyInverse {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : IsWeakHomotopyEquivalence f.hom) :
    HasSimplicialHomotopyInverse (TopCat.toSSet.map f) := by
  let : (TopCat.toSSet.obj X).KanComplex := singularSet_kanComplex X
  let : (TopCat.toSSet.obj Y).KanComplex := singularSet_kanComplex Y
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      ((singular_map_weakEquivalence_iff f).2 hf))

/-- A weak homotopy equivalence is surjective on homotopy classes of maps
out of any simplicial realization. -/
theorem realizedHomotopic_postcomp_surjective (A : SSet.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (g : |A| ⟶ Y) :
    ∃ a : |A| ⟶ X, (f.hom.comp a.hom).Homotopic g.hom := by
  obtain ⟨s, _, ⟨H⟩⟩ := singularMap_hasHomotopyInverse f hf
  let g' := (sSetTopAdj.homEquiv A Y) g
  let a := (sSetTopAdj.homEquiv A X).symm (g' ≫ s)
  refine ⟨a, ?_⟩
  change (a ≫ f).hom.Homotopic g.hom
  apply (homotopic_iff_singularAdjoint (a ≫ f) g).2
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simpa only [Category.assoc, Category.comp_id, g'] using homotopy_precomp g' H

/-- Postcomposition with a weak homotopy equivalence is injective on
homotopy classes of maps out of a simplicial realization. -/
theorem realizedHomotopic_postcomp_injective (A : SSet.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : IsWeakHomotopyEquivalence f.hom) (a b : |A| ⟶ X)
    (h : (f.hom.comp a.hom).Homotopic (f.hom.comp b.hom)) :
    a.hom.Homotopic b.hom := by
  obtain ⟨s, ⟨H⟩, _⟩ := singularMap_hasHomotopyInverse f hf
  obtain ⟨K⟩ := (homotopic_iff_singularAdjoint (a ≫ f) (b ≫ f)).1 h
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right] at K
  let a' := (sSetTopAdj.homEquiv A X) a
  let b' := (sSetTopAdj.homEquiv A X) b
  let f' := TopCat.toSSet.map f
  let a₀ := (sSetTopAdj.homEquiv A X).symm (a' ≫ f' ≫ s)
  let b₀ := (sSetTopAdj.homEquiv A X).symm (b' ≫ f' ≫ s)
  have ha : a₀.hom.Homotopic a.hom := by
    obtain ⟨ha⟩ := homotopy_precomp a' H
    exact ⟨by simpa only [Category.comp_id, Equiv.symm_apply_apply, a', a₀, f'] using
      realizationAdjointHomotopy ha⟩
  have hb : b₀.hom.Homotopic b.hom := by
    obtain ⟨hb⟩ := homotopy_precomp b' H
    exact ⟨by simpa only [Category.comp_id, Equiv.symm_apply_apply, b', b₀, f'] using
      realizationAdjointHomotopy hb⟩
  have hab : a₀.hom.Homotopic b₀.hom := by
    obtain ⟨hab⟩ := homotopy_postcomp K s
    exact ⟨by simpa only [Category.assoc, a', b', a₀, b₀, f'] using realizationAdjointHomotopy hab⟩
  exact ha.symm.trans (hab.trans hb)

/-- Whitehead's theorem for maps between actual simplicial realizations.
The given continuous map need not be the realization of a simplicial map. -/
def realizedWhitehead {A B : SSet.{u}} (f : |A| ⟶ |B|)
    (hf : IsWeakHomotopyEquivalence f.hom) : ContinuousMap.HomotopyEquiv |A| |B| := by
  let h := realizedHomotopic_postcomp_surjective B f hf (𝟙 |B|)
  let g := h.choose
  have hfg : (f.hom.comp g.hom).Homotopic (ContinuousMap.id |B|) := h.choose_spec
  refine ⟨f.hom, g.hom, ?_, hfg⟩
  apply realizedHomotopic_postcomp_injective A f hf (f ≫ g) (𝟙 |A|)
  simpa only [TopCat.hom_comp, TopCat.hom_id, ContinuousMap.comp_assoc,
    ContinuousMap.id_comp, ContinuousMap.comp_id] using hfg.comp (ContinuousMap.Homotopic.refl f.hom)

/-- The forward map of the Whitehead equivalence is the original continuous map. -/
theorem realizedWhitehead_toFun {A B : SSet.{u}} (f : |A| ⟶ |B|)
    (hf : IsWeakHomotopyEquivalence f.hom) : (realizedWhitehead f hf).toFun = f.hom := by
  rfl

/-- Singular evaluation at a realized space is a continuous homotopy equivalence. -/
def realizedSingularCounitHomotopyEquiv (A : SSet.{u}) :
    ContinuousMap.HomotopyEquiv (toTop.obj (TopCat.toSSet.obj |A|)) |A| :=
  realizedWhitehead (sSetTopAdj.counit.app |A|)
    (singularEvaluationCounit_isWeakHomotopyEquivalence |A|)

/-- The equivalence is given by the actual singular evaluation counit. -/
theorem realizedSingularCounitHomotopyEquiv_toFun (A : SSet.{u}) :
    (realizedSingularCounitHomotopyEquiv A).toFun = (sSetTopAdj.counit.app |A|).hom :=
  realizedWhitehead_toFun _ _

end
end HigherToposTheory
