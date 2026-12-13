module

public import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter1.GeometricHomotopyPoints

/-!
# The realization–singular adjunction in CG

The ordinary realization is compactly generated and weakly Hausdorff, so
it defines a realization into the enriching category CG. The continuous
maps are those of ordinary spaces, and the singular complexes agree
naturally after forgetting. This identifies the adjunction and its
unit and counit with the ordinary ones in
[HTT §1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).

The realized projections have the CG product universal property. The
inverse pointwise pairing is continuous on compact Hausdorff probes by
the product probe theorem and hence continuous on every CG source.
Together with the realized point this gives the strong monoidal structure.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet Simplicial Convexity
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct isTerminalTensorUnit
  preservesLimit_empty_of_isIso_terminalComparison
  preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison)
open scoped Topology

universe u

namespace HigherToposTheory

noncomputable section

/-- The ordinary simplicial realization with its compactly generated
weakly Hausdorff structure. -/
@[expose]
def cgGeometricRealization : SSet.{u} ⥤ CompactlyGeneratedWeakHausdorff.{u} where
  obj X := ObjectProperty.FullSubcategory.mk
    { toTop := toTop.obj X, is_compactly_generated := compactlyGenerated_realization X }
    (isWeakHausdorff_realization X)
  map f := cgHom (toTop.map f).hom
  map_id X := cgForgetToTopFullyFaithful.map_injective (toTop.map_id X)
  map_comp f g := cgForgetToTopFullyFaithful.map_injective (toTop.map_comp f g)

/-- The underlying functor of the CG realization is the actual ordinary realization. -/
def cgGeometricRealizationForgetIso : cgGeometricRealization.{u} ⋙ cgForgetToTop ≅ toTop :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change toTop.map f ≫ 𝟙 _ = 𝟙 _ ≫ toTop.map f
    simp)

private abbrev forgetRealizationHomEquiv (X : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (cgGeometricRealization.obj X ⟶ Y) ≃ (toTop.obj X ⟶ cgForgetToTop.obj Y) :=
  cgForgetToTopFullyFaithful.homEquiv

private abbrev realizationHomEquiv (X : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (cgGeometricRealization.obj X ⟶ Y) ≃ (X ⟶ cgSingular.obj Y) :=
  (forgetRealizationHomEquiv X Y).trans
    ((sSetTopAdj.homEquiv X (cgForgetToTop.obj Y)).trans
      (cgSingularIso.app Y).symm.homToEquiv)

/-- The actual CG realization is left adjoint to the Book's CG singular functor. -/
def cgGeometricRealizationAdjunction : cgGeometricRealization.{u} ⊣ cgSingular.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := realizationHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply cgForgetToTopFullyFaithful.map_injective
        change forgetRealizationHomEquiv X' Y
          ((realizationHomEquiv X' Y).symm (f ≫ g)) = cgForgetToTop.map
            (cgGeometricRealization.map f ≫ (realizationHomEquiv X Y).symm g)
        rw [Functor.map_comp]
        change forgetRealizationHomEquiv X' Y
          ((realizationHomEquiv X' Y).symm (f ≫ g)) = toTop.map f ≫
            forgetRealizationHomEquiv X Y ((realizationHomEquiv X Y).symm g)
        simp only [realizationHomEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
        change (sSetTopAdj.homEquiv _ _).symm ((f ≫ g) ≫ cgSingularIso.hom.app Y) =
          toTop.map f ≫ (sSetTopAdj.homEquiv _ _).symm (g ≫ cgSingularIso.hom.app Y)
        rw [Category.assoc]
        exact sSetTopAdj.homEquiv_naturality_left_symm _ _
      homEquiv_naturality_right := by
        intro X Y Y' f g
        change sSetTopAdj.homEquiv _ _ (forgetRealizationHomEquiv X Y' (f ≫ g)) ≫ cgSingularIso.inv.app Y' =
          (sSetTopAdj.homEquiv _ _ (forgetRealizationHomEquiv X Y f) ≫ cgSingularIso.inv.app Y) ≫ cgSingular.map g
        rw [show forgetRealizationHomEquiv X Y' (f ≫ g) =
          forgetRealizationHomEquiv X Y f ≫ cgForgetToTop.map g from cgForgetToTop.map_comp f g]
        rw [sSetTopAdj.homEquiv_naturality_right, Category.assoc,
          Category.assoc, ← cgSingularIso.inv.naturality g]
        rfl }

/-- The CG unit becomes the actual ordinary unit under the canonical singular comparison. -/
theorem cgGeometricRealization_unit_toSSet (X : SSet.{u}) :
    cgGeometricRealizationAdjunction.unit.app X ≫ cgSingularIso.hom.app (cgGeometricRealization.obj X) =
      sSetTopAdj.unit.app X := by
  let e : cgSingular.obj (cgGeometricRealization.obj X) ≅ TopCat.toSSet.obj (toTop.obj X) :=
    cgSingularIso.app (cgGeometricRealization.obj X)
  have h : forgetRealizationHomEquiv X (cgGeometricRealization.obj X)
      (𝟙 (cgGeometricRealization.obj X)) = 𝟙 (toTop.obj X) :=
    cgForgetToTop.map_id _
  change (sSetTopAdj.homEquiv X (toTop.obj X) (forgetRealizationHomEquiv X
    (cgGeometricRealization.obj X) (𝟙 _)) ≫ e.inv) ≫ e.hom = _
  rw [h, Category.assoc, e.inv_hom_id, Category.comp_id, Adjunction.homEquiv_id]

/-- The underlying CG counit is the ordinary evaluation after the canonical singular comparison. -/
theorem cgGeometricRealization_counit_toTop (X : CompactlyGeneratedWeakHausdorff.{u}) :
    cgForgetToTop.map (cgGeometricRealizationAdjunction.counit.app X) =
      toTop.map (cgSingularIso.hom.app X) ≫ sSetTopAdj.counit.app (cgForgetToTop.obj X) := by
  change forgetRealizationHomEquiv (cgSingular.obj X) X
    ((realizationHomEquiv _ _).symm (𝟙 (cgSingular.obj X))) = _
  simp only [realizationHomEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  change (sSetTopAdj.homEquiv _ _).symm (𝟙 (cgSingular.obj X) ≫ cgSingularIso.hom.app X) = _
  rw [Category.id_comp, Adjunction.homEquiv_counit]

/-- The actual CG realization unit is a simplicial geometric weak equivalence. -/
theorem cgGeometricRealization_unit_weakEquivalence (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (cgGeometricRealizationAdjunction.unit.app X) := by
  let η := cgGeometricRealizationAdjunction.unit.app X
  let e := cgSingularIso.hom.app (cgGeometricRealization.obj X)
  have he := isWeakHomotopyEquivalence_of_isIso (toTop.map e)
  change IsWeakHomotopyEquivalence (toTop.map η).hom
  apply (he.comp_left_iff _).mp
  change IsWeakHomotopyEquivalence (toTop.map η ≫ toTop.map e).hom
  rw [← Functor.map_comp, cgGeometricRealization_unit_toSSet]
  exact simplicialGeometricWeakEquivalences_unit X

/-- The actual CG realization counit is a CG weak homotopy equivalence. -/
theorem cgGeometricRealization_counit_weakEquivalence (X : CompactlyGeneratedWeakHausdorff.{u}) :
    cgWeakEquivalences (cgGeometricRealizationAdjunction.counit.app X) := by
  rw [cgWeakEquivalences_iff]
  change IsWeakHomotopyEquivalence (cgForgetToTop.map (cgGeometricRealizationAdjunction.counit.app X)).hom
  rw [cgGeometricRealization_counit_toTop]
  exact (singularEvaluationCounit_isWeakHomotopyEquivalence _).comp
    (isWeakHomotopyEquivalence_of_isIso (toTop.map (cgSingularIso.hom.app X)))

/-- The actual CG realization preserves and reflects the geometric weak equivalences. -/
theorem cgGeometricRealization_weakEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    cgWeakEquivalences (cgGeometricRealization.map f) ↔ simplicialGeometricWeakEquivalences f := by
  rw [cgWeakEquivalences_iff]
  rfl

private def cgRealizationPair {X Y : SSet.{u}} {P : CompactlyGeneratedWeakHausdorff.{u}}
    (f : P ⟶ cgGeometricRealization.obj X) (g : P ⟶ cgGeometricRealization.obj Y) :
    P ⟶ cgGeometricRealization.obj (X ⊗ Y) := by
  let f₀ : C(P.obj, |X|) := (cgForgetToTop.map f).hom
  let g₀ : C(P.obj, |Y|) := (cgForgetToTop.map g).hom
  let e := realizationProductEquiv X Y
  let point (z : P.obj) : |(X ⊗ Y)| := e.symm (f₀ z, g₀ z)
  suffices hpoint : Continuous point from cgHom ⟨point, hpoint⟩
  apply continuous_from_uCompactlyGeneratedSpace
  intro K p
  let pair : K.toTop ⟶ toTop.obj X ⊗ toTop.obj Y := TopCat.ofHom ((f₀.comp p).prodMk (g₀.comp p))
  obtain ⟨l, hl⟩ := (bijective_prodComparison_probe X Y K.toTop).2 pair
  have h (k : K) : l k = point (p k) := by
    apply e.eq_symm_apply.mpr
    change realizationProductEquiv X Y (l k) = _
    rw [realizationProductEquiv_apply]
    exact ConcreteCategory.congr_hom hl k
  rw [show point ∘ p = l from (funext h).symm]
  exact l.hom.continuous

private abbrev cgRealizationProductFan (X Y : SSet.{u}) :
    BinaryFan (cgGeometricRealization.obj X) (cgGeometricRealization.obj Y) :=
  BinaryFan.mk (cgGeometricRealization.map (fst X Y)) (cgGeometricRealization.map (snd X Y))

private def cgRealizationProductFanIsLimit (X Y : SSet.{u}) :
    IsLimit (cgRealizationProductFan X Y) := by
  have h {P : CompactlyGeneratedWeakHausdorff.{u}} (f : P ⟶ cgGeometricRealization.obj X)
      (g : P ⟶ cgGeometricRealization.obj Y) (p : P.obj) :
      realizationProductEquiv X Y (cgForgetToTop.map (cgRealizationPair f g) p) =
        (cgForgetToTop.map f p, cgForgetToTop.map g p) := by
    let e := realizationProductEquiv X Y
    change e (e.symm (cgForgetToTop.map f p, cgForgetToTop.map g p)) = _
    exact e.apply_symm_apply _
  refine BinaryFan.IsLimit.mk _ cgRealizationPair ?_ ?_ ?_
  · intro P f g
    apply cgForgetToTopFullyFaithful.map_injective
    apply TopCat.ext
    intro p
    exact congrArg Prod.fst ((realizationProductEquiv_apply _).symm.trans (h f g p))
  · intro P f g
    apply cgForgetToTopFullyFaithful.map_injective
    apply TopCat.ext
    intro p
    exact congrArg Prod.snd ((realizationProductEquiv_apply _).symm.trans (h f g p))
  · intro P f g m hm₁ hm₂
    apply cgForgetToTopFullyFaithful.map_injective
    apply TopCat.ext
    intro p
    apply (realizationProductEquiv X Y).injective
    exact (realizationProductEquiv_apply _).trans
      ((Prod.ext (ConcreteCategory.congr_hom (congrArg cgForgetToTop.map hm₁) p)
        (ConcreteCategory.congr_hom (congrArg cgForgetToTop.map hm₂) p)).trans (h f g p).symm)

/-- The two actual realized projections give the CG product comparison. -/
instance cgGeometricRealization_isIso_prodComparison (X Y : SSet.{u}) :
    IsIso (CartesianMonoidalCategory.prodComparison cgGeometricRealization X Y) := by
  let e : cgGeometricRealization.obj (X ⊗ Y) ≅ cgGeometricRealization.obj X ⊗ cgGeometricRealization.obj Y :=
    (cgRealizationProductFanIsLimit X Y).conePointUniqueUpToIso
      (tensorProductIsBinaryProduct (cgGeometricRealization.obj X) (cgGeometricRealization.obj Y))
  have h : e.hom = CartesianMonoidalCategory.prodComparison cgGeometricRealization X Y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.prodComparison_fst]
      exact (cgRealizationProductFanIsLimit X Y).conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.left⟩
    · rw [CartesianMonoidalCategory.prodComparison_snd]
      exact (cgRealizationProductFanIsLimit X Y).conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.right⟩
  exact h ▸ e.isIso_hom

private def cgRealizationZeroIsTerminal : IsTerminal (cgGeometricRealization.obj (Δ[0] : SSet.{u})) := by
  let e := (⦋0⦌ : SimplexCategory).toTopHomeo.{u}
  refine IsTerminal.ofUniqueHom
    (fun P => cgHom (ContinuousMap.const P.obj (e.symm (StdSimplex.single 0)))) ?_
  intro P f
  apply cgForgetToTopFullyFaithful.map_injective
  apply TopCat.ext
  intro p
  exact e.injective (Subsingleton.elim _ _)

/-- The realized tensor unit is terminal in CG. -/
instance cgGeometricRealization_isIso_terminalComparison :
    IsIso (CartesianMonoidalCategory.terminalComparison cgGeometricRealization.{u}) := by
  let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ (SSet.{u}) :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  exact isIso_of_isTerminal (cgRealizationZeroIsTerminal.ofIso (cgGeometricRealization.mapIso e))
    isTerminalTensorUnit _

/-- The CG realization preserves finite products with their actual comparisons. -/
theorem cgGeometricRealization_preservesFiniteProducts : PreservesFiniteProducts cgGeometricRealization.{u} :=
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison cgGeometricRealization.{u}
  have := preservesLimit_empty_of_isIso_terminalComparison cgGeometricRealization.{u}
  have := preservesLimitsOfShape_pempty_of_preservesTerminal cgGeometricRealization.{u}
  .of_preserves_binary_and_terminal _

/-- The strong monoidal structure uses the chosen terminal and binary product comparisons. -/
instance : cgGeometricRealization.{u}.Monoidal :=
  letI := cgGeometricRealization_preservesFiniteProducts.{u}
  Functor.Monoidal.ofChosenFiniteProducts _

end

end HigherToposTheory
