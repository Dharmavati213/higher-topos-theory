module

public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import HigherToposTheory.Chapter1.TopologicalNerve
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import Mathlib.Topology.Compactification.StoneCech
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter2.TopologicalNerveCounit

/-!
# Topological nerve under universe enlargement

The enlarged CG hom spaces retain the original topology via `ULift`. The singular
comparison uses the standard topological simplex homeomorphism and the lifted
simplicial enrichment comparison. It relates the actual simplices of the mixed
topological nerve to those of the common-ambient enrichment.
-/

public section

open CategoryTheory CategoryTheory.Limits EnrichedCategory MonoidalCategory Opposite
open LeanFormalizations.Quasicategories RightMappingComparison
open scoped Topology MonoidalCategory Simplicial

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace HigherToposTheory.TopologicalCategory

noncomputable section

-- Extend a chosen set of representatives in the compact Hausdorff source.
-- The resulting test map has exactly the same image in the small target.
private theorem small_test_image {X : Type u} [TopologicalSpace X]
    (K : CompHaus.{max u v}) (f : C(K, X)) :
    ∃ (L : CompHaus.{u}) (g : C(L, K)), Set.range (f.comp g) = Set.range f := by
  classical
  let S := ↥(Set.range f)
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let r (x : S) : K := Classical.choose x.prop
  have hr : Continuous r := continuous_of_discreteTopology
  let L := CompHaus.of (StoneCech S)
  let g : C(L, K) := ⟨stoneCechExtend hr, continuous_stoneCechExtend hr⟩
  refine ⟨L, g, Set.Subset.antisymm (Set.range_comp_subset_range g f) ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨stoneCechUnit (⟨f x, x, rfl⟩ : S), ?_⟩
  change f (stoneCechExtend hr (stoneCechUnit _)) = f x
  rw [stoneCechExtend_stoneCechUnit]
  exact Classical.choose_spec (Exists.intro x rfl : f x ∈ Set.range f)

private theorem lift_compactlyGenerated (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] : UCompactlyGeneratedSpace.{max u v} (ULift.{v} X) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Y t f h
  have hf : Continuous (f ∘ ULift.up) := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro K g
    let L := CompHaus.of (ULift.{v} K)
    let l : C(L, ULift.{v} X) :=
      ⟨fun x => ULift.up (g x.down), continuous_uliftUp.comp (g.continuous.comp continuous_uliftDown)⟩
    exact (h L l).comp continuous_uliftUp
  exact hf.comp continuous_uliftDown

private theorem lift_weakHausdorff {X : Type u} [TopologicalSpace X] (h : IsWeakHausdorff X) :
    IsWeakHausdorff (ULift.{v} X) := by
  intro K f
  let f₀ : C(K, X) := ⟨fun x => (f x).down, continuous_uliftDown.comp f.continuous⟩
  obtain ⟨L, g, hg⟩ := small_test_image K f₀
  have H := h L (f₀.comp g)
  rw [hg] at H
  convert H.preimage (continuous_uliftDown : Continuous (ULift.down : ULift.{v} X → X)) using 1
  ext x
  change (∃ y, f y = x) ↔ (∃ y, (f y).down = x.down)
  exact ⟨fun ⟨y, e⟩ => ⟨y, congrArg ULift.down e⟩, fun ⟨y, e⟩ => ⟨y, ULift.ext e⟩⟩

private def cgLift : CompactlyGeneratedWeakHausdorff.{u} ⥤ CompactlyGeneratedWeakHausdorff.{max u v} where
  obj X := ObjectProperty.FullSubcategory.mk
    { toTop := TopCat.of (ULift.{v} X.obj)
      is_compactly_generated := lift_compactlyGenerated.{u, v} X.obj }
    (lift_weakHausdorff X.property)
  map f := cgHom ⟨fun x => ULift.up (cgMap f x.down),
    continuous_uliftUp.comp ((cgMap f).continuous.comp continuous_uliftDown)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem continuous_big_test_to_compactGeneration {X : Type u} [TopologicalSpace X]
    (hX : IsWeakHausdorff X) (K : CompHaus.{max u v}) (f : C(K, X)) :
    Continuous[K.toTop.str, TopologicalSpace.compactlyGenerated.{u} X] f := by
  obtain ⟨L, g, hg⟩ := small_test_image K f
  let S := ↥(Set.range f)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_range f.continuous)
  let : T2Space S := by
    change T2Space ↥(Set.range f)
    rw [← hg]
    exact hX.t2Space_range L (f.comp g)
  let A := CompHaus.of S
  let j : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  exact @Continuous.comp K S X K.toTop.str (inferInstance : TopologicalSpace S)
    (TopologicalSpace.compactlyGenerated.{u} X) (fun x => ⟨f x, Set.mem_range_self x⟩) Subtype.val
    (test_continuous_into_compactGeneration A j) (f.continuous.subtype_mk _)

private def liftPair {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    {Z : CompactlyGeneratedWeakHausdorff.{max u v}}
    (f : Z ⟶ cgLift.{u, v}.obj X) (g : Z ⟶ cgLift.{u, v}.obj Y) :
    Z ⟶ cgLift.{u, v}.obj (cgProduct X Y) :=
  cgHom ⟨fun z => ULift.up ((cgMap f z).down, (cgMap g z).down), by
    apply continuous_uliftUp.comp
    apply continuous_from_uCompactlyGeneratedSpace
    intro K h
    let f₀ : C(K, X.obj) :=
      ⟨fun x => (cgMap f (h x)).down, continuous_uliftDown.comp ((cgMap f).continuous.comp h.continuous)⟩
    let g₀ : C(K, Y.obj) :=
      ⟨fun x => (cgMap g (h x)).down, continuous_uliftDown.comp ((cgMap g).continuous.comp h.continuous)⟩
    exact continuous_big_test_to_compactGeneration (X.property.prod Y.property) K (f₀.prodMk g₀)⟩

private def liftFan (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    BinaryFan (cgLift.{u, v}.obj X) (cgLift.{u, v}.obj Y) :=
  BinaryFan.mk (cgLift.{u, v}.map (cgBinaryFan X Y).fst) (cgLift.{u, v}.map (cgBinaryFan X Y).snd)

private def liftFanIsLimit (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    IsLimit (liftFan.{u, v} X Y) := by
  refine BinaryFan.IsLimit.mk _ liftPair (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro W f g m h₁ h₂
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro w
  apply ULift.ext
  exact Prod.ext (congrArg (fun h : W ⟶ cgLift.{u, v}.obj X => (cgMap h w).down) h₁)
    (congrArg (fun h : W ⟶ cgLift.{u, v}.obj Y => (cgMap h w).down) h₂)

private instance (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    PreservesLimit (pair X Y) cgLift.{u, v} := by
  apply preservesLimit_of_preserves_limit_cone (cgBinaryFanIsLimit X Y)
  exact (isLimitMapConeBinaryFanEquiv cgLift.{u, v} (cgBinaryFan X Y).fst
    (cgBinaryFan X Y).snd).symm (liftFanIsLimit X Y)

private def liftPointTerminal : IsTerminal (cgLift.{u, v}.obj cgPoint) :=
  IsTerminal.ofUniqueHom
    (fun W => cgHom (ContinuousMap.const W.obj (ULift.up PUnit.unit)))
    (fun _ _ => by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      exact @Subsingleton.elim (ULift.{v} PUnit.{u + 1}) _ _ _)

private instance : PreservesLimit (Functor.empty.{0} (CompactlyGeneratedWeakHausdorff.{u})) cgLift.{u, v} := by
  apply preservesLimit_of_preserves_limit_cone cgPointIsTerminal
  exact (isLimitMapConeEmptyConeEquiv _ _).symm liftPointTerminal

private instance : PreservesLimitsOfShape (Discrete WalkingPair) cgLift.{u, v} := by
  let (f : WalkingPair → CompactlyGeneratedWeakHausdorff.{u}) :
      PreservesLimit (Discrete.functor f) cgLift.{u, v} :=
    preservesLimit_of_iso_diagram cgLift
      (show pair (f WalkingPair.left) (f WalkingPair.right) ≅ Discrete.functor f from
        Discrete.natIso fun ⟨i⟩ => by cases i <;> exact Iso.refl _)
  exact preservesLimitsOfShape_of_discrete _

private instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) cgLift.{u, v} := by
  let (f : PEmpty.{1} → CompactlyGeneratedWeakHausdorff.{u}) :
      PreservesLimit (Discrete.functor f) cgLift.{u, v} :=
    preservesLimit_of_iso_diagram cgLift
      (show Functor.empty.{0} CompactlyGeneratedWeakHausdorff.{u} ≅ Discrete.functor f from
        Discrete.natIso fun ⟨i⟩ => PEmpty.elim i)
  exact preservesLimitsOfShape_of_discrete _

private instance : PreservesFiniteProducts cgLift.{u, v} :=
  PreservesFiniteProducts.of_preserves_binary_and_terminal _

private instance : cgLift.{u, v}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private def cgLiftFullyFaithful : cgLift.{u, v}.FullyFaithful where
  preimage f := cgHom ⟨fun x => (cgMap f (ULift.up x)).down,
    continuous_uliftDown.comp ((cgMap f).continuous.comp continuous_uliftUp)⟩

private def cgSimplexLiftIso (n : SimplexCategory) :
    cgSimplex.{max u v}.obj n ≅ cgLift.{u, v}.obj (cgSimplex.{u}.obj n) :=
  cgForgetToTopFullyFaithful.preimageIso (topSimplexULiftIso.{u, v}.app n)

private def precomposeIso {D : Type*} [Category D] {X Y : D} (e : X ≅ Y) (Z : D) :
    (Y ⟶ Z) ≃ (X ⟶ Z) where
  toFun f := e.hom ≫ f
  invFun f := e.inv ≫ f
  left_inv f := e.inv_hom_id_assoc f
  right_inv f := e.hom_inv_id_assoc f

private def cgSingularLiftIso :
    cgSingular.{u} ⋙ SSet.uliftFunctor.{v, u} ≅ cgLift.{u, v} ⋙ cgSingular.{max u v} :=
  NatIso.ofComponents (fun X =>
    NatIso.ofComponents (fun q =>
      (show ULift.{v} (ULift.{0} (cgSimplex.{u}.obj q.unop ⟶ X)) ≃
          ULift.{0} (cgSimplex.{max u v}.obj q.unop ⟶ cgLift.{u, v}.obj X) from
        Equiv.ulift.trans <| Equiv.ulift.trans <| cgLiftFullyFaithful.homEquiv.trans <|
          (precomposeIso (cgSimplexLiftIso q.unop) (cgLift.{u, v}.obj X)).trans Equiv.ulift.symm).toIso)
      (by intros; rfl))
    (by intros; rfl)

private theorem cgLift_μ_value (X Y : CompactlyGeneratedWeakHausdorff.{u})
    (s : (cgLift.{u, v}.obj X).obj) (t : (cgLift.{u, v}.obj Y).obj) :
    cgMap (Functor.LaxMonoidal.μ cgLift.{u, v} X Y) (s, t) = ULift.up (s.down, t.down) := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg (fun f : (cgLift.{u, v}.obj X ⊗ cgLift.{u, v}.obj Y) ⟶ cgLift.{u, v}.obj X =>
      (cgMap f (s, t)).down) (Functor.Monoidal.μ_fst cgLift X Y)
  · exact congrArg (fun f : (cgLift.{u, v}.obj X ⊗ cgLift.{u, v}.obj Y) ⟶ cgLift.{u, v}.obj Y =>
      (cgMap f (s, t)).down) (Functor.Monoidal.μ_snd cgLift X Y)

private def liftHomEnrichment (C : TopologicalCategory.{u,w}) : TopologicalCategory.{max u v,w} :=
  { Obj := TransportEnrichment cgLift.{u, v} C, enrichment := inferInstance }

private theorem lift_composePoints (C : TopologicalCategory.{u,w}) {a b c : C}
    (s : homSpace (C := liftHomEnrichment.{u, v, w} C) a b)
    (t : homSpace (C := liftHomEnrichment.{u, v, w} C) b c) :
    composePoints (C := liftHomEnrichment.{u, v, w} C) s t = ULift.up (composePoints s.down t.down) := by
  change cgMap (cgLift.{u, v}.map (eComp CompactlyGeneratedWeakHausdorff.{u} a b c))
      (cgMap (Functor.LaxMonoidal.μ cgLift.{u, v} _ _) (s, t)) = _
  rw [cgLift_μ_value]
  rfl

private def liftObjEnrichment (C : TopologicalCategory.{u, v}) : TopologicalCategory.{u,max u v} :=
  { Obj := ULift.{u} C
    enrichment :=
      { Hom x y := x.down ⟶[CompactlyGeneratedWeakHausdorff.{u}] y.down
        id x := eId CompactlyGeneratedWeakHausdorff.{u} x.down
        comp x y z := eComp CompactlyGeneratedWeakHausdorff.{u} x.down y.down z.down
        id_comp x y := e_id_comp CompactlyGeneratedWeakHausdorff.{u} x.down y.down
        comp_id x y := e_comp_id CompactlyGeneratedWeakHausdorff.{u} x.down y.down
        assoc a b c d := e_assoc CompactlyGeneratedWeakHausdorff.{u} a.down b.down c.down d.down } }

private def liftObjSingularUp (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor SSet.{u} (singularEnrichment C) (singularEnrichment (liftObjEnrichment C)) where
  obj x := ULift.up x
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [tensorHom_id, Category.comp_id]
    rfl

private def liftObjSingularDown (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor SSet.{u} (singularEnrichment (liftObjEnrichment C)) (singularEnrichment C) where
  obj x := x.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [tensorHom_id, Category.comp_id]
    rfl

private def liftObjNerveIso (C : TopologicalCategory.{u, v}) :
    topologicalNerve (liftObjEnrichment C) ≅ topologicalNerve C :=
  NatIso.ofComponents (fun q =>
    (show EnrichedFunctor SSet.{u} _ _ ≃ EnrichedFunctor SSet.{u} _ _ from
      { toFun := fun F => F.comp SSet.{u} (liftObjSingularDown C)
        invFun := fun F => F.comp SSet.{u} (liftObjSingularUp C)
        left_inv F := EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by
          simp [EnrichedFunctor.comp, liftObjSingularUp, liftObjSingularDown]
        right_inv F := EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by
          simp [EnrichedFunctor.comp, liftObjSingularUp, liftObjSingularDown] }).toIso)
    (by intros; rfl)

open CategoryTheory.Functor.LaxMonoidal

private abbrev singularLifted (C : TopologicalCategory.{u,max u v}) :=
  simplicialEnrichmentULift.{u, v} (ForgetEnrichment SSet.{u} (singularEnrichment C))

private abbrev liftSingular (C : TopologicalCategory.{u,max u v}) : SmallSimplicialCategory.{max u v} :=
  EnrichedCat.of SSet.{max u v} (singularEnrichment (liftHomEnrichment.{u, v, max u v} C))

private def liftedSingularComparison (C : TopologicalCategory.{u,max u v}) :
    singularLifted.{u, v} C ⟶ liftSingular.{u, v} C where
  obj x := x
  map x y := cgSingularLiftIso.{u, v}.hom.app
    ((show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y))
  map_id x := by
    let U := SSet.uliftFunctor.{v, u}
    let S₀ := cgSingular.{u}
    let S₁ := cgSingular.{max u v}
    let L₀ := cgLift.{u, v}
    let e := cgSingularLiftIso.{u, v}.hom
    let j := eId CompactlyGeneratedWeakHausdorff.{u} (show C from x)
    change (ε U ≫ U.map (ε S₀ ≫ S₀.map j)) ≫ e.app _ =
      ε S₁ ≫ S₁.map (ε L₀ ≫ L₀.map j)
    rw [Functor.map_comp, ← Category.assoc (ε U), ← comp_ε, Category.assoc]
    change ε (S₀ ⋙ U) ≫ (S₀ ⋙ U).map j ≫ e.app _ = _
    rw [e.naturality j, ← Category.assoc, NatTrans.IsMonoidal.unit (τ := e),
      comp_ε, Category.assoc, Functor.map_comp]
    rfl
  map_comp x y z := by
    let U := SSet.uliftFunctor.{v, u}
    let S₀ := cgSingular.{u}
    let S₁ := cgSingular.{max u v}
    let L₀ := cgLift.{u, v}
    let e := cgSingularLiftIso.{u, v}.hom
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y)
    let b := (show C from y) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from z)
    let k := eComp CompactlyGeneratedWeakHausdorff.{u} (show C from x) (show C from y) (show C from z)
    change (μ U _ _ ≫ U.map (μ S₀ a b ≫ S₀.map k)) ≫ e.app _ =
      (e.app a ⊗ₘ e.app b) ≫ μ S₁ _ _ ≫ S₁.map (μ L₀ a b ≫ L₀.map k)
    rw [Functor.map_comp, ← Category.assoc (μ U _ _), ← comp_μ, Category.assoc]
    change μ (S₀ ⋙ U) a b ≫ (S₀ ⋙ U).map k ≫ e.app _ = _
    rw [e.naturality k, ← Category.assoc, NatTrans.IsMonoidal.tensor (τ := e), comp_μ,
      Category.assoc, Category.assoc, Functor.map_comp]
    rfl

private def liftedSingularComparisonInv (C : TopologicalCategory.{u,max u v}) :
    liftSingular.{u, v} C ⟶ singularLifted.{u, v} C where
  obj x := x
  map x y := cgSingularLiftIso.{u, v}.inv.app
    ((show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y))
  map_id x := by
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from x)
    let e := cgSingularLiftIso.{u, v}.app a
    apply (cancel_mono e.hom).mp
    change (eId SSet.{max u v} (C := liftSingular C) x ≫ e.inv) ≫ e.hom =
      eId SSet.{max u v} (C := singularLifted C) x ≫ e.hom
    rw [Category.assoc, e.inv_hom_id]
    exact (Category.comp_id _).trans ((liftedSingularComparison C).map_id x).symm
  map_comp x y z := by
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y)
    let b := (show C from y) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from z)
    let c := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from z)
    let e := cgSingularLiftIso.{u, v}
    let F := liftedSingularComparison.{u, v} C
    apply (cancel_mono (e.app c).hom).mp
    change (eComp SSet.{max u v} (C := liftSingular C) x y z ≫ (e.app c).inv) ≫ (e.app c).hom =
      (((e.app a).inv ⊗ₘ (e.app b).inv) ≫ eComp SSet.{max u v} (C := singularLifted C) x y z) ≫ (e.app c).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      show eComp SSet.{max u v} (C := singularLifted C) x y z ≫ (e.app c).hom =
        ((e.app a).hom ⊗ₘ (e.app b).hom) ≫ eComp SSet.{max u v} (C := liftSingular C) x y z from
          F.map_comp x y z,
      ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
      tensorHom_id]
    exact (Category.id_comp _).symm

private def liftedSingularIso (C : TopologicalCategory.{u,max u v}) :
    singularLifted.{u, v} C ≅ liftSingular.{u, v} C where
  hom := liftedSingularComparison C
  inv := liftedSingularComparisonInv C
  hom_inv_id := EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => by
    rw [eqToHom_refl, Category.comp_id]
    exact cgSingularLiftIso.hom_inv_id_app _)
  inv_hom_id := EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => by
    rw [eqToHom_refl, Category.comp_id]
    exact cgSingularLiftIso.inv_hom_id_app _)

/-- Raise both the object type and each CG hom to their common universe,
retaining the topology on homs via the canonical lift homeomorphism. -/
def commonAmbient (C : TopologicalCategory.{u, v}) : TopologicalCategory.{max u v, max u v} :=
  liftHomEnrichment.{u, v, max u v} (liftObjEnrichment C)

/-- The common-ambient enrichment has the original simplicial nerve. -/
def liftNerveIso (C : TopologicalCategory.{u, v}) :
    topologicalNerve (commonAmbient C) ≅ topologicalNerve C :=
  let A := liftObjEnrichment C
  (simplicialNerveFunctor.mapIso (liftedSingularIso.{u, v} A)).symm ≪≫
    simplicialNerveEnrichmentULiftIso.{u, v} (ForgetEnrichment SSet.{u} (singularEnrichment A)) ≪≫
    liftObjNerveIso C

/-- The vertices of the original topological nerve are the original objects,
without a common-universe hypothesis. -/
def originalNerveVertexEquiv (C : TopologicalCategory.{u, v}) : (topologicalNerve C) _⦋0⦌ ≃ C :=
  simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (singularEnrichment C))

/-- The object in the common ambient corresponding to an original object. -/
def commonAmbientObjectEquiv (C : TopologicalCategory.{u, v}) : C ≃ commonAmbient C :=
  Equiv.ulift.symm

/-- The common-ambient hom between the lifted objects has the original topology. -/
def commonAmbientHomHomeomorph (C : TopologicalCategory.{u, v}) (x y : C) :
    homSpace (commonAmbientObjectEquiv C x) (commonAmbientObjectEquiv C y) ≃ₜ homSpace x y :=
  Homeomorph.ulift

/-- Hom transport takes the composite of two lifted points to their original composite. -/
theorem commonAmbientHomHomeomorph_compose (C : TopologicalCategory.{u, v}) (x y z : C)
    (f : homSpace (commonAmbientObjectEquiv C x) (commonAmbientObjectEquiv C y))
    (g : homSpace (commonAmbientObjectEquiv C y) (commonAmbientObjectEquiv C z)) :
    commonAmbientHomHomeomorph C x z (composePoints f g) =
      composePoints (commonAmbientHomHomeomorph C x y f) (commonAmbientHomHomeomorph C y z g) := by
  change (composePoints f g).down = composePoints f.down g.down
  exact congrArg ULift.down (lift_composePoints (liftObjEnrichment C) f g)

/-- The simplicial comparison takes the vertex of a lifted object to the vertex of the
original object. -/
theorem liftNerveIso_vertex (C : TopologicalCategory.{u, v})
    (p : (topologicalNerve (commonAmbient C)) _⦋0⦌) :
    originalNerveVertexEquiv C ((liftNerveIso C).hom.app (op ⦋0⦌) p) =
      (commonAmbientObjectEquiv C).symm (topologicalNerveVertexEquiv (commonAmbient C) p) := by
  let A := liftObjEnrichment C
  let D := ForgetEnrichment SSet.{u} (singularEnrichment A)
  let e := (liftedSingularIso.{u, v} A).inv
  let q := ((simplicialNerveFunctor.map e).app (op ⦋0⦌) p)
  let t := (simplicialNerveEnrichmentULiftIso.{u, v} D).hom.app (op ⦋0⦌) q
  change originalNerveVertexEquiv C ((liftObjNerveIso C).hom.app (op ⦋0⦌) t) = _
  change (simplicialNerveVertexEquiv D t).down = _
  rw [simplicialNerveEnrichmentULiftIso_vertex]
  rw [show q = (simplicialNerveFunctor.map e).app (op ⦋0⦌) p from rfl,
    coherentNerveVertexEquiv_naturality]
  rfl

local notation "realized" => topologicalCoherentRealization
local notation "realizedVertexOf" => vertex coherentRealization coherentRealizationObjectsIso

/-- The counit on the realization of the **original** mixed-universe nerve,
valued in the same topological category transported to the common ambient. -/
@[expose]
def mixedCounit (C : TopologicalCategory.{u, v}) :
    (realized).obj (topologicalNerve C) ⟶ commonAmbient C :=
  (realized).map (liftNerveIso C).inv ≫
    topologicalCoherentRealizationAdjunction.counit.app (commonAmbient C)

/-- The mixed counit uses the original common-ambient counit after literal
realization of the nerve comparison. -/
theorem mixedCounit_map (C : TopologicalCategory.{u, v})
    (a b : (realized).obj (topologicalNerve C)) :
    (mixedCounit C).map a b =
      cgGeometricRealization.map ((coherentRealization.map (liftNerveIso C).inv).map a b) ≫
        (topologicalCoherentRealizationAdjunction.counit.app (commonAmbient C)).map
          ((coherentRealization.map (liftNerveIso C).inv).obj a)
          ((coherentRealization.map (liftNerveIso C).inv).obj b) := rfl

/-- The mixed counit sends each original nerve vertex to the lift of its
original object. -/
theorem mixedCounit_obj (C : TopologicalCategory.{u, v}) (p : (topologicalNerve C) _⦋0⦌) :
    (mixedCounit C).obj (realizedVertexOf p) =
      commonAmbientObjectEquiv C (originalNerveVertexEquiv C p) := by
  let q := (liftNerveIso C).inv.app (op ⦋0⦌) p
  let ε := topologicalCoherentRealizationAdjunction.counit.app (commonAmbient C)
  change ε.obj ((coherentRealization.map (liftNerveIso C).inv).obj (realizedVertexOf p)) = _
  rw [vertex_map coherentRealization coherentRealizationObjectsIso, topologicalCoherentRealizationCounit_obj]
  apply (commonAmbientObjectEquiv C).symm.injective
  rw [Equiv.symm_apply_apply, ← liftNerveIso_vertex C q]
  have h := ConcreteCategory.congr_hom ((liftNerveIso C).inv_hom_id_app (op ⦋0⦌)) p
  exact congrArg (originalNerveVertexEquiv C) h

private theorem cgWeakEquivalences_of_isIso {A B : CompactlyGeneratedWeakHausdorff.{u}}
    (f : A ⟶ B) [IsIso f] : cgWeakEquivalences f :=
  isWeakHomotopyEquivalence_of_isIso (cgForgetToTop.map f)

/-- Weak equivalence in CG on every realized Hom of the original nerve. -/
theorem mixedCounit_ambient_weakEquivalence (C : TopologicalCategory.{u, v})
    (a b : (realized).obj (topologicalNerve C)) : cgWeakEquivalences ((mixedCounit C).map a b) := by
  rw [mixedCounit_map]
  refine cgWeakEquivalences.comp_mem _ _ ?_ ?_
  · let : IsIso ((coherentRealization.map (liftNerveIso C).inv).map a b) :=
      EndpointChain.homMap_isIso (coherentRealization.mapIso (liftNerveIso C).symm) a b
    exact cgWeakEquivalences_of_isIso _
  · let D := commonAmbient C
    let F := coherentRealization.map (liftNerveIso C).inv
    obtain ⟨px, hx⟩ := coherentRealization_vertex_surjective (topologicalNerve D) (F.obj a)
    obtain ⟨py, hy⟩ := coherentRealization_vertex_surjective (topologicalNerve D) (F.obj b)
    change cgWeakEquivalences ((topologicalCoherentRealizationAdjunction.counit.app D).map
      (F.obj a) (F.obj b))
    rw [← hx, ← hy]
    obtain ⟨X, rfl⟩ := (topologicalNerveVertexEquiv D).symm.surjective px
    obtain ⟨Y, rfl⟩ := (topologicalNerveVertexEquiv D).symm.surjective py
    exact topologicalCoherentRealizationCounit_weakEquivalence D X Y

/-- By descending the target along the lift homeomorphism, the original realized
Hom has a counit map into the literal original topological hom space. -/
def mixedCounitHom (C : TopologicalCategory.{u, v}) (x y : C) :
    C(homSpace (C := (realized).obj (topologicalNerve C))
        (realizedVertexOf ((originalNerveVertexEquiv C).symm x))
        (realizedVertexOf ((originalNerveVertexEquiv C).symm y)), homSpace x y) :=
  let a := realizedVertexOf ((originalNerveVertexEquiv C).symm x)
  let b := realizedVertexOf ((originalNerveVertexEquiv C).symm y)
  let F := mixedCounit C
  (ContinuousMap.ofClass (commonAmbientHomHomeomorph C x y)).comp <|
    cgContinuousMap (F.map a b ≫ eqToHom (by
      dsimp only [a, b, F]
      rw [mixedCounit_obj, mixedCounit_obj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

/-- **HTT Theorem 1.1.5.13** with independent hom and object universes.
For every pair of original objects, the actual counit into their original
hom space is a weak homotopy equivalence. -/
theorem mixedCounitHom_weakEquivalence (C : TopologicalCategory.{u, v}) (x y : C) :
    IsWeakHomotopyEquivalence (mixedCounitHom C x y) := by
  unfold mixedCounitHom
  dsimp only
  apply IsWeakHomotopyEquivalence.comp
  · exact isWeakHomotopyEquivalence_homeomorph _
  · exact cgWeakEquivalences.comp_mem _ _ (mixedCounit_ambient_weakEquivalence C _ _)
      (cgWeakEquivalences_of_isIso _)

/-- The geometric-equivalence reformulation after HTT Remark 1.1.5.17,
for the original nerve and the common-ambient transport of its category. -/
theorem mixedCounit_isGeometricEquivalence (C : TopologicalCategory.{u, v}) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor (mixedCounit C)) := by
  rw [isGeometricEquivalence_iff, isFullyFaithful_iff]
  refine ⟨fun a b ↦ Localization.inverts toGeometricHomotopyCategory cgWeakEquivalences _
    (mixedCounit_ambient_weakEquivalence C a b), ⟨fun c ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := (commonAmbientObjectEquiv C).surjective c
  let p := (originalNerveVertexEquiv C).symm x
  refine ⟨TopologicalCategory.toHo (realizedVertexOf p), ⟨eqToIso ?_⟩⟩
  exact congrArg TopologicalCategory.toHo
    ((mixedCounit_obj C p).trans (congrArg (commonAmbientObjectEquiv C)
      ((originalNerveVertexEquiv C).apply_symm_apply x)))

end

end HigherToposTheory.TopologicalCategory
